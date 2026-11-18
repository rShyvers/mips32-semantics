import Semantics.Specs.Lemmas
import Semantics.Specs.Fetch
import Semantics.Equiv.Mem

/-!
# Equiv.Basic — programs in memory, running to an exit, and a symbolic executor proved sound

The vocabulary of program equivalence on the `step` semantics (`Semantics/Step.lean`), and the one
engine every equivalence proof goes through.

* `Code`: a program image — the instruction words at consecutive addresses from `base`, with their
  decoded instructions. Its **exit** (`Code.exit`) is the address of its last word (in the examples
  the final `syscall`; the exit is *reached* when `pc` arrives there, before it executes).
* `Frame c s`: what must stay true while `c` runs in `s`: every word of `c` is fetched from its address
  (`readMemWord`, so through the Fixed Mapping MMU), the processor is not in standby, interrupts are
  disabled (`interruptsEnabled s = false`: `Status.IE = 0` or `EXL = 1` or `ERL = 1`; the timer
  keeps counting, but no interrupt is taken), the register file has its 32 entries and `$zero` reads 0.
  Nothing about the programs' arithmetic is assumed: an overflow trap of `add`/`sub` is excluded by
  the executor (`aluOp` returns `none`), never by a hypothesis.
* `Loaded c s`: `Frame c s`, `pc` at `c.base`, not in a delay slot.
* `Finishes stop s t`: running `step` from `s` ends in `t` — `pc` arrives at `stop` for the first
  time, or an instruction before that takes an exception (`t` is then the state after it). It is
  deterministic (`Finishes.det`) and it is `run` (`Finishes.run_eq`).
* `Outcome`, `observe`: what is compared at the end — a normal exit with the values of the output
  registers and the bytes of the output memory regions (read with `readMemByte`), or an exception with
  its `Cause.ExcCode` (e.g. Address Error from a misaligned load or store).
* `AState`, `astep`, `Ends`: an abstract machine over `pc`, the pending branch, a register function
  and a physical-memory function (`Mem.lean`) with the mode bits that fix the translation, for the
  instructions the executor knows: the integer ALU, `add`/`sub` with their overflow trap, `syscall`,
  `break`, the loads and stores `lb lbu lh lhu lw sb sh sw` (Address Error when misaligned or not
  accessible; a store that would overwrite the program's own words is not handled), and the control
  transfers of `ctlOp`: the delay-slot branches, `j`, `jal`, `jalr`/`jr`, `nal`, `bal`, the compact
  branches and jumps (not the `b*zalc`). `Ends.sound` is the
  single soundness theorem: if the abstract run from an abstraction of `s` ends in some `e`, then
  `step` from `s` ends (`Finishes`) in a state whose outcome is the one `e` describes. Symbolic
  execution of a concrete program is evaluation of `astep` (`Tactic.lean`).
-/

namespace Equiv

/-- A general-purpose register number. -/
abbrev Reg := Fin 32

/-- A program image: `words` at `base`, `base + 4`, …, and `instrs` = their decodings
(`Code.valid` checks it). -/
structure Code where
  base : W32 := textBase
  words : List W32
  instrs : List Instruction
  deriving Repr, DecidableEq

/-- The address of the `k`-th word. -/
def Code.addr (c : Code) (k : Nat) : W32 := c.base + BitVec.ofNat 32 (4 * k)

/-- **The exit**: the address of the last word of the program. -/
def Code.exit (c : Code) : W32 := c.addr (c.words.length - 1)

/-- The word index of `pc` in `c` (if `pc - base` is a multiple of 4). -/
def Code.index (c : Code) (pc : W32) : Option Nat :=
  if (pc - c.base).toNat % 4 = 0 then some ((pc - c.base).toNat / 4) else none

/-- The instruction at `pc`, if `pc` is in the program. -/
def Code.instrAt (c : Code) (pc : W32) : Option Instruction :=
  (c.index pc).bind fun k => c.instrs[k]?

/-- `instrs` are the decodings of `words`, and the program fits in the address space without
wrapping. Checked by `decide` (kernel evaluation of `decode`). -/
def Code.valid (c : Code) : Bool :=
  c.words.map decode == c.instrs.map some && decide (4 * c.words.length + c.base.toNat < 2 ^ 32)
    && decide (0 < c.words.length)

/-! ## The frame and the loaded state -/

/-- **What stays true while `c` runs** (see the module docstring). -/
structure Frame (c : Code) (s : State) : Prop where
  /-- every word of the program is what an instruction fetch at its address returns -/
  fetch : ∀ k (h : k < c.words.length), readMemWord s (c.addr k) = some c.words[k]
  /-- not in standby (no `wait` pending) -/
  awake : s.standby = false
  /-- no interrupt can be taken: `Status.IE = 0`, or `EXL = 1`, or `ERL = 1` -/
  interruptsOff : interruptsEnabled s = false
  /-- the register file has its 32 entries -/
  regFile : s.regs.size = 32
  /-- `$zero` reads 0 -/
  zeroReg : readReg s 0 = 0#32
  /-- not in exception mode (`Status.EXL = 0`), so an exception the program raises is seen -/
  exlClear : s.cp0Status &&& statusExlMask = 0#32

/-- **`c` is loaded in `s` and about to start**: the frame holds, `pc` is at the program's first
word, and the processor is not in a delay slot. -/
structure Loaded (c : Code) (s : State) : Prop where
  frame : Frame c s
  atEntry : s.pc = c.base
  noDelaySlot : s.pendingBranch = none

theorem readMemWord_congr {s t : State} (hm : t.physMem = s.physMem) (hs : t.cp0Status = s.cp0Status)
    (a : W32) : readMemWord t a = readMemWord s a := by
  unfold readMemWord
  rw [translate_congr t s hs a, hm]

/-- The frame only depends on memory, `Status`, standby, and the register file. -/
theorem Frame.of_eq {c : Code} {s t : State} (h : Frame c s) (hm : t.physMem = s.physMem)
    (hs : t.cp0Status = s.cp0Status) (hsb : t.standby = s.standby) (hr : t.regs.size = 32)
    (h0 : readReg t 0 = 0#32) : Frame c t where
  fetch k hk := by rw [readMemWord_congr hm hs]; exact h.fetch k hk
  awake := by rw [hsb]; exact h.awake
  interruptsOff := by unfold interruptsEnabled; rw [hs]; exact h.interruptsOff
  regFile := hr
  zeroReg := h0
  exlClear := by rw [hs]; exact h.exlClear

theorem Frame.executes {c : Code} {s : State} (h : Frame c s) : executesInstr s = true := by
  unfold executesInstr interruptTaken
  rw [h.interruptsOff, h.awake]; rfl

theorem Code.index_addr {c : Code} {pc : W32} {k : Nat} (h : c.index pc = some k) :
    c.addr k = pc := by
  unfold Code.index at h
  split at h
  · rename_i hm
    cases h
    unfold Code.addr
    have : 4 * ((pc - c.base).toNat / 4) = (pc - c.base).toNat := by omega
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · cases h

/-- What the frame gives at `pc` when the program has an instruction there. -/
theorem Frame.fetch_at {c : Code} {s : State} {i : Instruction} (hv : c.valid = true)
    (h : Frame c s) (hi : c.instrAt s.pc = some i) :
    ∃ w, readMemWord s s.pc = some w ∧ decode w = some i := by
  unfold Code.instrAt at hi
  cases hk : c.index s.pc with
  | none => rw [hk] at hi; cases hi
  | some k =>
    rw [hk] at hi
    simp only [Option.bind_some] at hi
    simp only [Code.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hmap := hv.1.1
    have hlen : c.words.length = c.instrs.length := by
      have := congrArg List.length hmap; simpa using this
    have hlt : k < c.instrs.length := by
      rcases Nat.lt_or_ge k c.instrs.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hi; cases hi
    have hkw : k < c.words.length := by omega
    refine ⟨c.words[k], ?_, ?_⟩
    · rw [← Code.index_addr hk]; exact h.fetch k hkw
    · have := congrArg (fun l => l[k]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hkw, Option.map_some] at this
      rw [hi] at this; simpa using this

/-! ## Running to the end: the exit, or an exception -/

/-- **The step from `s` takes an exception**: afterwards `Status.EXL = 1` (every exception sets it,
`exceptionEntry`; in a `Frame` it was 0 before). -/
def TakesException (s : State) : Prop := (step s).cp0Status &&& statusExlMask ≠ 0#32

/-- **Running `step` from `s` ends in `t`**: either `pc` arrives at `stop` (first time; `t` is that
state), or an instruction before it takes an exception (`t` is the state just after, at the
exception vector). -/
inductive Finishes (stop : W32) : State → State → Prop
  /-- `s` is at `stop`. -/
  | exit {s : State} : s.pc = stop → Finishes stop s s
  /-- the instruction at `s` (not at `stop`) takes an exception. -/
  | exception {s : State} : s.pc ≠ stop → TakesException s → Finishes stop s (step s)
  /-- the instruction at `s` (not at `stop`) completes normally; go on. -/
  | next {s t : State} : s.pc ≠ stop → ¬ TakesException s → Finishes stop (step s) t →
      Finishes stop s t

/-- The end state is unique: `Finishes` is a function of the start state. -/
theorem Finishes.det {stop : W32} {s t₁ t₂ : State} (h₁ : Finishes stop s t₁)
    (h₂ : Finishes stop s t₂) : t₁ = t₂ := by
  induction h₁ with
  | exit hs => cases h₂ with
    | exit _ => rfl
    | exception hne _ => exact absurd hs hne
    | next hne _ _ => exact absurd hs hne
  | exception hne hx => cases h₂ with
    | exit hs => exact absurd hs hne
    | exception _ _ => rfl
    | next _ hnx _ => exact absurd hx hnx
  | next hne hnx _ ih => cases h₂ with
    | exit hs => exact absurd hs hne
    | exception _ hx => exact absurd hx hnx
    | next _ _ h => exact ih h

/-- **`Finishes` is `run`**: the end state is `run s n` for some `n`, and every state before it is
neither at `stop` nor took an exception. -/
theorem Finishes.run_eq {stop : W32} {s t : State} (h : Finishes stop s t) :
    ∃ n, run s n = t ∧ ∀ m < n, (run s m).pc ≠ stop := by
  induction h with
  | exit _ => exact ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | @exception s hne _ =>
    refine ⟨1, rfl, fun m hm => ?_⟩
    have : m = 0 := by omega
    subst this; exact hne
  | @next s t hne _ _ ih =>
    obtain ⟨n, hn, hfirst⟩ := ih
    refine ⟨n + 1, hn, fun m hm => ?_⟩
    cases m with
    | zero => exact hne
    | succ m => exact hfirst m (by omega)

/-- **What is observed at the end of a run**: a normal exit with the values of the output registers
and the bytes of the output memory regions, or an exception with its `Cause.ExcCode`. -/
inductive Outcome where
  | exit (outputs : List W32) (memory : List (Option UInt8))
  | exception (excCode : W32)
  deriving Repr, DecidableEq

/-- The virtual byte addresses of memory regions given as (base, length in bytes). -/
def regionBytes (rs : List (W32 × Nat)) : List W32 :=
  rs.flatMap fun r => (List.range r.2).map fun i => r.1 + BitVec.ofNat 32 i

/-- The outcome of the end state `t`, with output registers `outs` and output memory regions
`memOut` (base, length in bytes; read with `readMemByte`, so through the MMU). -/
def observe (outs : List Reg) (memOut : List (W32 × Nat)) (t : State) : Outcome :=
  if t.cp0Status &&& statusExlMask = 0#32 then
    .exit (outs.map (readReg t)) ((regionBytes memOut).map (readMemByte t))
  else .exception (causeExcCode t)

/-! ## The abstract machine -/

/-- An abstract state: `pc`, the pending branch target, the register values, the physical memory,
Kernel Mode and `Status.ERL` (which fix the address translation). -/
structure AState where
  pc : W32
  pb : Option W32
  regs : Reg → W32
  mem : W32 → UInt8
  km : Bool
  erl : Bool

/-- Register write on the abstract register function (`$zero` ignores writes, as `writeReg`). -/
def wr (R : Reg → W32) (r : Reg) (v : W32) : Reg → W32 :=
  fun j => if r ≠ 0 ∧ j = r then v else R j

/-- The effect of a non-control instruction: a register write, or an exception. -/
inductive Effect where
  | write (r : Reg) (v : W32)
  | trap (code : W32)

/-- **The non-control instructions** the executor knows, with their effect computed from the
register values `R` by the expression of the instruction's arm in `Semantics/Exec/*`: the integer
ALU (`add`/`sub` trap with Integer Overflow when they overflow), `syscall` and `break` (System Call,
Breakpoint), and the conditional traps `teq`…`tne` (Trap). -/
def simpleOp (R : Reg → W32) : Instruction → Option Effect
  | .add rs rt rd =>
    let sum := R (regIdx rs) + R (regIdx rt)
    some <| if addOverflows (asSigned (R (regIdx rs))) (asSigned (R (regIdx rt))) (asSigned sum)
      then .trap excCodeOv else .write (regIdx rd) sum
  | .sub rs rt rd =>
    let diff := R (regIdx rs) - R (regIdx rt)
    some <| if subOverflows (asSigned (R (regIdx rs))) (asSigned (R (regIdx rt))) (asSigned diff)
      then .trap excCodeOv else .write (regIdx rd) diff
  | .addu rs rt rd => some (.write (regIdx rd) (R (regIdx rs) + R (regIdx rt)))
  | .subu rs rt rd => some (.write (regIdx rd) (R (regIdx rs) - R (regIdx rt)))
  | .and rs rt rd => some (.write (regIdx rd) (R (regIdx rs) &&& R (regIdx rt)))
  | .or rs rt rd => some (.write (regIdx rd) (R (regIdx rs) ||| R (regIdx rt)))
  | .xor rs rt rd => some (.write (regIdx rd) (R (regIdx rs) ^^^ R (regIdx rt)))
  | .nor rs rt rd => some (.write (regIdx rd) (~~~(R (regIdx rs) ||| R (regIdx rt))))
  | .slt rs rt rd =>
    some (.write (regIdx rd) (if asSigned (R (regIdx rs)) < asSigned (R (regIdx rt)) then 1#32 else 0#32))
  | .sltu rs rt rd =>
    some (.write (regIdx rd) (if (R (regIdx rs)).toNat < (R (regIdx rt)).toNat then 1#32 else 0#32))
  | .mul rs rt rd => some (.write (regIdx rd) (R (regIdx rs) * R (regIdx rt)))
  | .mulu rs rt rd => some (.write (regIdx rd) (R (regIdx rs) * R (regIdx rt)))
  | .muh rs rt rd => some (.write (regIdx rd) (mulHiS (R (regIdx rs)) (R (regIdx rt))))
  | .muhu rs rt rd => some (.write (regIdx rd) (mulHiU (R (regIdx rs)) (R (regIdx rt))))
  | .div rs rt rd => some (.write (regIdx rd) (divOr BitVec.sdiv id (R (regIdx rs)) (R (regIdx rt))))
  | .mod rs rt rd =>
    some (.write (regIdx rd) (divOr BitVec.srem (fun _ => 0#32) (R (regIdx rs)) (R (regIdx rt))))
  | .divu rs rt rd => some (.write (regIdx rd) (divOr (· / ·) id (R (regIdx rs)) (R (regIdx rt))))
  | .modu rs rt rd =>
    some (.write (regIdx rd) (divOr (· % ·) (fun _ => 0#32) (R (regIdx rs)) (R (regIdx rt))))
  | .seleqz rs rt rd =>
    some (.write (regIdx rd) (if R (regIdx rt) = 0#32 then R (regIdx rs) else 0#32))
  | .selnez rs rt rd =>
    some (.write (regIdx rd) (if R (regIdx rt) = 0#32 then 0#32 else R (regIdx rs)))
  | .sll rd rt sh => some (.write (regIdx rd) (R (regIdx rt) <<< (sh.toNat % 32)))
  | .srl rd rt sh => some (.write (regIdx rd) (R (regIdx rt) >>> (sh.toNat % 32)))
  | .sra rd rt sh => some (.write (regIdx rd) ((R (regIdx rt)).sshiftRight (sh.toNat % 32)))
  | .sllv rd rt rs => some (.write (regIdx rd) (R (regIdx rt) <<< ((R (regIdx rs)).extractLsb 4 0).toNat))
  | .srlv rd rt rs => some (.write (regIdx rd) (R (regIdx rt) >>> ((R (regIdx rs)).extractLsb 4 0).toNat))
  | .srav rd rt rs =>
    some (.write (regIdx rd) ((R (regIdx rt)).sshiftRight ((R (regIdx rs)).extractLsb 4 0).toNat))
  | .addiu rs rt imm => some (.write (regIdx rt) (R (regIdx rs) + signExt16 imm))
  | .slti rs rt imm =>
    some (.write (regIdx rt) (if asSigned (R (regIdx rs)) < asSigned (signExt16 imm) then 1#32 else 0#32))
  | .sltiu rs rt imm =>
    some (.write (regIdx rt) (if (R (regIdx rs)).toNat < (signExt16 imm).toNat then 1#32 else 0#32))
  | .andi rs rt imm => some (.write (regIdx rt) (R (regIdx rs) &&& zeroExt16 imm))
  | .ori rs rt imm => some (.write (regIdx rt) (R (regIdx rs) ||| zeroExt16 imm))
  | .xori rs rt imm => some (.write (regIdx rt) (R (regIdx rs) ^^^ zeroExt16 imm))
  | .aui rs rt imm => some (.write (regIdx rt) (R (regIdx rs) + (zeroExt16 imm <<< 16)))
  | .lsa rs rt rd sa =>
    some (.write (regIdx rd) ((R (regIdx rs) <<< ((sa &&& 3#32).toNat + 1)) + R (regIdx rt)))
  | .rotr rd rt sa => some (.write (regIdx rd) ((R (regIdx rt)).rotateRight (sa.toNat % 32)))
  | .seb rd rt => some (.write (regIdx rd) (signExtLowByte (R (regIdx rt))))
  | .seh rd rt => some (.write (regIdx rd) (signExt16 (R (regIdx rt))))
  | .clz rs rd => some (.write (regIdx rd) (BitVec.ofNat 32 (countLeadingZeros (R (regIdx rs)))))
  | .bitswap rd rt => some (.write (regIdx rd) (bitswapWord (R (regIdx rt))))
  | .syscall _ => some (.trap excCodeSys)
  | .break _ => some (.trap excCodeBp)
  | _ => none

/-- **The delay-slot branches and `j`**: where control goes after the delay slot (the target if
taken, `pc + 8` if not), as in `Semantics/Exec/Branch.lean`, `Jump.lean`. -/
def branchOp (pc : W32) (R : Reg → W32) : Instruction → Option W32
  | .beq rs rt imm =>
    some (if R (regIdx rs) == R (regIdx rt) then pc + 4#32 + (signExt16 imm <<< 2) else pc + 8#32)
  | .bne rs rt imm =>
    some (if R (regIdx rs) == R (regIdx rt) then pc + 8#32 else pc + 4#32 + (signExt16 imm <<< 2))
  | .blez rs imm =>
    some (if asSigned (R (regIdx rs)) ≤ 0 then pc + 4#32 + (signExt16 imm <<< 2) else pc + 8#32)
  | .bgtz rs imm =>
    some (if 0 < asSigned (R (regIdx rs)) then pc + 4#32 + (signExt16 imm <<< 2) else pc + 8#32)
  | .bltz rs imm =>
    some (if asSigned (R (regIdx rs)) < 0 then pc + 4#32 + (signExt16 imm <<< 2) else pc + 8#32)
  | .bgez rs imm =>
    some (if 0 ≤ asSigned (R (regIdx rs)) then pc + 4#32 + (signExt16 imm <<< 2) else pc + 8#32)
  | .j target =>
    some (((pc + 4#32) &&& 0xf0000000#32) ||| ((target &&& 0x3FFFFFF#32) <<< 2))
  | _ => none

/-- **A control transfer** outside a delay slot: the next `pc`, the pending target (the delay slot's
or the forbidden slot's transfer), and the link register write, if any. -/
structure Ctl where
  pc : W32
  pb : Option W32
  link : Option (Reg × W32) := none

/-- **The control transfers** the executor knows, as in `Semantics/Exec/Branch.lean` and
`Jump.lean`: the delay-slot branches, `j`, the linking jumps `jal`, `jalr`/`jalr.hb` (`jr` is `jalr`
with `rd = 0`), `nal`, `bal`, the compact branches without a link condition (`bc`, `balc`, `beqc` …
`bnezc`, `bovc`, `bnvc`) and the compact jumps `jic`, `jialc`. A register jump's target is the
register's value: when it is not a known address the next step is stuck (no instruction there). Not
handled: the compact branches that link and then compare (`b*zalc`). -/
def ctlOp (pc : W32) (R : Reg → W32) : Instruction → Option Ctl
  | .jal target => some ⟨pc + 4#32,
      some (((pc + 4#32) &&& 0xf0000000#32) ||| ((target &&& 0x3FFFFFF#32) <<< 2)), some (31, pc + 4#32 + 4#32)⟩
  | .jalr rs rd => some ⟨pc + 4#32, some (R (regIdx rs)), some (regIdx rd, pc + 4#32 + 4#32)⟩
  | .jalrHb rs rd => some ⟨pc + 4#32, some (R (regIdx rs)), some (regIdx rd, pc + 4#32 + 4#32)⟩
  | .nal _ => some ⟨pc + 4#32, some (pc + 8#32), some (31, pc + 8#32)⟩
  | .bal imm => some ⟨pc + 4#32, some (pc + 4#32 + (signExt16 imm <<< 2)), some (31, pc + 4#32 + 4#32)⟩
  | .bc off => some ⟨pc + 4#32 + (signExt26 off <<< 2), none, none⟩
  | .balc off => some ⟨pc + 4#32 + (signExt26 off <<< 2), none, some (31, pc + 4#32)⟩
  | .jic rt off => some ⟨R (regIdx rt) + signExt16 off, none, none⟩
  | .jialc rt off => some ⟨R (regIdx rt) + signExt16 off, none, some (31, pc + 4#32)⟩
  | .beqc rs rt off => compact pc (R (regIdx rs) == R (regIdx rt)) (signExt16 off <<< 2)
  | .bnec rs rt off => compact pc (R (regIdx rs) != R (regIdx rt)) (signExt16 off <<< 2)
  | .bltc rs rt off =>
    compact pc (decide (asSigned (R (regIdx rs)) < asSigned (R (regIdx rt)))) (signExt16 off <<< 2)
  | .bgec rs rt off =>
    compact pc (decide (asSigned (R (regIdx rt)) ≤ asSigned (R (regIdx rs)))) (signExt16 off <<< 2)
  | .bltuc rs rt off => compact pc (BitVec.ult (R (regIdx rs)) (R (regIdx rt))) (signExt16 off <<< 2)
  | .bgeuc rs rt off => compact pc (!BitVec.ult (R (regIdx rs)) (R (regIdx rt))) (signExt16 off <<< 2)
  | .blezc rt off => compact pc (decide (asSigned (R (regIdx rt)) ≤ 0)) (signExt16 off <<< 2)
  | .bgezc rt off => compact pc (decide (0 ≤ asSigned (R (regIdx rt)))) (signExt16 off <<< 2)
  | .bgtzc rt off => compact pc (decide (0 < asSigned (R (regIdx rt)))) (signExt16 off <<< 2)
  | .bltzc rt off => compact pc (decide (asSigned (R (regIdx rt)) < 0)) (signExt16 off <<< 2)
  | .beqzc rs off => compact pc (R (regIdx rs) == 0#32) (signExt21 off <<< 2)
  | .bnezc rs off => compact pc (R (regIdx rs) != 0#32) (signExt21 off <<< 2)
  | .bovc rs rt off => compact pc
      (addOverflows (asSigned (R (regIdx rs))) (asSigned (R (regIdx rt)))
        (asSigned (R (regIdx rs) + R (regIdx rt)))) (signExt16 off <<< 2)
  | .bnvc rs rt off => compact pc
      (!addOverflows (asSigned (R (regIdx rs))) (asSigned (R (regIdx rt)))
        (asSigned (R (regIdx rs) + R (regIdx rt)))) (signExt16 off <<< 2)
  | i => (branchOp pc R i).map fun t => ⟨pc + 4#32, some t, none⟩
where
  /-- A conditional compact branch: taken, `pc` is the target at once; not taken, the next
  instruction is in the forbidden slot (`pending := pc + 8`, `Exec/Branch.lean`). -/
  compact (pc : W32) (c : Bool) (o : W32) : Option Ctl :=
    some (if c then ⟨pc + 4#32 + o, none, none⟩ else ⟨pc + 4#32, some (pc + 8#32), none⟩)

/-- The state after a control transfer. -/
def Ctl.apply (s : State) (c : Ctl) : State :=
  match c.link with
  | none => { s with pc := c.pc, pendingBranch := c.pb }
  | some (r, v) => { writeReg s r v with pc := c.pc, pendingBranch := c.pb }

/-- A store at physical `pa` of `n` bytes does not touch the program's words. -/
def storeSafe (c : Code) (km erl : Bool) (pa : W32) (n : Nat) : Bool :=
  (List.range c.words.length).all fun k =>
    match aWordPA km erl (c.addr k) with
    | none => true
    | some q => (List.range 4).all fun j => (List.range n).all fun i =>
        q + BitVec.ofNat 32 j != pa + BitVec.ofNat 32 i

/-- The effect of a load or store. -/
inductive MemEffect where
  | load (r : Reg) (v : W32)
  | store (M : W32 → UInt8)
  | fault (code : W32)
  | overwritesCode

/-- **Loads and stores** (`lb lbu lh lhu lw sb sh sw`), as in `Semantics/Exec/Memory.lean`: a
misaligned or inaccessible address is an Address Error (AdEL for a load, AdES for a store); a store
that would overwrite the program's own words is not handled (`overwritesCode`, the run is stuck). -/
def memOp (c : Code) (a : AState) : Instruction → Option MemEffect
  | .lw rs rt imm => some <|
    match aReadWord a.mem a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdEL
    | some v => .load (regIdx rt) v
  | .lh rs rt imm => some <|
    match aReadHalf a.mem a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdEL
    | some h => .load (regIdx rt) (signExt16 h)
  | .lhu rs rt imm => some <|
    match aReadHalf a.mem a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdEL
    | some h => .load (regIdx rt) h
  | .lb rs rt imm => some <|
    match aReadByte a.mem a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdEL
    | some b => .load (regIdx rt) (signExtByte b)
  | .lbu rs rt imm => some <|
    match aReadByte a.mem a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdEL
    | some b => .load (regIdx rt) (zeroExtByte b)
  | .sw rs rt imm => some <|
    match aWordPA a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdES
    | some pa => if storeSafe c a.km a.erl pa 4 then .store (aWriteWord a.mem pa (a.regs (regIdx rt)))
      else .overwritesCode
  | .sh rs rt imm => some <|
    match aHalfPA a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdES
    | some pa => if storeSafe c a.km a.erl pa 2 then .store (aWriteHalf a.mem pa (a.regs (regIdx rt)))
      else .overwritesCode
  | .sb rs rt imm => some <|
    match aBytePA a.km a.erl (a.regs (regIdx rs) + signExt16 imm) with
    | none => .fault excCodeAdES
    | some pa => if storeSafe c a.km a.erl pa 1 then
        .store (aWriteByte a.mem pa ((a.regs (regIdx rt)) &&& 0xff#32).toNat.toUInt8)
      else .overwritesCode
  | _ => none

/-- The result of one abstract step. -/
inductive AStep where
  | next (b : AState)
  | trap (code : W32)
  | stuck

/-- **One abstract step**: the instruction at `pc`. A register write advances (to the pending
target, in a delay slot); a trap ends the run; a control transfer outside a delay slot moves `pc`,
records the pending target and writes its link register (`ctlOp`). `stuck`: no instruction there
(e.g. a register jump to an address outside the program), an instruction the executor does not know,
or a control transfer in a delay slot. -/
def astep (c : Code) (a : AState) : AStep :=
  match c.instrAt a.pc with
  | none => .stuck
  | some i =>
    match memOp c a i with
    | some (.load r v) =>
      .next ⟨(match a.pb with | none => a.pc + 4#32 | some t => t), none, wr a.regs r v, a.mem, a.km,
        a.erl⟩
    | some (.store M) =>
      .next ⟨(match a.pb with | none => a.pc + 4#32 | some t => t), none, a.regs, M, a.km, a.erl⟩
    | some (.fault code) => .trap code
    | some .overwritesCode => .stuck
    | none =>
    match simpleOp a.regs i with
    | some (.write r v) =>
      .next ⟨(match a.pb with | none => a.pc + 4#32 | some t => t), none, wr a.regs r v, a.mem, a.km,
        a.erl⟩
    | some (.trap code) => .trap code
    | none =>
      match a.pb with
      | none =>
        match ctlOp a.pc a.regs i with
        | some ⟨pc', pb', none⟩ => .next ⟨pc', pb', a.regs, a.mem, a.km, a.erl⟩
        | some ⟨pc', pb', some (r, v)⟩ => .next ⟨pc', pb', wr a.regs r v, a.mem, a.km, a.erl⟩
        | none => .stuck
      | some _ => .stuck

/-- How an abstract run ends. -/
inductive AEnd where
  | exit (a : AState)
  | trap (code : W32)

/-- The outcome an abstract end describes, with output registers `outs` and output memory regions
`memOut`. -/
def AEnd.observe (outs : List Reg) (memOut : List (W32 × Nat)) : AEnd → Outcome
  | .exit a => .exit (outs.map a.regs) ((regionBytes memOut).map (aReadByte a.mem a.km a.erl))
  | .trap code => .exception code

/-- **The abstract run from `a` ends in an `AEnd` satisfying `P`** (continuation style, so that a
case split on a branch condition proves `P` on each path). -/
inductive Ends (c : Code) (P : AEnd → Prop) : AState → Prop
  | exit {a : AState} : a.pc = c.exit → P (.exit a) → Ends c P a
  | next {a b : AState} : a.pc ≠ c.exit → astep c a = .next b → Ends c P b → Ends c P a
  | trap {a : AState} {code : W32} : a.pc ≠ c.exit → astep c a = .trap code → P (.trap code) →
      Ends c P a

/-- The tactic's form of a step: the goal becomes the match on `astep`, which reduces by
evaluation. -/
theorem Ends.step {c : Code} {P : AEnd → Prop} {a : AState} (hne : a.pc ≠ c.exit)
    (h : match astep c a with
      | .next b => Ends c P b
      | .trap code => P (.trap code)
      | .stuck => False) : Ends c P a := by
  cases hs : astep c a with
  | next b => rw [hs] at h; exact .next hne hs h
  | trap code => rw [hs] at h; exact .trap hne hs h
  | stuck => rw [hs] at h; exact h.elim

/-- `a` describes `s`. -/
structure Abs (a : AState) (s : State) : Prop where
  pc : s.pc = a.pc
  pb : s.pendingBranch = a.pb
  regs : ∀ j, readReg s j = a.regs j
  memRel : MemRel s a.mem a.km a.erl

/-! ## Soundness -/

theorem readReg_writeReg_wr (s : State) (r : Reg) (v : W32) (hs : s.regs.size = 32) (j : Reg) :
    readReg (writeReg s r v) j = wr (readReg s) r v j := by
  unfold writeReg wr
  by_cases h0 : r = 0
  · simp [h0]
  · have hb : (r == 0) = false := by simpa using h0
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, h0, not_false_eq_true, true_and]
    unfold readReg
    by_cases hj : j = r
    · subst hj; simp [Array.getD, Array.set!, Array.setIfInBounds, hs, j.isLt]
    · have : r.val ≠ j.val := fun h => hj (Fin.ext h).symm
      simp [hj, Array.getD, Array.set!, Array.setIfInBounds]
      split <;> simp_all

theorem writeReg_size (s : State) (r : Reg) (v : W32) (hs : s.regs.size = 32) :
    (writeReg s r v).regs.size = 32 := by
  unfold writeReg; split
  · exact hs
  · simp [Array.set!, hs]

/-- The register-write arm of `execInstr` (any delay-slot state). -/
theorem execInstr_write (s : State) (i : Instruction) (r : Reg) (v : W32)
    (h : simpleOp (readReg s) i = some (.write r v)) : execInstr s i = mkNext s (writeReg s r v) := by
  cases i <;> simp only [simpleOp, reduceCtorEq, Option.some.injEq] at h
  all_goals first
    | (simp only [Effect.write.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)
    | (split at h
       · cases h
       · rename_i hov
         simp only [Effect.write.injEq] at h; obtain ⟨rfl, rfl⟩ := h
         rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
         exec_unfold
         simp only [hov, Bool.false_eq_true, ↓reduceIte]
         try rfl)

/-- The trap arm of `execInstr` (any delay-slot state). -/
theorem execInstr_trap (s : State) (i : Instruction) (code : W32)
    (h : simpleOp (readReg s) i = some (.trap code)) :
    execInstr s i = takeException s code ∧ code.toNat < 32 := by
  cases i <;> simp only [simpleOp, reduceCtorEq, Option.some.injEq] at h
  all_goals first
    | (simp only [Effect.trap.injEq] at h; subst h
       exact ⟨by rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]; rfl, by decide⟩)
    | (split at h
       · rename_i hov
         simp only [Effect.trap.injEq] at h; subst h
         refine ⟨?_, by decide⟩
         rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
         exec_unfold
         simp only [hov, ↓reduceIte]
       · cases h)

/-- The branch arm of `execInstr`, outside a delay slot. -/
theorem execInstr_branch (s : State) (i : Instruction) (t : W32) (hpb : s.pendingBranch = none)
    (h : branchOp s.pc (readReg s) i = some t) :
    execInstr s i = { s with pc := s.pc + 4#32, pendingBranch := some t } := by
  cases i <;> simp only [branchOp, reduceCtorEq, Option.some.injEq] at h
  all_goals
    subst h
    rw [execInstr_eq_body s _ (Or.inr hpb) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    all_goals first | rfl | (split <;> simp_all)

-- one proof script for every control transfer: in some arms the case hypothesis is not needed
set_option linter.unusedSimpArgs false in
/-- The control-transfer arm of `execInstr`, outside a delay slot. -/
theorem execInstr_ctl (s : State) (i : Instruction) (c : Ctl) (hpb : s.pendingBranch = none)
    (h : ctlOp s.pc (readReg s) i = some c) : execInstr s i = c.apply s := by
  cases i <;> simp only [ctlOp, ctlOp.compact, branchOp, reduceCtorEq, Option.some.injEq,
    Option.map_some, Option.map_none] at h
  all_goals
    subst h
    rw [execInstr_eq_body s _ (Or.inr hpb) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    all_goals first
      | rfl
      | (split <;> rename_i hc <;> simp only [hc, ↓reduceIte, Ctl.apply] <;> rfl)

/-- The bytes a store may change: every byte outside `[pa, pa + n)` is unchanged. -/
def WritesOnly (M M0 : W32 → UInt8) (pa : W32) (n : Nat) : Prop :=
  ∀ x, (∀ i < n, pa + BitVec.ofNat 32 i ≠ x) → M x = M0 x

theorem writesOnly_byte (M : W32 → UInt8) (pa : W32) (b : UInt8) :
    WritesOnly (aWriteByte M pa b) M pa 1 := by
  intro x hx
  have h0 := hx 0 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [aWriteByte, aPut, h0]

theorem writesOnly_half (M : W32 → UInt8) (pa v : W32) :
    WritesOnly (aWriteHalf M pa v) M pa 2 := by
  intro x hx
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [aWriteHalf, aPut, h0, h1]

theorem writesOnly_word (M : W32 → UInt8) (pa v : W32) :
    WritesOnly (aWriteWord M pa v) M pa 4 := by
  intro x hx
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
  have h2 := hx 2 (by omega); have h3 := hx 3 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [aWriteWord, aPut, h0, h1, h2, h3]

/-- A store that `storeSafe` admits leaves every word of the program readable as before. -/
theorem storeSafe_fetch {c : Code} {km erl : Bool} {M M0 : W32 → UInt8} {pa : W32} {n : Nat}
    (hs : storeSafe c km erl pa n = true) (hw : WritesOnly M M0 pa n) {k : Nat}
    (hk : k < c.words.length) : aReadWord M km erl (c.addr k) = aReadWord M0 km erl (c.addr k) := by
  unfold storeSafe at hs
  rw [List.all_eq_true] at hs
  have hk' := hs k (List.mem_range.2 hk)
  unfold aReadWord
  cases hq : aWordPA km erl (c.addr k) with
  | none => rfl
  | some q =>
    rw [hq] at hk'
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hk'
    have hb : ∀ j < 4, M (q + BitVec.ofNat 32 j) = M0 (q + BitVec.ofNat 32 j) :=
      fun j hj => hw _ (fun i hi h => hk' j hj i hi h.symm)
    have e0 := hb 0 (by omega)
    simp only [BitVec.add_zero] at e0
    simp only [Option.map_some]
    rw [e0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

/-- The load arm of `execInstr` (any delay-slot state). -/
theorem execInstr_load {c : Code} {a : AState} {s : State} {i : Instruction} {r : Reg} {v : W32}
    (hm : MemRel s a.mem a.km a.erl) (hR : a.regs = readReg s)
    (h : memOp c a i = some (.load r v)) : execInstr s i = mkNext s (writeReg s r v) := by
  cases i <;> simp only [memOp, reduceCtorEq, Option.some.injEq] at h
  all_goals rw [hR] at h
  all_goals first
    | (split at h <;> (try split at h) <;> simp only [reduceCtorEq] at h <;> done)
    | (rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
       exec_unfold
       first | rw [hm.readWord] | rw [hm.readHalf] | rw [hm.readByte]
       split at h <;> rename_i heq <;> simp only [reduceCtorEq, MemEffect.load.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp only [heq])

/-- The fault arm of a load or store: Address Error. -/
theorem execInstr_fault {c : Code} {a : AState} {s : State} {i : Instruction} {code : W32}
    (hm : MemRel s a.mem a.km a.erl) (hR : a.regs = readReg s)
    (h : memOp c a i = some (.fault code)) :
    ∃ va, execInstr s i = takeAddressException s code va ∧ code.toNat < 32 := by
  cases i <;> simp only [memOp, reduceCtorEq, Option.some.injEq] at h
  all_goals
    rw [hR] at h
    rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    first
      | rw [hm.readWord]
      | rw [hm.readHalf]
      | rw [hm.readByte]
      | rw [hm.writeWord]
      | rw [hm.writeHalf]
      | rw [hm.writeByte]
    split at h
    · rename_i heq
      simp only [MemEffect.fault.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · simp only [heq, Option.map_none]; rfl
      · decide
    · (try split at h) <;> simp only [reduceCtorEq] at h

/-- The store arm: the state after the store, with the abstract memory it describes. -/
theorem execInstr_store {c : Code} {a : AState} {s : State} {i : Instruction} {M : W32 → UInt8}
    (hm : MemRel s a.mem a.km a.erl) (hR : a.regs = readReg s)
    (h : memOp c a i = some (.store M)) :
    ∃ t pa n, execInstr s i = mkNext s t ∧ t.regs = s.regs ∧ t.cp0Status = s.cp0Status ∧
      t.standby = s.standby ∧ t.pc = s.pc ∧ t.pendingBranch = s.pendingBranch ∧
      MemRel t M a.km a.erl ∧ storeSafe c a.km a.erl pa n = true ∧ WritesOnly M a.mem pa n := by
  cases i <;> simp only [memOp, reduceCtorEq, Option.some.injEq] at h
  case sw rs rt imm =>
    rw [hR] at h
    rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    rw [hm.writeWord]
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i pa heq
      split at h
      · rename_i hsafe
        simp only [MemEffect.store.injEq] at h
        subst h
        simp only [heq, Option.map_some]
        exact ⟨_, pa, _, rfl, rfl, rfl, rfl, rfl, rfl, (hm.put4 pa _).of_eq rfl rfl, hsafe,
          writesOnly_word _ _ _⟩
      · simp only [reduceCtorEq] at h
  case sh rs rt imm =>
    rw [hR] at h
    rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    rw [hm.writeHalf]
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i pa heq
      split at h
      · rename_i hsafe
        simp only [MemEffect.store.injEq] at h
        subst h
        simp only [heq, Option.map_some]
        exact ⟨_, pa, _, rfl, rfl, rfl, rfl, rfl, rfl, (hm.put2 pa _).of_eq rfl rfl, hsafe,
          writesOnly_half _ _ _⟩
      · simp only [reduceCtorEq] at h
  case sb rs rt imm =>
    rw [hR] at h
    rw [execInstr_eq_body s _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    exec_unfold
    rw [hm.writeByte]
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i pa heq
      split at h
      · rename_i hsafe
        simp only [MemEffect.store.injEq] at h
        subst h
        simp only [heq, Option.map_some]
        exact ⟨_, pa, _, rfl, rfl, rfl, rfl, rfl, rfl, (hm.put pa _).of_eq rfl rfl, hsafe,
          writesOnly_byte _ _ _⟩
      · simp only [reduceCtorEq] at h
  all_goals (rw [hR] at h; split at h <;> simp only [reduceCtorEq] at h)

theorem causeExcCode_takeException (s : State) (code : W32) (h : code.toNat < 32) :
    causeExcCode (timerTick (takeException s code)) = code := by
  have hc : code &&& 31#32 = code := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    rw [show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h1 : ~~~(causeExcCodeMask ||| causeCeMask) &&& causeExcCodeMask = 0#32 := by decide
  have h2 : causeCeMask &&& causeExcCodeMask = 0#32 := by decide
  simp only [causeExcCode, timerTick, takeException, exceptionEntry]
  generalize (if (s.cp0Status &&& statusExlMask != 0#32) = true then s.cp0Cause
          else if s.pendingBranch.isSome = true then s.cp0Cause ||| causeBdMask
          else s.cp0Cause &&& ~~~causeBdMask) = X
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_assoc, h1,
    BitVec.and_assoc, BitVec.and_assoc, h2, BitVec.and_zero, BitVec.and_zero, BitVec.zero_or,
    BitVec.or_zero, BitVec.and_self]
  rw [show causeExcCodeMask = 124#32 from rfl, excCode_field_roundtrip, hc]

theorem exl_takeException (s : State) (code : W32) :
    (timerTick (takeException s code)).cp0Status &&& statusExlMask ≠ 0#32 := by
  simp only [timerTick, takeException, exceptionEntry, statusExlMask]
  intro h
  have := congrArg (fun x => x.getLsbD 1) h
  simp at this

/-- **Soundness of one abstract step**, `next` case. -/
theorem astep_next_sound {c : Code} {a b : AState} {s : State} (hv : c.valid = true)
    (hf : Frame c s) (ha : Abs a s) (h : astep c a = .next b) :
    Abs b (step s) ∧ Frame c (step s) ∧ ¬ TakesException s := by
  have hR : a.regs = readReg s := funext fun j => (ha.regs j).symm
  have frameW : ∀ (r : Reg) (v : W32) (x : State), x.physMem = s.physMem →
      x.cp0Status = s.cp0Status → x.standby = s.standby → x.regs = (writeReg s r v).regs →
      Frame c x := by
    intro r v x hm hs hsb hr
    refine hf.of_eq hm hs hsb (by rw [hr]; exact writeReg_size s r v hf.regFile) ?_
    show (x.regs.getD 0 0#32) = 0#32
    rw [hr]
    show readReg (writeReg s r v) 0 = 0#32
    rw [readReg_writeReg_wr s r v hf.regFile]; simp only [wr]
    split
    · rename_i h0; exact absurd h0.2.symm h0.1
    · exact hf.zeroReg
  have noExc : ∀ x : State, step s = x → x.cp0Status = s.cp0Status → ¬ TakesException s := by
    intro x hstep hx hte
    apply hte
    rw [hstep, hx]; exact hf.exlClear
  unfold astep at h
  split at h
  · cases h
  · rename_i i hi
    rw [← ha.pc] at hi
    obtain ⟨w, hfetch, hdec⟩ := hf.fetch_at hv hi
    have hstep := step_fetches_from_memory s w i hfetch hdec hf.executes
    -- a register write (load or ALU), in or out of a delay slot
    have writeCase : ∀ (r : Reg) (v : W32), execInstr s i = mkNext s (writeReg s r v) →
        b = ⟨(match a.pb with | none => a.pc + 4#32 | some t => t), none, wr a.regs r v, a.mem, a.km,
          a.erl⟩ →
        Abs b (step s) ∧ Frame c (step s) ∧ ¬ TakesException s := by
      intro r v hex hb
      subst hb
      rw [hex] at hstep
      unfold mkNext advance at hstep
      cases hpb : s.pendingBranch with
      | none =>
        rw [hpb] at hstep
        have hapb : a.pb = none := by rw [← ha.pb, hpb]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hstep, hapb]; simp [writeReg_pc, ha.pc]
        · rw [hstep]; simp [writeReg_proj_pendingBranch, hpb]
        · intro j; rw [hstep]
          show readReg (writeReg s r v) j = _
          rw [readReg_writeReg_wr s r v hf.regFile j, hR]
        · rw [hstep]; exact ha.memRel.of_eq (by simp [writeReg_proj_mem])
            (by simp [writeReg_proj_cp0Status])
        · exact frameW r v _ (by rw [hstep]; simp [writeReg_proj_mem])
            (by rw [hstep]; simp [writeReg_proj_cp0Status])
            (by rw [hstep]; simp [writeReg_proj_standby]) (by rw [hstep]; rfl)
        · exact noExc _ hstep (by simp [writeReg_proj_cp0Status])
      | some t =>
        rw [hpb] at hstep
        have hapb : a.pb = some t := by rw [← ha.pb, hpb]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hstep, hapb]; rfl
        · rw [hstep]; rfl
        · intro j; rw [hstep]
          show readReg (writeReg s r v) j = _
          rw [readReg_writeReg_wr s r v hf.regFile j, hR]
        · rw [hstep]; exact ha.memRel.of_eq (by simp [writeReg_proj_mem])
            (by simp [writeReg_proj_cp0Status])
        · exact frameW r v _ (by rw [hstep]; simp [writeReg_proj_mem])
            (by rw [hstep]; simp [writeReg_proj_cp0Status])
            (by rw [hstep]; simp [writeReg_proj_standby]) (by rw [hstep]; rfl)
        · exact noExc _ hstep (by simp [writeReg_proj_cp0Status])
    split at h
    · rename_i r v hmo
      cases h
      exact writeCase r v (execInstr_load ha.memRel hR hmo) rfl
    · rename_i M hmo
      cases h
      obtain ⟨t, pa, n, hex, hreg, hst, hsb, hpc, hpb, hrel, hsafe, hwo⟩ :=
        execInstr_store ha.memRel hR hmo
      rw [hex] at hstep
      unfold mkNext advance at hstep
      have hfr : ∀ x : State, x.physMem = t.physMem → x.cp0Status = s.cp0Status →
          x.standby = s.standby → x.regs = s.regs → Frame c x ∧ MemRel x M a.km a.erl := by
        intro x hxm hxs hxsb hxr
        have hrel' : MemRel x M a.km a.erl := hrel.of_eq hxm (by rw [hxs, hst])
        refine ⟨⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_⟩, hrel'⟩
        · rw [hrel'.readWord, storeSafe_fetch hsafe hwo hk, ← ha.memRel.readWord]
          exact hf.fetch k hk
        · rw [hxsb]; exact hf.awake
        · unfold interruptsEnabled; rw [hxs]; exact hf.interruptsOff
        · rw [hxr]; exact hf.regFile
        · show x.regs.getD 0 0#32 = 0#32
          rw [hxr]; exact hf.zeroReg
        · rw [hxs]; exact hf.exlClear
      cases hspb : s.pendingBranch with
      | none =>
        rw [hpb, hspb] at hstep
        have hapb : a.pb = none := by rw [← ha.pb, hspb]
        obtain ⟨hF, hM⟩ := hfr (step s) (by rw [hstep]; rfl) (by rw [hstep]; dsimp only; exact hst)
          (by rw [hstep]; dsimp only; exact hsb) (by rw [hstep]; dsimp only; exact hreg)
        refine ⟨⟨?_, ?_, ?_, hM⟩, hF, noExc _ hstep (by simp [hst])⟩
        · rw [hstep, hapb]; simp [hpc, ha.pc]
        · rw [hstep]; simp
        · intro j; rw [hstep]
          show t.regs.getD j.val 0#32 = _
          rw [hreg]; exact ha.regs j
      | some tg =>
        rw [hpb, hspb] at hstep
        have hapb : a.pb = some tg := by rw [← ha.pb, hspb]
        obtain ⟨hF, hM⟩ := hfr (step s) (by rw [hstep]; rfl) (by rw [hstep]; dsimp only; exact hst)
          (by rw [hstep]; dsimp only; exact hsb) (by rw [hstep]; dsimp only; exact hreg)
        refine ⟨⟨?_, ?_, ?_, hM⟩, hF, noExc _ hstep (by simp [hst])⟩
        · rw [hstep, hapb]; rfl
        · rw [hstep]; rfl
        · intro j; rw [hstep]
          show t.regs.getD j.val 0#32 = _
          rw [hreg]; exact ha.regs j
    · cases h
    · cases h
    · rename_i hmo
      split at h
      · rename_i r v hw
        rw [hR] at hw
        cases h
        exact writeCase r v (execInstr_write s i r v hw) rfl
      · cases h
      · split at h
        · rename_i hpb
          have hpb' : s.pendingBranch = none := by rw [ha.pb, hpb]
          split at h
          · rename_i pc' pb' hct
            rw [hR, ← ha.pc] at hct
            cases h
            rw [execInstr_ctl s i _ hpb' hct] at hstep
            unfold Ctl.apply at hstep
            refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · rw [hstep]; rfl
            · rw [hstep]; rfl
            · intro j; rw [hstep]; exact ha.regs j
            · rw [hstep]; exact ha.memRel.of_eq rfl rfl
            · rw [hstep]; exact hf.of_eq rfl rfl rfl hf.regFile hf.zeroReg
            · exact noExc _ hstep rfl
          · rename_i pc' pb' r v hct
            rw [hR, ← ha.pc] at hct
            cases h
            rw [execInstr_ctl s i _ hpb' hct] at hstep
            unfold Ctl.apply at hstep
            refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · rw [hstep]; rfl
            · rw [hstep]; rfl
            · intro j; rw [hstep]
              show readReg (writeReg s r v) j = _
              rw [readReg_writeReg_wr s r v hf.regFile j, hR]
            · rw [hstep]; exact ha.memRel.of_eq (by simp [writeReg_proj_mem])
                (by simp [writeReg_proj_cp0Status])
            · exact frameW r v _ (by rw [hstep]; simp [writeReg_proj_mem])
                (by rw [hstep]; simp [writeReg_proj_cp0Status])
                (by rw [hstep]; simp [writeReg_proj_standby]) (by rw [hstep]; rfl)
            · exact noExc _ hstep (by simp [writeReg_proj_cp0Status])
          · cases h
        · cases h

/-- **Soundness of one abstract step**, `trap` case. -/
theorem astep_trap_sound {c : Code} {a : AState} {s : State} {code : W32} (hv : c.valid = true)
    (hf : Frame c s) (ha : Abs a s) (h : astep c a = .trap code) :
    TakesException s ∧ causeExcCode (step s) = code := by
  have hR : a.regs = readReg s := funext fun j => (ha.regs j).symm
  unfold astep at h
  split at h
  · cases h
  · rename_i i hi
    rw [← ha.pc] at hi
    obtain ⟨w, hfetch, hdec⟩ := hf.fetch_at hv hi
    have hstep := step_fetches_from_memory s w i hfetch hdec hf.executes
    split at h
    · cases h
    · cases h
    · rename_i code' hmo
      cases h
      obtain ⟨va, hex, hlt⟩ := execInstr_fault ha.memRel hR hmo
      rw [hex] at hstep
      refine ⟨?_, ?_⟩
      · unfold TakesException; rw [hstep]
        exact exl_takeException { s with cp0BadVAddr := va } code
      · rw [hstep]; exact causeExcCode_takeException { s with cp0BadVAddr := va } code hlt
    · cases h
    · split at h
      · cases h
      · rename_i code' hw
        cases h
        rw [hR] at hw
        obtain ⟨hex, hlt⟩ := execInstr_trap s i code hw
        rw [hex] at hstep
        refine ⟨?_, ?_⟩
        · unfold TakesException; rw [hstep]; exact exl_takeException s code
        · rw [hstep]; exact causeExcCode_takeException s code hlt
      · split at h
        · split at h <;> cases h
        · cases h

/-- **Soundness of the abstract run**: if the abstract run from `a` ends in some `e` with `P e`, then
`step` from any state `s` described by `a` (in the frame) ends in a state `t` whose outcome is the
one `e` describes. -/
theorem Ends.sound {c : Code} {P : AEnd → Prop} (hv : c.valid = true) {a : AState}
    (h : Ends c P a) : ∀ {s : State}, Frame c s → Abs a s →
      ∃ t e, Finishes c.exit s t ∧ P e ∧ ∀ outs memOut, observe outs memOut t = e.observe outs memOut := by
  induction h with
  | @exit a hpc hP =>
    intro s hf ha
    refine ⟨s, .exit a, .exit (by rw [ha.pc, hpc]), hP, fun outs memOut => ?_⟩
    simp only [observe, hf.exlClear, ↓reduceIte, AEnd.observe]
    congr 1
    · exact List.map_congr_left (fun j _ => ha.regs j)
    · exact List.map_congr_left (fun va _ => ha.memRel.readByte va)
  | @next a b hne hs _ ih =>
    intro s hf ha
    obtain ⟨hb, hf', hnx⟩ := astep_next_sound hv hf ha hs
    obtain ⟨t, e, hfin, hP, hobs⟩ := ih hf' hb
    exact ⟨t, e, .next (by rw [ha.pc]; exact hne) hnx hfin, hP, hobs⟩
  | @trap a code hne hs hP =>
    intro s hf ha
    obtain ⟨hx, hcode⟩ := astep_trap_sound hv hf ha hs
    refine ⟨_root_.step s, .trap code, .exception (by rw [ha.pc]; exact hne) hx, hP,
      fun outs memOut => ?_⟩
    unfold TakesException at hx
    simp only [observe, AEnd.observe, hx, ↓reduceIte, hcode]

/-- The memory relation of a state with its own bytes, mode and `ERL`. -/
theorem MemRel.self (s : State) :
    MemRel s (fun pa => (s.physMem.get? pa).getD 0) (kernelMode s) (erlSet s) :=
  ⟨fun _ => rfl, rfl, rfl⟩

end Equiv
