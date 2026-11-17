import Semantics.Specs.Lemmas
import Semantics.Specs.Fetch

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
  registers, or an exception with its `Cause.ExcCode`.
* `AState`, `astep`, `Ends`: an abstract machine over `pc`, the pending branch and a register
  function, for the instructions the executor knows (the integer ALU without memory, `add`/`sub`
  with their overflow trap, `syscall`, `break`, the delay-slot branches and `j`). `Ends.sound` is the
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

/-- **What is observed at the end of a run**: a normal exit with the values of the output registers,
or an exception with its `Cause.ExcCode`. -/
inductive Outcome where
  | exit (outputs : List W32)
  | exception (excCode : W32)
  deriving Repr, DecidableEq

/-- The outcome of the end state `t`, with output registers `outs`. -/
def observe (outs : List Reg) (t : State) : Outcome :=
  if t.cp0Status &&& statusExlMask = 0#32 then .exit (outs.map (readReg t))
  else .exception (causeExcCode t)

/-! ## The abstract machine -/

/-- An abstract state: `pc`, the pending branch target, the register values. -/
structure AState where
  pc : W32
  pb : Option W32
  regs : Reg → W32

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

/-- The result of one abstract step. -/
inductive AStep where
  | next (b : AState)
  | trap (code : W32)
  | stuck

/-- **One abstract step**: the instruction at `pc`. A register write advances (to the pending
target, in a delay slot); a trap ends the run; a branch outside a delay slot records where control
goes. `stuck`: no instruction there, an instruction the executor does not know, or a branch in a
delay slot. -/
def astep (c : Code) (a : AState) : AStep :=
  match c.instrAt a.pc with
  | none => .stuck
  | some i =>
    match simpleOp a.regs i with
    | some (.write r v) =>
      .next ⟨(match a.pb with | none => a.pc + 4#32 | some t => t), none, wr a.regs r v⟩
    | some (.trap code) => .trap code
    | none =>
      match a.pb with
      | none =>
        match branchOp a.pc a.regs i with
        | some t => .next ⟨a.pc + 4#32, some t, a.regs⟩
        | none => .stuck
      | some _ => .stuck

/-- How an abstract run ends. -/
inductive AEnd where
  | exit (a : AState)
  | trap (code : W32)

/-- The outcome an abstract end describes, with output registers `outs`. -/
def AEnd.observe (outs : List Reg) : AEnd → Outcome
  | .exit a => .exit (outs.map a.regs)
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
    split at h
    · rename_i r v hw
      rw [hR] at hw
      cases h
      rw [execInstr_write s i r v hw] at hstep
      unfold mkNext advance at hstep
      cases hpb : s.pendingBranch with
      | none =>
        rw [hpb] at hstep
        have hapb : a.pb = none := by rw [← ha.pb, hpb]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hstep, hapb]; simp [writeReg_pc, ha.pc]
        · rw [hstep]; simp [writeReg_proj_pendingBranch, hpb]
        · intro j; rw [hstep]
          show readReg (writeReg s r v) j = _
          rw [readReg_writeReg_wr s r v hf.regFile j, hR]
        · exact frameW r v _ (by rw [hstep]; simp [writeReg_proj_mem])
            (by rw [hstep]; simp [writeReg_proj_cp0Status])
            (by rw [hstep]; simp [writeReg_proj_standby]) (by rw [hstep]; rfl)
        · exact noExc _ hstep (by simp [writeReg_proj_cp0Status])
      | some t =>
        rw [hpb] at hstep
        have hapb : a.pb = some t := by rw [← ha.pb, hpb]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hstep, hapb]; rfl
        · rw [hstep]; rfl
        · intro j; rw [hstep]
          show readReg (writeReg s r v) j = _
          rw [readReg_writeReg_wr s r v hf.regFile j, hR]
        · exact frameW r v _ (by rw [hstep]; simp [writeReg_proj_mem])
            (by rw [hstep]; simp [writeReg_proj_cp0Status])
            (by rw [hstep]; simp [writeReg_proj_standby]) (by rw [hstep]; rfl)
        · exact noExc _ hstep (by simp [writeReg_proj_cp0Status])
    · cases h
    · split at h
      · rename_i hpb
        have hpb' : s.pendingBranch = none := by rw [ha.pb, hpb]
        split at h
        · rename_i t hbr
          rw [hR, ← ha.pc] at hbr
          cases h
          rw [execInstr_branch s i t hpb' hbr] at hstep
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · rw [hstep]; simp [ha.pc]
          · rw [hstep]; rfl
          · intro j; rw [hstep]; exact ha.regs j
          · rw [hstep]; exact hf.of_eq rfl rfl rfl hf.regFile hf.zeroReg
          · exact noExc _ hstep rfl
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
      ∃ t e, Finishes c.exit s t ∧ P e ∧ ∀ outs, observe outs t = e.observe outs := by
  induction h with
  | @exit a hpc hP =>
    intro s hf ha
    refine ⟨s, .exit a, .exit (by rw [ha.pc, hpc]), hP, fun outs => ?_⟩
    simp only [observe, hf.exlClear, ↓reduceIte, AEnd.observe]
    congr 1
    exact List.map_congr_left (fun j _ => ha.regs j)
  | @next a b hne hs _ ih =>
    intro s hf ha
    obtain ⟨hb, hf', hnx⟩ := astep_next_sound hv hf ha hs
    obtain ⟨t, e, hfin, hP, hobs⟩ := ih hf' hb
    exact ⟨t, e, .next (by rw [ha.pc]; exact hne) hnx hfin, hP, hobs⟩
  | @trap a code hne hs hP =>
    intro s hf ha
    obtain ⟨hx, hcode⟩ := astep_trap_sound hv hf ha hs
    refine ⟨_root_.step s, .trap code, .exception (by rw [ha.pc]; exact hne) hx, hP, fun outs => ?_⟩
    unfold TakesException at hx
    simp only [observe, AEnd.observe, hx, ↓reduceIte, hcode]

/-- The abstraction of a loaded state: `$zero` reads 0 (`Frame.zeroReg`). -/
theorem Loaded.abs {c : Code} {s : State} (h : Loaded c s) :
    Abs ⟨c.base, none, fun j => if j = 0 then 0#32 else readReg s j⟩ s := by
  refine ⟨h.atEntry, h.noDelaySlot, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj; simp [h.frame.zeroReg]
  · simp [hj]

end Equiv
