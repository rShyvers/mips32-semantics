import Semantics.Equiv.Basic

/-!
# Equiv.Spec — "plug in program A and program B, declare the inputs, validate"

An `EquivSpec` names two programs (assembly text plus the words the project assembler produced
for it, `Source`), the input registers with their admissible values (`InputType`), and the output
registers. Two propositions about it:

* `EquivSpec.Holds`: **for every admissible input, from any start states loaded with A and with B
  that hold that input, both programs reach their exit and every output register is equal.**
* `EquivSpec.Refuted`: **some admissible input makes both programs reach their exit with some output
  register different** (a concrete counterexample; `Refuted.not_holds`).

Proof tools: `holds_of_ends` (here) and `refuted_of_ends` (`Loader.lean`) reduce both to the abstract
runs (`Ends`, proved sound once in `Basic.lean`); the tactics are in `Tactic.lean`.
-/

namespace Equiv

/-! ## Register names (the O32 names the assembler accepts) -/

namespace Reg
@[simp] def zero : Reg := 0
@[simp] def «at» : Reg := 1
@[simp] def v0 : Reg := 2
@[simp] def v1 : Reg := 3
@[simp] def a0 : Reg := 4
@[simp] def a1 : Reg := 5
@[simp] def a2 : Reg := 6
@[simp] def a3 : Reg := 7
@[simp] def t0 : Reg := 8
@[simp] def t1 : Reg := 9
@[simp] def t2 : Reg := 10
@[simp] def t3 : Reg := 11
@[simp] def t4 : Reg := 12
@[simp] def t5 : Reg := 13
@[simp] def t6 : Reg := 14
@[simp] def t7 : Reg := 15
@[simp] def s0 : Reg := 16
@[simp] def s1 : Reg := 17
@[simp] def s2 : Reg := 18
@[simp] def s3 : Reg := 19
@[simp] def s4 : Reg := 20
@[simp] def s5 : Reg := 21
@[simp] def s6 : Reg := 22
@[simp] def s7 : Reg := 23
@[simp] def t8 : Reg := 24
@[simp] def t9 : Reg := 25
@[simp] def k0 : Reg := 26
@[simp] def k1 : Reg := 27
@[simp] def gp : Reg := 28
@[simp] def sp : Reg := 29
@[simp] def fp : Reg := 30
@[simp] def ra : Reg := 31
end Reg

/-- The input assignment given by a list of (register, value) pairs; 0 elsewhere. -/
def inputOf (l : List (Reg × W32)) (j : Reg) : W32 := (l.lookup j).getD 0#32

/-- Memory contents given by a list of (word address, value) pairs; 0 elsewhere. -/
def memOf (l : List (W32 × W32)) (va : W32) : W32 := (l.lookup va).getD 0#32

/-- The admissible values of one input register. -/
inductive InputType where
  /-- any 32-bit word -/
  | any
  /-- a word whose signed (two's-complement) value is in `[lo, hi]` -/
  | signed (lo hi : Int)
  /-- a word whose unsigned value is in `[lo, hi]` -/
  | unsigned (lo hi : Nat)
  /-- any word but 0 -/
  | nonzero
  deriving Repr, DecidableEq

/-- `w` is an admissible value of type `ty`. -/
def InputType.admits : InputType → W32 → Bool
  | .any, _ => true
  | .signed lo hi, w => decide (lo ≤ w.toInt ∧ w.toInt ≤ hi)
  | .unsigned lo hi, w => decide (lo ≤ w.toNat ∧ w.toNat ≤ hi)
  | .nonzero, w => w != 0#32

/-- A program: its assembly text and the image the project assembler (`assemble`) produced for it
(`asm!` fills both from the text at elaboration time, `Source.lean`). -/
structure Source where
  text : String
  code : Code
  deriving Repr

/-- An input memory region: `words` words from the virtual address `base`, each admissible for `ty`. -/
structure MemRegion where
  base : W32
  words : Nat
  ty : InputType := .any
  deriving Repr

/-- **What a user fills in**: two programs, the inputs (register and admissible values), the
outputs. `fuel` bounds the symbolic execution of the tactics (a number of instructions; it is not
part of `Holds`). -/
structure EquivSpec where
  progA : Source
  progB : Source
  inputs : List (Reg × InputType)
  outputs : List Reg
  /-- input memory regions (their contents are inputs) -/
  memIn : List MemRegion := []
  /-- output memory regions, (base, length in bytes), compared at the exit -/
  memOut : List (W32 × Nat) := []
  fuel : Nat := 1000
  deriving Repr

namespace EquivSpec

/-- The program uses declared memory (input or output regions); its runs are then compared in the
hosted mode, Kernel Mode with `Status.ERL = 0`. -/
def usesMemory (spec : EquivSpec) : Bool := !spec.memIn.isEmpty || !spec.memOut.isEmpty

/-- The words of the input memory regions: (virtual address, type). -/
def memWords (spec : EquivSpec) : List (W32 × InputType) :=
  spec.memIn.flatMap fun r => (List.range r.words).map fun i => (r.base + BitVec.ofNat 32 (4 * i), r.ty)

/-- `x` assigns every input register, and `xm` every word of the input memory regions, an
admissible value. -/
def Admissible (spec : EquivSpec) (x : Reg → W32) (xm : W32 → W32) : Prop :=
  (∀ p ∈ spec.inputs, p.2.admits (x p.1) = true) ∧ ∀ p ∈ spec.memWords, p.2.admits (xm p.1) = true

instance (spec : EquivSpec) (x : Reg → W32) (xm : W32 → W32) : Decidable (spec.Admissible x xm) :=
  inferInstanceAs (Decidable ((∀ p ∈ spec.inputs, p.2.admits (x p.1) = true) ∧
    ∀ p ∈ spec.memWords, p.2.admits (xm p.1) = true))

/-- `s` holds the input: `x` in the input registers; when memory is declared, `s` is in Kernel Mode
with `Status.ERL = 0` and every word `va` of an input region holds `xm va` (its four bytes, in the
profile's byte order, at `va`, …, `va + 3`). -/
def HoldsInput (spec : EquivSpec) (x : Reg → W32) (xm : W32 → W32) (s : State) : Prop :=
  (∀ p ∈ spec.inputs, readReg s p.1 = x p.1) ∧
  (spec.usesMemory = true → kernelMode s = true ∧ erlSet s = false) ∧
  ∀ p ∈ spec.memWords, ∀ k ∈ [0, 1, 2, 3],
    readMemByte s (p.1 + BitVec.ofNat 32 k) = some (byteOfValue profile.bigEndianMem 4 (xm p.1) k)

/-- **The two programs are equivalent.** Unfolded:

for every input `x`, `xm` (a value for each input register and each word of the input memory
regions, admissible for its declared type),
for all states `sA`, `sB`
  such that program A is loaded in `sA` and program B in `sB` (`Loaded`: the words in memory,
  `pc` at the first word, not in a delay slot, `Status.EXL = 0`, no interrupt can be taken, not in
  standby),
  and both hold the input (`HoldsInput`: the input registers, and the input memory regions in
  Kernel Mode with `ERL = 0` when memory is declared),
there are end states `tA`, `tB` (`Finishes`: running `step` arrives at the program's exit, or an
instruction before it takes an exception) such that
  the outcome of A in `tA` equals the outcome of B in `tB` (`observe`): both exit normally with
  equal values in every output register and equal bytes in every output memory region, or both
  take an exception with the same `ExcCode` (e.g. Address Error from a misaligned access).

Every other register, memory outside the programs, the timer, … is arbitrary and may differ between
`sA` and `sB`. -/
def Holds (spec : EquivSpec) : Prop :=
  ∀ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm →
  ∀ sA sB : State, Loaded spec.progA.code sA → Loaded spec.progB.code sB →
    spec.HoldsInput x xm sA → spec.HoldsInput x xm sB →
    ∃ tA tB, Finishes spec.progA.code.exit sA tA ∧ Finishes spec.progB.code.exit sB tB ∧
      observe spec.outputs spec.memOut tA = observe spec.outputs spec.memOut tB

/-- **The two programs are not equivalent, with a counterexample.** Unfolded:

there is an input `x` (admissible), states `sA` with A loaded and `sB` with B loaded, both holding
`x`, and end states `tA`, `tB` of their runs, such that the outcomes differ (an output register
differs, or only one takes an exception, or the exception codes differ). -/
def Refuted (spec : EquivSpec) : Prop :=
  ∃ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm ∧
  ∃ sA sB : State, Loaded spec.progA.code sA ∧ Loaded spec.progB.code sB ∧
    spec.HoldsInput x xm sA ∧ spec.HoldsInput x xm sB ∧
    ∃ tA tB, Finishes spec.progA.code.exit sA tA ∧ Finishes spec.progB.code.exit sB tB ∧
      observe spec.outputs spec.memOut tA ≠ observe spec.outputs spec.memOut tB

/-- A refutation really refutes: `Finishes` is deterministic, so the end states of the
counterexample are the only ones. -/
theorem Refuted.not_holds {spec : EquivSpec} (h : spec.Refuted) : ¬ spec.Holds := by
  intro hh
  obtain ⟨x, xm, hx, sA, sB, hA, hB, hiA, hiB, tA, tB, hrA, hrB, hne⟩ := h
  obtain ⟨tA', tB', hrA', hrB', heq⟩ := hh x xm hx sA sB hA hB hiA hiB
  rw [hrA.det hrA', hrB.det hrB'] at hne
  exact hne heq

/-! ## Reduction to the abstract run -/

/-- **The abstract register file of a start state holding the input `x`**: `$zero` reads 0, an input
register reads its input value `x r`, every other register its (arbitrary) value `R j`. -/
def withInputs (ins : List (Reg × InputType)) (x R : Reg → W32) : Reg → W32 :=
  fun j => if j = 0 then 0#32 else if ins.any (fun p => p.1 == j) then x j else R j

/-- The abstract start state of program `c` holding input `x`, with memory `M`, Kernel Mode `km` and
`ERL` `erl`. -/
def start (c : Code) (ins : List (Reg × InputType)) (x R : Reg → W32) (M : W32 → UInt8)
    (km erl : Bool) : AState :=
  ⟨c.base, none, withInputs ins x R, M, km, erl⟩

theorem abs_start {c : Code} {ins : List (Reg × InputType)} {x : Reg → W32} {s : State}
    (hl : Loaded c s) (hi : ∀ p ∈ ins, readReg s p.1 = x p.1) :
    Abs (start c ins x (readReg s) (fun pa => (s.physMem.get? pa).getD 0) (kernelMode s) (erlSet s))
      s := by
  refine ⟨hl.atEntry, hl.noDelaySlot, fun j => ?_, MemRel.self s⟩
  simp only [start, withInputs]
  by_cases hj : j = 0
  · subst hj; simp [hl.frame.zeroReg]
  · simp only [hj, ↓reduceIte]
    split
    · rename_i hany
      obtain ⟨p, hp, hpj⟩ := List.any_eq_true.1 hany
      have := hi p hp
      rw [beq_iff_eq] at hpj
      rw [← hpj]; exact this
    · rfl

/-- What the abstract memory knows at the start: the mode when memory is declared, and the bytes of
the input regions. -/
def MemOK (spec : EquivSpec) (xm : W32 → W32) (M : W32 → UInt8) (km erl : Bool) : Prop :=
  (spec.usesMemory = true → km = true ∧ erl = false) ∧
  ∀ p ∈ spec.memWords, ∀ k ∈ [0, 1, 2, 3],
    aReadByte M km erl (p.1 + BitVec.ofNat 32 k) = some (byteOfValue profile.bigEndianMem 4 (xm p.1) k)

theorem memOK_of_holdsInput {spec : EquivSpec} {x : Reg → W32} {xm : W32 → W32} {s : State}
    (h : spec.HoldsInput x xm s) :
    spec.MemOK xm (fun pa => (s.physMem.get? pa).getD 0) (kernelMode s) (erlSet s) := by
  refine ⟨h.2.1, fun p hp k hk => ?_⟩
  rw [← (MemRel.self s).readByte]; exact h.2.2 p hp k hk

/-- The obligation of `holds_of_ends`: the abstract run of A ends, then the abstract run of B ends,
and their outcomes agree. -/
def AbsAgree (spec : EquivSpec) (x RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool) :
    Prop :=
  Ends spec.progA.code (fun eA' => Ends spec.progB.code
      (fun eB' => eA'.observe spec.outputs spec.memOut = eB'.observe spec.outputs spec.memOut)
      (start spec.progB.code spec.inputs x RB MB kB eB))
    (start spec.progA.code spec.inputs x RA MA kA eA)

/-- **`Holds` from the abstract runs**: if, for every admissible input `x`, `xm`, all values `RA`,
`RB` of the other registers and all memories, modes and `ERL` bits consistent with the input
(`MemOK`), the abstract runs agree (`AbsAgree`), the programs are equivalent. -/
theorem holds_of_ends (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true)
    (h : ∀ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm →
      ∀ (RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool),
      spec.MemOK xm MA kA eA → spec.MemOK xm MB kB eB → spec.AbsAgree x RA RB MA MB kA eA kB eB) :
    spec.Holds := by
  intro x xm hx sA sB hA hB hiA hiB
  have hag := h x xm hx (readReg sA) (readReg sB) _ _ _ _ _ _ (memOK_of_holdsInput hiA)
    (memOK_of_holdsInput hiB)
  obtain ⟨tA, eA, hfA, hPA, hobsA⟩ := Ends.sound hvA hag hA.frame (abs_start hA hiA.1)
  obtain ⟨tB, eB, hfB, hPB, hobsB⟩ := Ends.sound hvB hPA hB.frame (abs_start hB hiB.1)
  exact ⟨tA, tB, hfA, hfB, by rw [hobsA, hobsB]; exact hPB⟩


/-! ## Strict observation: the whole register file except declared scratch -/

/-- The registers a strict check adds: every register but `$zero` and the declared `scratch`. -/
def strictRegs (scratch : List Reg) : List Reg :=
  (List.finRange 32).filter fun j => j != 0 && !scratch.contains j

/-- **The strict version of a check**: every register but `$zero` and `scratch` is also an input
(any word, the same value in both runs) and an output. `EquivCheck` gets it from the flags
`--in r:i32 --out r` for each such register. -/
def strict (spec : EquivSpec) (scratch : List Reg) : EquivSpec :=
  { spec with
    inputs := spec.inputs ++ (strictRegs scratch).map fun j => (j, InputType.any)
    outputs := spec.outputs ++ strictRegs scratch }

/-- **What a strict check proves.** For every admissible input and all start states with A and B
loaded, holding the input, and agreeing on every register that is not scratch: both runs finish,
their outcomes agree as in `Holds`, and every register that is neither `$zero` nor scratch is
observed equal (`observe [j] []`: equal values at a normal exit; at an exception only the `ExcCode`
is compared, so a register that differs at the exception is NOT excluded). -/
def StrictHolds (spec : EquivSpec) (scratch : List Reg) : Prop :=
  ∀ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm →
  ∀ sA sB : State, Loaded spec.progA.code sA → Loaded spec.progB.code sB →
    spec.HoldsInput x xm sA → spec.HoldsInput x xm sB →
    (∀ j : Reg, j ∉ scratch → readReg sA j = readReg sB j) →
    ∃ tA tB, Finishes spec.progA.code.exit sA tA ∧ Finishes spec.progB.code.exit sB tB ∧
      observe spec.outputs spec.memOut tA = observe spec.outputs spec.memOut tB ∧
      ∀ j : Reg, j ≠ 0 → j ∉ scratch → observe [j] [] tA = observe [j] [] tB

/-- Equal observations on more outputs give equal observations on fewer, with the same memory
regions or none. -/
theorem observe_mono {o1 o2 : List Reg} {m1 m2 : List (W32 × Nat)} {tA tB : State}
    (ho : ∀ j ∈ o1, j ∈ o2) (hm : m1 = m2 ∨ m1 = [])
    (h : observe o2 m2 tA = observe o2 m2 tB) : observe o1 m1 tA = observe o1 m1 tB := by
  unfold observe at h ⊢
  split <;> split <;> rename_i hA hB
  · simp only [hA, hB, ↓reduceIte, Outcome.exit.injEq] at h
    obtain ⟨hr, hmem⟩ := h
    rw [List.map_inj_left] at hr
    have e1 : List.map (readReg tA) o1 = List.map (readReg tB) o1 :=
      List.map_inj_left.2 fun j hj => hr j (ho j hj)
    rw [e1]
    rcases hm with rfl | rfl
    · rw [hmem]
    · rfl
  · simp only [hA, hB, ↓reduceIte, reduceCtorEq] at h
  · simp only [hA, hB, ↓reduceIte, reduceCtorEq] at h
  · simp only [hA, hB, ↓reduceIte] at h
    exact h

theorem mem_strictRegs {scratch : List Reg} {j : Reg} (h0 : j ≠ 0) (hs : j ∉ scratch) :
    j ∈ strictRegs scratch := by
  unfold strictRegs
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact ⟨h0, hs⟩

/-- **The strict check is sound**: proving `Holds` of the strict spec (what `EquivCheck` proves when
given the strict flags) gives `StrictHolds`. -/
theorem strictHolds_of_holds {spec : EquivSpec} {scratch : List Reg}
    (h : (spec.strict scratch).Holds) : spec.StrictHolds scratch := by
  intro x xm hx sA sB hA hB hiA hiB hsame
  -- the strict input: every register as it is in `sA`
  let x' : Reg → W32 := readReg sA
  have hx' : (spec.strict scratch).Admissible x' xm := by
    refine ⟨fun p hp => ?_, hx.2⟩
    simp only [strict, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨j, _, rfl⟩
    · show p.2.admits (readReg sA p.1) = true
      rw [hiA.1 p hp]; exact hx.1 p hp
    · rfl
  have hin : ∀ s : State, spec.HoldsInput x xm s → (∀ j : Reg, j ∉ scratch → readReg s j = x' j) →
      (spec.strict scratch).HoldsInput x' xm s := by
    intro s hs hsj
    refine ⟨fun p hp => ?_, hs.2.1, hs.2.2⟩
    simp only [strict, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨j, hj, rfl⟩
    · show readReg s p.1 = readReg sA p.1
      rw [hs.1 p hp, hiA.1 p hp]
    · apply hsj
      unfold strictRegs at hj
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hj
      exact hj.2.2
  obtain ⟨tA, tB, hfA, hfB, hobs⟩ := h x' xm hx' sA sB hA hB (hin sA hiA fun _ _ => rfl)
    (hin sB hiB fun j hj => (hsame j hj).symm)
  refine ⟨tA, tB, hfA, hfB, observe_mono (fun j hj => List.mem_append_left _ hj) (Or.inl rfl) hobs,
    fun j h0 hs => observe_mono (fun k hk => ?_) (Or.inr rfl) hobs⟩
  simp only [List.mem_singleton] at hk
  subst hk
  exact List.mem_append_right _ (mem_strictRegs h0 hs)

end EquivSpec
end Equiv
