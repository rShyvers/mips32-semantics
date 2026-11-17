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

/-- **What a user fills in**: two programs, the inputs (register and admissible values), the
outputs. `fuel` bounds the symbolic execution of the tactics (a number of instructions; it is not
part of `Holds`). -/
structure EquivSpec where
  progA : Source
  progB : Source
  inputs : List (Reg × InputType)
  outputs : List Reg
  fuel : Nat := 1000
  deriving Repr

namespace EquivSpec

/-- `x` assigns every input register an admissible value. -/
def Admissible (spec : EquivSpec) (x : Reg → W32) : Prop :=
  ∀ p ∈ spec.inputs, p.2.admits (x p.1) = true

instance (spec : EquivSpec) (x : Reg → W32) : Decidable (spec.Admissible x) :=
  inferInstanceAs (Decidable (∀ p ∈ spec.inputs, p.2.admits (x p.1) = true))

/-- `s` holds the input `x` in the input registers. -/
def HoldsInput (spec : EquivSpec) (x : Reg → W32) (s : State) : Prop :=
  ∀ p ∈ spec.inputs, readReg s p.1 = x p.1

/-- **The two programs are equivalent.** Unfolded:

for every input `x` (a value for each input register, admissible for its declared type),
for all states `sA`, `sB`
  such that program A is loaded in `sA` and program B in `sB` (`Loaded`: the words in memory,
  `pc` at the first word, not in a delay slot, `Status.EXL = 0`, no interrupt can be taken, not in
  standby),
  and both hold `x` in the input registers,
there are end states `tA`, `tB` (`Finishes`: running `step` arrives at the program's exit, or an
instruction before it takes an exception) such that
  the outcome of A in `tA` equals the outcome of B in `tB` (`observe`): both exit normally with
  equal values in every output register, or both take an exception with the same `ExcCode`.

Every other register, memory outside the programs, the timer, … is arbitrary and may differ between
`sA` and `sB`. -/
def Holds (spec : EquivSpec) : Prop :=
  ∀ x : Reg → W32, spec.Admissible x →
  ∀ sA sB : State, Loaded spec.progA.code sA → Loaded spec.progB.code sB →
    spec.HoldsInput x sA → spec.HoldsInput x sB →
    ∃ tA tB, Finishes spec.progA.code.exit sA tA ∧ Finishes spec.progB.code.exit sB tB ∧
      observe spec.outputs tA = observe spec.outputs tB

/-- **The two programs are not equivalent, with a counterexample.** Unfolded:

there is an input `x` (admissible), states `sA` with A loaded and `sB` with B loaded, both holding
`x`, and end states `tA`, `tB` of their runs, such that the outcomes differ (an output register
differs, or only one takes an exception, or the exception codes differ). -/
def Refuted (spec : EquivSpec) : Prop :=
  ∃ x : Reg → W32, spec.Admissible x ∧
  ∃ sA sB : State, Loaded spec.progA.code sA ∧ Loaded spec.progB.code sB ∧
    spec.HoldsInput x sA ∧ spec.HoldsInput x sB ∧
    ∃ tA tB, Finishes spec.progA.code.exit sA tA ∧ Finishes spec.progB.code.exit sB tB ∧
      observe spec.outputs tA ≠ observe spec.outputs tB

/-- A refutation really refutes: `Finishes` is deterministic, so the end states of the
counterexample are the only ones. -/
theorem Refuted.not_holds {spec : EquivSpec} (h : spec.Refuted) : ¬ spec.Holds := by
  intro hh
  obtain ⟨x, hx, sA, sB, hA, hB, hiA, hiB, tA, tB, hrA, hrB, hne⟩ := h
  obtain ⟨tA', tB', hrA', hrB', heq⟩ := hh x hx sA sB hA hB hiA hiB
  rw [hrA.det hrA', hrB.det hrB'] at hne
  exact hne heq

/-! ## Reduction to the abstract run -/

/-- **The abstract register file of a start state holding the input `x`**: `$zero` reads 0, an input
register reads its input value `x r`, every other register its (arbitrary) value `R j`. -/
def withInputs (ins : List (Reg × InputType)) (x R : Reg → W32) : Reg → W32 :=
  fun j => if j = 0 then 0#32 else if ins.any (fun p => p.1 == j) then x j else R j

/-- The abstract start state of program `c` holding input `x`. -/
def start (c : Code) (ins : List (Reg × InputType)) (x R : Reg → W32) : AState :=
  ⟨c.base, none, withInputs ins x R⟩

theorem abs_start {c : Code} {ins : List (Reg × InputType)} {x : Reg → W32} {s : State}
    (hl : Loaded c s) (hi : ∀ p ∈ ins, readReg s p.1 = x p.1) :
    Abs (start c ins x (readReg s)) s := by
  refine ⟨hl.atEntry, hl.noDelaySlot, fun j => ?_⟩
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

/-- The obligation of `holds_of_ends` for the input `x` and the other registers `RA`, `RB`: the
abstract run of A ends, then the abstract run of B ends, and their outcomes agree. -/
def AbsAgree (spec : EquivSpec) (x RA RB : Reg → W32) : Prop :=
  Ends spec.progA.code (fun eA => Ends spec.progB.code
      (fun eB => eA.observe spec.outputs = eB.observe spec.outputs)
      (start spec.progB.code spec.inputs x RB))
    (start spec.progA.code spec.inputs x RA)

/-- **`Holds` from the abstract runs**: if, for every admissible input `x` and all values `RA`, `RB`
of the other registers, the abstract runs agree (`AbsAgree`), the programs are equivalent. -/
theorem holds_of_ends (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true)
    (h : ∀ x : Reg → W32, spec.Admissible x → ∀ RA RB : Reg → W32, spec.AbsAgree x RA RB) :
    spec.Holds := by
  intro x hx sA sB hA hB hiA hiB
  have hag := h x hx (readReg sA) (readReg sB)
  obtain ⟨tA, eA, hfA, hPA, hobsA⟩ := Ends.sound hvA hag hA.frame (abs_start hA hiA)
  obtain ⟨tB, eB, hfB, hPB, hobsB⟩ := Ends.sound hvB hPA hB.frame (abs_start hB hiB)
  exact ⟨tA, tB, hfA, hfB, by rw [hobsA, hobsB]; exact hPB⟩

end EquivSpec
end Equiv
