import Semantics.Equiv.Spec

/-!
# Rewrite.Rule — local rewrite rules, proved once for all registers

A **rule** replaces a straight-line block of instructions `pat` by a block `rep` of the same length.
Its soundness (`Rule.Sound`) is a statement about the blocks alone, over the abstract register file
of the equivalence executor (`Equiv.simpleOp`, which `Equiv.Ends.sound` ties to `step`): for every
register file with `$zero = 0`, both blocks trap with the same `ExcCode`, or both complete and agree on
every register except the declared dead ones.

Where the rule is applied (`Rewrite/Compose.lean`) needs no proof about the rule: only a decidable
check of the surrounding program (no jump into the block's interior, the block is not a delay or
forbidden slot, the exit is not inside it, the dead registers are overwritten before they are read).
-/

namespace Rewrite
open Equiv

/-- The result of running a straight-line block on a register file. -/
inductive BRes where
  | ok (R : Reg → W32)
  | trap (code : W32)
  | unsupported

/-- **Running a straight-line block** with the executor's `simpleOp` (the same expression `astep`
uses): writes in order; the first trap ends the block; an instruction `simpleOp` does not know makes
the block `unsupported`. -/
def runBlock : List Instruction → (Reg → W32) → BRes
  | [], R => .ok R
  | i :: is, R =>
    match simpleOp R i with
    | some (.write r v) => runBlock is (wr R r v)
    | some (.trap code) => .trap code
    | none => .unsupported

/-- `R` and `R'` agree on every register outside `D`. -/
def AgreeOff (D : List Reg) (R R' : Reg → W32) : Prop := ∀ j, j ∉ D → R j = R' j

/-- Two block results are equivalent up to the dead registers `D`: both complete and agree outside
`D`, or both trap with the same code. -/
def BRes.Equiv (D : List Reg) : BRes → BRes → Prop
  | .ok R, .ok R' => AgreeOff D R R'
  | .trap c, .trap c' => c = c'
  | _, _ => False

/-- **A local rewrite rule**: parameters (register and immediate metavariables), a side condition on
them, the pattern and its replacement, and the registers that are dead afterwards (their final values
may differ). -/
structure Rule where
  Params : Type
  side : Params → Prop
  pat : Params → List Instruction
  rep : Params → List Instruction
  dead : Params → List Reg

/-- **A rule is sound**: for every parameter satisfying the side condition, the blocks have the same
nonzero length, and from every register file with `$zero = 0` they end equivalently up to the dead
registers. -/
def Rule.Sound (r : Rule) : Prop :=
  ∀ p, r.side p → 0 < (r.pat p).length ∧ (r.pat p).length = (r.rep p).length ∧
    ∀ R : Reg → W32, R 0 = 0#32 → (runBlock (r.pat p) R).Equiv (r.dead p) (runBlock (r.rep p) R)

/-! ## Facts about blocks -/

theorem wr_zero {R : Reg → W32} (h : R 0 = 0#32) (r : Reg) (v : W32) : wr R r v 0 = 0#32 := by
  unfold wr; split
  · rename_i h'; exact absurd h'.2.symm h'.1
  · exact h

theorem runBlock_append_ok {xs ys : List Instruction} {R R' : Reg → W32}
    (h : runBlock xs R = .ok R') : runBlock (xs ++ ys) R = runBlock ys R' := by
  induction xs generalizing R with
  | nil => cases h; rfl
  | cons i is ih =>
    simp only [runBlock, List.cons_append] at h ⊢
    split at h
    · exact ih h
    · cases h
    · cases h

theorem runBlock_ok_zero {xs : List Instruction} {R R' : Reg → W32} (h0 : R 0 = 0#32)
    (h : runBlock xs R = .ok R') : R' 0 = 0#32 := by
  induction xs generalizing R with
  | nil => cases h; exact h0
  | cons i is ih =>
    simp only [runBlock] at h
    split at h
    · exact ih (wr_zero h0 _ _) h
    · cases h
    · cases h

end Rewrite
