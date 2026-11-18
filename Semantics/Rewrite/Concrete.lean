import Semantics.Rewrite.Rules
import Semantics.Specs.Arith

/-!
# Rewrite.Concrete — one rule at the level of `step`, on the whole state

The abstract rules (`Rule.Sound`) speak about the executor's register file. Here the rule
`addu rd, rs, $zero` ≡ `or rd, rs, $zero` is checked directly against `step` through the
`_spec_raw` theorems: from two states that differ only in memory (one holds the `addu` word, the
other the `or` word at `pc`), one `step` gives states that still differ only in memory — every other
field (registers, `pc`, CP0, the timer, the FPU, …) is equal.
-/

namespace Rewrite
open Equiv

theorem writeReg_physMem (s : State) (M : _) (r : Fin 32) (v : W32) :
    writeReg { s with physMem := M } r v = { writeReg s r v with physMem := M } := by
  unfold writeReg; split <;> rfl

theorem timerTick_physMem (s : State) (M : _) :
    timerTick { s with physMem := M } = { timerTick s with physMem := M } := rfl

/-- **`addu rd, rs, $zero` and `or rd, rs, $zero` take a state to the same state, except memory.** -/
theorem moveAdduOr_step (s : State) (M : _) (rd rs : Reg) (w₁ w₂ : W32)
    (h₁ : readMemWord s s.pc = some w₁) (hd₁ : decode w₁ = some (.addu (f rs) 0#32 (f rd)))
    (h₂ : readMemWord { s with physMem := M } s.pc = some w₂)
    (hd₂ : decode w₂ = some (.or (f rs) 0#32 (f rd)))
    (hpb : s.pendingBranch = none) (hex : executesInstr s = true) (h0 : readReg s 0 = 0#32) :
    step { s with physMem := M } = { step s with physMem := M } := by
  have hex₂ : executesInstr { s with physMem := M } = true := hex
  rw [addu_spec_raw s w₁ _ _ _ h₁ hd₁ hpb hex, or_spec_raw _ w₂ _ _ _ h₂ hd₂ hpb hex₂]
  simp only [regIdxSpec, regIdx_f, regIdx_zero]
  have hr : readReg { s with physMem := M } = readReg s := rfl
  rw [hr, h0, BitVec.add_zero, BitVec.or_zero, writeReg_physMem]
  rfl

end Rewrite
