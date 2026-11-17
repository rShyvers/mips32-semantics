import Semantics.Exec.Base

/-!
# Equiv.ArithNorm — the generic arithmetic phase of the tactics (`equiv_arith`)

What the symbolic runs leave are equations between bit-vector expressions in the inputs, under case
hypotheses on signed comparisons. These lemmas turn them into what `bv_omega` decides:

* signed comparisons (`asSigned`) as facts about `toNat` (`asSigned_nonneg_iff`, `asSigned_neg_iff`,
  `asSigned_lt_iff`, `asSigned_le_iff`);
* `x >>s 31` (the sign mask) as `if x is negative then all ones else 0` (`sshiftRight_31`), which the
  tactic then splits on;
* `and`/`or`/`xor` with 0 and all ones, `x ^ (x ^ y) = y`, and `~x` (which `bv_omega` reads through
  `toNat_not`).

All of them are proved through `toNat`/`toInt` and `omega`, without `bv_decide`.
-/

namespace Equiv.ArithNorm

theorem asSigned_nonneg_iff (x : BitVec 32) : 0 ≤ asSigned x ↔ x.toNat < 2147483648 := by
  unfold asSigned; rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem asSigned_neg_iff (x : BitVec 32) : asSigned x < 0 ↔ 2147483648 ≤ x.toNat := by
  have := asSigned_nonneg_iff x; omega

/-- A signed comparison is the unsigned comparison of the values with the sign bit flipped. -/
theorem asSigned_lt_iff (x y : BitVec 32) :
    asSigned x < asSigned y ↔ (x.toNat + 2147483648) % 4294967296 < (y.toNat + 2147483648) % 4294967296 := by
  unfold asSigned; rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have := x.isLt; have := y.isLt
  split <;> split <;> omega

theorem asSigned_le_iff (x y : BitVec 32) :
    asSigned x ≤ asSigned y ↔ (x.toNat + 2147483648) % 4294967296 ≤ (y.toNat + 2147483648) % 4294967296 := by
  have := asSigned_lt_iff y x; omega

theorem asSigned_zero : asSigned 0#32 = 0 := by decide

/-- The sign mask. -/
theorem sshiftRight_31 (x : BitVec 32) :
    x.sshiftRight 31 = if 2147483648 ≤ x.toNat then 4294967295#32 else 0#32 := by
  have h1 : (4294967295#32).toInt = -1 := by decide
  have h0 : (0#32).toInt = 0 := by decide
  have := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> simp only [h0, h1] <;> omega

theorem and_zero (x : BitVec 32) : x &&& 0#32 = 0#32 := BitVec.and_zero
theorem zero_and (x : BitVec 32) : 0#32 &&& x = 0#32 := BitVec.zero_and
theorem and_ones (x : BitVec 32) : x &&& 4294967295#32 = x := BitVec.and_allOnes
theorem ones_and (x : BitVec 32) : 4294967295#32 &&& x = x := BitVec.allOnes_and
theorem or_zero (x : BitVec 32) : x ||| 0#32 = x := BitVec.or_zero
theorem zero_or (x : BitVec 32) : 0#32 ||| x = x := BitVec.zero_or
theorem or_ones (x : BitVec 32) : x ||| 4294967295#32 = 4294967295#32 := BitVec.or_allOnes
theorem ones_or (x : BitVec 32) : 4294967295#32 ||| x = 4294967295#32 := BitVec.allOnes_or
theorem xor_zero (x : BitVec 32) : x ^^^ 0#32 = x := BitVec.xor_zero
theorem zero_xor (x : BitVec 32) : 0#32 ^^^ x = x := BitVec.zero_xor
theorem xor_ones (x : BitVec 32) : x ^^^ 4294967295#32 = ~~~x := BitVec.xor_allOnes
theorem ones_xor (x : BitVec 32) : 4294967295#32 ^^^ x = ~~~x := BitVec.allOnes_xor
theorem xor_xor_cancel (x y : BitVec 32) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
theorem xor_xor_cancel' (x y : BitVec 32) : x ^^^ (y ^^^ x) = y := by
  rw [BitVec.xor_comm y x, xor_xor_cancel]

end Equiv.ArithNorm
