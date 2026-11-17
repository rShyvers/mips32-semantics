import Semantics.Exec.IntArith

/-!
# Equiv.Arith — bit-vector facts the demo pairs need

Signed division and remainder by 4 against arithmetic shifts, and the absence of overflow in the
`sub` of `mod_pow2_mask_correct.asm`. Proved through `toInt` and `omega` (no `bv_decide`).
These are the arithmetic goals `equiv_prove` leaves for the div/mod pairs.
-/

namespace Equiv.Arith

private theorem toInt4 : BitVec.toInt (4 : BitVec 32) = 4 := by decide
private theorem toInt3 : BitVec.toInt (3#32) = 3 := by decide

/-- `x / 4` (signed, toward zero) is `x >> 2` (arithmetic) for `x ≥ 0`. -/
theorem sdiv4_nonneg (x : BitVec 32) (h : 0 ≤ x.toInt) :
    divOr BitVec.sdiv id x 4 = x.sshiftRight 2 := by
  simp only [divOr, show (4 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sdiv, toInt4, Int.shiftRight_eq_div_pow]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  rw [Int.tdiv_eq_ediv_of_nonneg h]
  simp only [Int.bmod_def]
  omega

/-- `x / 4` (signed, toward zero) is `(x + 3) >> 2` (arithmetic) for `x < 0`. -/
theorem sdiv4_neg (x : BitVec 32) (h : x.toInt < 0) :
    divOr BitVec.sdiv id x 4 = (x + 3#32).sshiftRight 2 := by
  simp only [divOr, show (4 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sdiv, BitVec.toInt_add, toInt4, toInt3,
    Int.shiftRight_eq_div_pow]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  simp only [Int.bmod_def, Int.tdiv_eq_ediv, show Int.sign 4 = 1 from rfl]
  split <;> split <;> omega

/-- The `toInt` of `q <<< 2` when `q` is an arithmetic shift right by 2 (so no bit is lost). -/
private theorem toInt_shl2_of_sshiftRight (y : BitVec 32) :
    ((y.sshiftRight 2) <<< 2).toInt = y.toInt / 4 * 4 := by
  have hq : (y.sshiftRight 2).toInt = y.toInt / 4 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have := BitVec.toInt_lt (x := y); have := BitVec.le_toInt (x := y)
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul, hq]
  have h4 : (BitVec.twoPow 32 2).toInt = 4 := by decide
  rw [h4]
  simp only [Int.bmod_def]
  omega

theorem srem4_nonneg (x : BitVec 32) (h : 0 ≤ x.toInt) :
    divOr BitVec.srem (fun _ => 0#32) x 4 = x - (x.sshiftRight 2 <<< 2) := by
  simp only [divOr, show (4 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, BitVec.toInt_sub, toInt_shl2_of_sshiftRight, toInt4]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  rw [Int.tmod_eq_emod_of_nonneg h]
  simp only [Int.bmod_def]
  omega

theorem srem4_neg (x : BitVec 32) (h : x.toInt < 0) :
    divOr BitVec.srem (fun _ => 0#32) x 4 = x - ((x + 3#32).sshiftRight 2 <<< 2) := by
  simp only [divOr, show (4 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, BitVec.toInt_sub, toInt_shl2_of_sshiftRight, BitVec.toInt_add, toInt4,
    toInt3]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  simp only [Int.bmod_def, Int.tmod_eq_emod]
  split <;> split <;> omega

theorem sub_shl2_no_overflow_nonneg (x : BitVec 32) (h : 0 ≤ x.toInt) :
    subOverflows (asSigned x) (asSigned (x.sshiftRight 2 <<< 2))
      (asSigned (x - x.sshiftRight 2 <<< 2)) = false := by
  unfold subOverflows
  apply decide_eq_false
  simp only [asSigned, BitVec.toInt_sub, toInt_shl2_of_sshiftRight, Int.bmod_def]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  split <;> omega

theorem sub_shl2_no_overflow_neg (x : BitVec 32) (h : x.toInt < 0) :
    subOverflows (asSigned x) (asSigned ((x + 3#32).sshiftRight 2 <<< 2))
      (asSigned (x - (x + 3#32).sshiftRight 2 <<< 2)) = false := by
  unfold subOverflows
  apply decide_eq_false
  simp only [asSigned, BitVec.toInt_sub, toInt_shl2_of_sshiftRight, BitVec.toInt_add, toInt3,
    Int.bmod_def]
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  split <;> split <;> omega

/-! ## The multiplication loop -/

/-- One iteration of the loop keeps `t9 = a0 * (a1 - t0)`: `t9 + a0` against `t0 - 1` (written
`t0 + 0xFFFFFFFF` by the `addiu $t0, $t0, -1`). -/
theorem mul_sub_step (a b c : BitVec 32) : a * (b - c) + a = a * (b - (c + 4294967295#32)) := by
  have h : b - (c + 4294967295#32) = (b - c) + 1#32 := by bv_omega
  rw [h, BitVec.mul_add, BitVec.mul_one]

/-- The counter decreases while it is not zero. -/
theorem counter_dec (c : BitVec 32) (h : ¬ c = 0#32) : (c + 4294967295#32).toNat < c.toNat := by
  bv_omega

end Equiv.Arith
