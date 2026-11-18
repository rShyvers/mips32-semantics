import Semantics.Rewrite.Rule

/-!
# Rewrite.Rules — a library of rules, each proved for all registers

Every rule here is proved once (`Rule.Sound`), for every choice of registers and immediates allowed
by its side condition. Using a rule in a program needs no further proof about it
(`Rewrite.Compose`).
-/

namespace Rewrite
open Equiv

/-- A register as an instruction field. -/
def f (r : Reg) : W32 := BitVec.ofNat 32 r.val

@[simp] theorem regIdx_f (r : Reg) : regIdx (f r) = r := by
  unfold regIdx f; apply Fin.ext; simp

@[simp] theorem regIdx_zero : regIdx 0#32 = 0 := rfl

@[simp] theorem wr_at_zero (R : Reg → W32) (r : Reg) (v : W32) : wr R r v 0 = R 0 := by
  unfold wr; split
  · rename_i h; exact absurd h.2.symm h.1
  · rfl

/-- `sll $zero, $zero, 0`. -/
def nop : Instruction := .sll 0#32 0#32 0#32

/-! ## `addu rd, rs, $zero` ≡ `or rd, rs, $zero` (both are `move`) -/

def moveAdduOr : Rule where
  Params := Reg × Reg
  side _ := True
  pat p := [.addu (f p.2) 0#32 (f p.1)]
  rep p := [.or (f p.2) 0#32 (f p.1)]
  dead _ := []

theorem moveAdduOr_sound : moveAdduOr.Sound := by
  rintro ⟨rd, rs⟩ -
  refine ⟨by simp [moveAdduOr], by simp [moveAdduOr], fun R h0 => ?_⟩
  simp [moveAdduOr, runBlock, simpleOp, BRes.Equiv, AgreeOff, h0]

/-! ## `addiu rd, rs, 0` ≡ `addu rd, rs, $zero` -/

def moveAddiuAddu : Rule where
  Params := Reg × Reg
  side _ := True
  pat p := [.addiu (f p.2) (f p.1) 0#32]
  rep p := [.addu (f p.2) 0#32 (f p.1)]
  dead _ := []

theorem moveAddiuAddu_sound : moveAddiuAddu.Sound := by
  rintro ⟨rd, rs⟩ -
  refine ⟨by simp [moveAddiuAddu], by simp [moveAddiuAddu], fun R h0 => ?_⟩
  simp [moveAddiuAddu, runBlock, simpleOp, BRes.Equiv, AgreeOff, h0, signExt16]

/-! ## `sll rd, rs, 1` ≡ `addu rd, rs, rs` -/

def sll1Addu : Rule where
  Params := Reg × Reg
  side _ := True
  pat p := [.sll (f p.1) (f p.2) 1#32]
  rep p := [.addu (f p.2) (f p.2) (f p.1)]
  dead _ := []

theorem sll1Addu_sound : sll1Addu.Sound := by
  rintro ⟨rd, rs⟩ -
  refine ⟨by simp [sll1Addu], by simp [sll1Addu], fun R _ => ?_⟩
  simp only [sll1Addu, runBlock, simpleOp, regIdx_f, BRes.Equiv, AgreeOff]
  intro j _
  unfold wr; split
  · show R rs <<< 1 = R rs + R rs
    bv_omega
  · rfl

/-! ## `negu`: `subu rd, $zero, rs; nop` ≡ `nor rd, rs, $zero; addiu rd, rd, 1` -/

def neguNor : Rule where
  Params := Reg × Reg
  side _ := True
  pat p := [.subu 0#32 (f p.2) (f p.1), nop]
  rep p := [.nor (f p.2) 0#32 (f p.1), .addiu (f p.1) (f p.1) 1#32]
  dead _ := []

theorem neguNor_sound : neguNor.Sound := by
  rintro ⟨rd, rs⟩ -
  refine ⟨by simp [neguNor], by simp [neguNor], fun R h0 => ?_⟩
  simp only [neguNor, nop, runBlock, simpleOp, regIdx_f, regIdx_zero, BRes.Equiv, AgreeOff]
  intro j _
  simp only [wr, h0]
  by_cases hd : rd = 0
  · subst hd; simp
  · by_cases hj : j = rd
    · subst hj
      simp [hd, signExt16, BitVec.neg_eq_not_add]
    · simp [hj]

/-! ## Multiplication by `2^k` through a constant register, R6 `mul` → `sll`

`addiu t, $zero, 2^k; mul rd, rs, t` ≡ `sll rd, rs, k; addiu t, $zero, 2^k` (`t` keeps its value),
and, with `t` dead afterwards, ≡ `sll rd, rs, k; nop`. -/

theorem signExt16_pow2 (kk : Fin 15) :
    signExt16 (BitVec.ofNat 32 (2 ^ kk.val)) = BitVec.ofNat 32 (2 ^ kk.val) := by
  revert kk; decide

theorem mul_pow2 (x : W32) (kk : Fin 15) :
    x * BitVec.ofNat 32 (2 ^ kk.val) = x <<< (kk.val % 32) := by
  have hk : kk.val % 32 = kk.val := by have := kk.isLt; omega
  have h2 : BitVec.ofNat 32 (2 ^ kk.val) = BitVec.twoPow 32 kk.val := by revert kk; decide
  rw [hk, BitVec.shiftLeft_eq_mul_twoPow, h2]

def mulPow2Keep : Rule where
  Params := Reg × Reg × Reg × Fin 15
  side p := p.2.2.1 ≠ 0 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.1
  pat p := [.addiu 0#32 (f p.2.2.1) (BitVec.ofNat 32 (2 ^ p.2.2.2.val)),
            .mul (f p.2.1) (f p.2.2.1) (f p.1)]
  rep p := [.sll (f p.1) (f p.2.1) (BitVec.ofNat 32 p.2.2.2.val),
            .addiu 0#32 (f p.2.2.1) (BitVec.ofNat 32 (2 ^ p.2.2.2.val))]
  dead _ := []

theorem mulPow2Keep_sound : mulPow2Keep.Sound := by
  rintro ⟨rd, rs, t, kk⟩ hs
  simp only [mulPow2Keep] at hs
  obtain ⟨ht0, hdt, hst⟩ := hs
  refine ⟨by simp [mulPow2Keep], by simp [mulPow2Keep], fun R h0 => ?_⟩
  simp only [mulPow2Keep, runBlock, simpleOp, regIdx_f, regIdx_zero, BRes.Equiv, AgreeOff,
    signExt16_pow2, h0, BitVec.zero_add, wr_at_zero]
  intro j _
  simp only [wr]
  by_cases hj : j = t
  · simp [hj, ht0, Ne.symm hdt]
  · by_cases hjd : j = rd
    · by_cases hd0 : rd = 0
      · simp [hjd, hd0, Ne.symm ht0]
      · simp [hjd, hd0, hst, ht0, hdt, mul_pow2]
    · simp [hj, hjd]

def mulPow2Dead : Rule where
  Params := Reg × Reg × Reg × Fin 15
  side p := p.2.2.1 ≠ 0 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.1
  pat p := [.addiu 0#32 (f p.2.2.1) (BitVec.ofNat 32 (2 ^ p.2.2.2.val)),
            .mul (f p.2.1) (f p.2.2.1) (f p.1)]
  rep p := [.sll (f p.1) (f p.2.1) (BitVec.ofNat 32 p.2.2.2.val), nop]
  dead p := [p.2.2.1]

theorem mulPow2Dead_sound : mulPow2Dead.Sound := by
  rintro ⟨rd, rs, t, kk⟩ hs
  simp only [mulPow2Dead] at hs
  obtain ⟨ht0, hdt, hst⟩ := hs
  refine ⟨by simp [mulPow2Dead], by simp [mulPow2Dead], fun R h0 => ?_⟩
  simp only [mulPow2Dead, nop, runBlock, simpleOp, regIdx_f, regIdx_zero, BRes.Equiv, AgreeOff,
    signExt16_pow2, h0, BitVec.zero_add, wr_at_zero]
  intro j hj
  simp only [List.mem_singleton] at hj
  simp only [wr]
  by_cases hjd : j = rd
  · by_cases hd0 : rd = 0
    · simp [hjd, hd0, Ne.symm ht0]
    · simp [hjd, hd0, hst, ht0, mul_pow2]
  · simp [hj, hjd]

/-! ## A Release 2 branch-free select → the Release 6 `seleqz`/`selnez` idiom (scratch `t` dead)

`d = (c ≠ 0) ? a : b`, from the mask idiom
`sltu t, $zero, c; subu t, $zero, t; xor d, a, b; and d, d, t; xor d, d, b` to
`seleqz t, b, c; selnez d, a, c; or d, d, t; nop; nop`. -/

theorem sel_mask (x y : W32) : ((x ^^^ y) &&& 4294967295#32) ^^^ y = x := by
  rw [show (4294967295#32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero]

def selectR6 : Rule where
  -- parameters (d, a, b, c, t)
  Params := Reg × Reg × Reg × Reg × Reg
  side p := let (d, a, b, c, t) := p
    t ≠ 0 ∧ d ≠ 0 ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ d ≠ t ∧ d ≠ b
  pat p := let (d, a, b, c, t) := p
    [.sltu 0#32 (f c) (f t), .subu 0#32 (f t) (f t), .xor (f a) (f b) (f d),
     .and (f d) (f t) (f d), .xor (f d) (f b) (f d)]
  rep p := let (d, a, b, c, t) := p
    [.seleqz (f b) (f c) (f t), .selnez (f a) (f c) (f d), .or (f d) (f t) (f d), nop, nop]
  dead p := [p.2.2.2.2]

theorem selectR6_sound : selectR6.Sound := by
  rintro ⟨d, a, b, c, t⟩ hs
  simp only [selectR6] at hs
  obtain ⟨ht0, hd0, hta, htb, htc, hdt, hdb⟩ := hs
  refine ⟨by simp [selectR6], by simp [selectR6], fun R h0 => ?_⟩
  simp only [selectR6, nop, runBlock, simpleOp, regIdx_f, regIdx_zero, BRes.Equiv, AgreeOff, h0,
    wr_at_zero]
  intro j hj
  simp only [List.mem_singleton] at hj
  simp only [wr]
  by_cases hjd : j = d
  · subst hjd
    by_cases hc : R c = 0#32
    · simp [hd0, ht0, Ne.symm hdt, Ne.symm htb, Ne.symm htc, Ne.symm hdb, hc]
    · have hlt : 0 < (R c).toNat := by
        have : (R c).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      simp [hd0, ht0, Ne.symm hdt, Ne.symm hta, Ne.symm htb, Ne.symm htc, Ne.symm hdb, hc, hlt,
        sel_mask]
  · simp [hj, hjd]

end Rewrite
