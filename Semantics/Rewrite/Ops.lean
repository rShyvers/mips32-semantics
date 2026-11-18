import Semantics.Rewrite.Rule

/-!
# Rewrite.Ops — what the static checks know about one instruction, proved against the executor

* `ctlTargets pc i`: the addresses where a control transfer at `pc` can send execution (taken target,
  fall-through after the delay or forbidden slot); `none` for a register jump (target unknown).
  `ctlOp_targets` proves it covers `ctlOp`.
* `regInfo i`: for an ALU instruction, the registers it reads and the one it writes;
  `regInfo_spec` proves it against `simpleOp`.
-/

namespace Rewrite
open Equiv

theorem memOp_none_of_simpleOp {c : Code} {a : AState} {R : Reg → W32} {i : Instruction}
    {e : Effect} (h : simpleOp R i = some e) : memOp c a i = none := by
  cases i <;> first | rfl | simp [simpleOp] at h

/-- `memOp` sees the program only through its base and length (`storeSafe`). -/
theorem memOp_congr {c c' : Code} (hb : c'.base = c.base) (hl : c'.words.length = c.words.length) :
    memOp c' = memOp c := by
  have : storeSafe c' = storeSafe c := by
    funext km erl pa n
    simp only [storeSafe, Code.addr, hb, hl]
  funext a i
  unfold memOp
  rw [this]

/-- **Static control targets.** `some T`: a control transfer at `pc` lands either at an address of
`T` outside any slot, or at `pc + 4` (its delay or forbidden slot) with a pending target in `T`.
`some []` for an instruction that is not a control transfer; `none` for a register jump. -/
def ctlTargets (pc : W32) : Instruction → Option (List W32)
  | .jal target => some [((pc + 4#32) &&& 0xf0000000#32) ||| ((target &&& 0x3FFFFFF#32) <<< 2)]
  | .j target => some [((pc + 4#32) &&& 0xf0000000#32) ||| ((target &&& 0x3FFFFFF#32) <<< 2)]
  | .jalr _ _ | .jalrHb _ _ | .jic _ _ | .jialc _ _ => none
  | .nal _ => some [pc + 8#32]
  | .bal imm => some [pc + 4#32 + (signExt16 imm <<< 2)]
  | .bc off => some [pc + 4#32 + (signExt26 off <<< 2)]
  | .balc off => some [pc + 4#32 + (signExt26 off <<< 2)]
  | .beq _ _ imm | .bne _ _ imm | .blez _ imm | .bgtz _ imm | .bltz _ imm | .bgez _ imm =>
    some [pc + 4#32 + (signExt16 imm <<< 2), pc + 8#32]
  | .beqc _ _ off | .bnec _ _ off | .bltc _ _ off | .bgec _ _ off | .bltuc _ _ off
  | .bgeuc _ _ off | .blezc _ off | .bgezc _ off | .bgtzc _ off | .bltzc _ off
  | .bovc _ _ off | .bnvc _ _ off => some [pc + 4#32 + (signExt16 off <<< 2), pc + 8#32]
  | .beqzc _ off | .bnezc _ off => some [pc + 4#32 + (signExt21 off <<< 2), pc + 8#32]
  | _ => some []

/-- Where a control transfer lands, relative to `T`. -/
def Lands (pc : W32) (T : List W32) (ctl : Ctl) : Prop :=
  (ctl.pb = none ∧ ctl.pc ∈ T) ∨ (ctl.pc = pc + 4#32 ∧ ∃ t, ctl.pb = some t ∧ t ∈ T)

theorem compact_lands {pc o : W32} {b : Bool} {ctl : Ctl}
    (h : ctlOp.compact pc b o = some ctl) : Lands pc [pc + 4#32 + o, pc + 8#32] ctl := by
  unfold ctlOp.compact at h
  cases b <;> simp at h <;> subst h <;> simp [Lands]

theorem ctlOp_targets {pc : W32} {R : Reg → W32} {i : Instruction} {ctl : Ctl} {T : List W32}
    (h : ctlOp pc R i = some ctl) (ht : ctlTargets pc i = some T) : Lands pc T ctl := by
  cases i <;> simp only [ctlTargets, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    first
    | exact compact_lands h
    | (simp only [ctlOp, branchOp, Option.map_some, Option.map_none, Option.some.injEq,
          reduceCtorEq] at h
       first
       | (subst h; simp [Lands]; done)
       | (split at h <;> (simp only [Option.some.injEq] at h; subst h; simp [Lands]); done))
    | (simp [ctlOp, branchOp] at h; subst h
       exact .inr ⟨rfl, _, rfl, by split <;> simp⟩)
    | (simp [ctlOp, branchOp] at h)

/-- **Registers read and written** by an ALU instruction (`none` for anything else). -/
def regInfo : Instruction → Option (List Reg × Reg)
  | .add rs rt rd | .sub rs rt rd | .addu rs rt rd | .subu rs rt rd | .and rs rt rd | .or rs rt rd
  | .xor rs rt rd | .nor rs rt rd | .slt rs rt rd | .sltu rs rt rd | .mul rs rt rd | .mulu rs rt rd
  | .muh rs rt rd | .muhu rs rt rd | .div rs rt rd | .mod rs rt rd | .divu rs rt rd
  | .modu rs rt rd | .seleqz rs rt rd | .selnez rs rt rd => some ([regIdx rs, regIdx rt], regIdx rd)
  | .sll rd rt _ | .srl rd rt _ | .sra rd rt _ => some ([regIdx rt], regIdx rd)
  | .sllv rd rt rs | .srlv rd rt rs | .srav rd rt rs => some ([regIdx rt, regIdx rs], regIdx rd)
  | .addiu rs rt _ | .slti rs rt _ | .sltiu rs rt _ | .andi rs rt _ | .ori rs rt _ | .xori rs rt _
  | .aui rs rt _ => some ([regIdx rs], regIdx rt)
  | _ => none

/-- `regInfo` is right: the effect depends only on the registers read, and it writes the register
named (or traps). -/
theorem regInfo_spec {i : Instruction} {rds : List Reg} {w : Reg} (h : regInfo i = some (rds, w)) :
    (∀ R R' : Reg → W32, (∀ r ∈ rds, R r = R' r) → simpleOp R i = simpleOp R' i) ∧
    (∀ R, ∃ e, simpleOp R i = some e ∧ ((∃ v, e = .write w v) ∨ ∃ code, e = .trap code)) := by
  cases i <;> simp only [regInfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨fun R R' hR => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hR
      first
      | simp only [simpleOp, hR]
      | simp only [simpleOp, hR.1, hR.2],
      fun R => by
      first
      | (simp only [simpleOp]; split <;> simp)
      | simp [simpleOp]⟩

end Rewrite
