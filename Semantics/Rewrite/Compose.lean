import Semantics.Rewrite.Ops
import Semantics.Equiv.Loop

/-!
# Rewrite.Compose — a sound rule, applied anywhere a decidable check allows, preserves every run

`Applied c c' k pat rep D`: program `c'` is program `c` with the block `pat` at word `k` replaced by
`rep` (same length, same base), and a decidable check of `c` passes:

* `ctlOK`: no register jump anywhere in `c` (its target would be unknown); no static branch or jump
  target strictly inside the block; the block's first word is not a delay or forbidden slot;
* the exit is not inside the block;
* `deadScan`: from the end of the block, the registers `D` are overwritten by straight-line ALU
  instructions that do not read them, before the exit.

`Ends.rewrite`: if `r.Sound` and the rule's side condition holds, then every abstract run of `c` that
ends (exit or exception) has a run of `c'` from the same state that ends the same way (`Ends c P a →
Ends c' P a`, for every postcondition `P`). With `Ends.sound` this is a statement about `step`.

`holds_rewriteB`/`holds_rewriteA`: an equivalence proved through `holds_of_ends` survives the rewrite
of either program, with no new proof.
-/

namespace Rewrite
open Equiv

/-! ## Addresses and indices -/

theorem index_addr_self {c : Code} {m : Nat} (h : 4 * m < 2 ^ 32) : c.index (c.addr m) = some m := by
  unfold Code.index Code.addr
  have : (c.base + BitVec.ofNat 32 (4 * m) - c.base).toNat = 4 * m := by simp; omega
  rw [this]; simp

theorem addr_succ (c : Code) (m : Nat) : c.addr m + 4#32 = c.addr (m + 1) := by
  unfold Code.addr
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem addr_inj {c : Code} {m m' : Nat} (h : 4 * m < 2 ^ 32) (h' : 4 * m' < 2 ^ 32)
    (he : c.addr m = c.addr m') : m = m' := by
  have := index_addr_self (c := c) h
  rw [he, index_addr_self h'] at this
  exact (Option.some.inj this).symm

theorem instrAt_addr {c : Code} {m : Nat} (h : 4 * m < 2 ^ 32) :
    c.instrAt (c.addr m) = c.instrs[m]? := by
  unfold Code.instrAt; rw [index_addr_self h]; rfl

/-- The word index of an address is not strictly inside the block `[k, k + n)`. -/
def NotInterior (c : Code) (k n : Nat) (pc : W32) : Prop :=
  ∀ j, c.index pc = some j → ¬ (k < j ∧ j < k + n)

/-- The word index of an address is not in the block `[k, k + n)`. -/
def NotInWin (c : Code) (k n : Nat) (pc : W32) : Prop :=
  ∀ j, c.index pc = some j → ¬ (k ≤ j ∧ j < k + n)

/-- Decidable `NotInterior`. -/
def notInteriorB (c : Code) (k n : Nat) (pc : W32) : Bool :=
  match c.index pc with
  | some j => !(decide (k < j) && decide (j < k + n))
  | none => true

theorem notInterior_of_B {c : Code} {k n : Nat} {pc : W32} (h : notInteriorB c k n pc = true) :
    NotInterior c k n pc := by
  intro j hj
  simp only [notInteriorB, hj, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    at h
  omega

/-! ## The static checks -/

/-- **No unknown jump, no jump into the block, the block is not a slot.** -/
def ctlOK (c : Code) (k n : Nat) : Bool :=
  (List.range c.instrs.length).all fun j =>
    match c.instrs[j]? with
    | none => true
    | some i =>
      match ctlTargets (c.addr j) i with
      | none => false
      | some [] => true
      | some T => T.all (notInteriorB c k n) && !(decide (k ≤ j + 1) && decide (j + 1 < k + n))

/-- **The registers `D` are dead at word `m`**: before the exit, straight-line ALU instructions
that do not read them overwrite all of them (`fuel` bounds the scan). -/
def deadScan (c : Code) : Nat → Nat → List Reg → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | f + 1, m, D@(_ :: _) =>
    decide (m + 1 < c.words.length) &&
      match c.instrs[m]? with
      | some i =>
        match regInfo i with
        | some (rds, w) =>
          rds.all (fun r => decide (r ∉ D)) && deadScan c f (m + 1) (if w = 0 then D else D.erase w)
        | none => false
      | none => false

/-- **`c'` is `c` with `pat` at word `k` replaced by `rep`, and the checks pass.** -/
structure Applied (c c' : Code) (k : Nat) (pat rep : List Instruction) (D : List Reg) : Prop where
  valid : c.valid = true
  pos : 0 < pat.length
  base : c'.base = c.base
  words : c'.words.length = c.words.length
  patAt : (c.instrs.drop k).take pat.length = pat
  repAt : c'.instrs = c.instrs.take k ++ rep ++ c.instrs.drop (k + pat.length)
  len : rep.length = pat.length
  ctl : ctlOK c k pat.length = true
  exit : c.words.length - 1 < k ∨ k + pat.length ≤ c.words.length - 1
  dead : deadScan c c.instrs.length (k + pat.length) D = true

/-! ## Facts the checks give -/

section facts
variable {c c' : Code} {k : Nat} {pat rep : List Instruction} {D : List Reg}

theorem Applied.lenEq (h : Applied c c' k pat rep D) : c.words.length = c.instrs.length := by
  have hv := h.valid
  simp only [Code.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have := congrArg List.length hv.1.1; simpa using this

theorem Applied.fit (h : Applied c c' k pat rep D) : 4 * c.words.length + c.base.toNat < 2 ^ 32 := by
  have hv := h.valid
  simp only [Code.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact hv.1.2

theorem Applied.inside (h : Applied c c' k pat rep D) : k + pat.length ≤ c.instrs.length := by
  have := congrArg List.length h.patAt
  simp only [List.length_take, List.length_drop] at this
  have := h.pos
  omega

theorem Applied.exit_eq (h : Applied c c' k pat rep D) : c'.exit = c.exit := by
  unfold Code.exit Code.addr; rw [h.base, h.words]

theorem Applied.addr_eq (h : Applied c c' k pat rep D) : c'.addr = c.addr := by
  funext m; unfold Code.addr; rw [h.base]

theorem Applied.index_eq (h : Applied c c' k pat rep D) : c'.index = c.index := by
  funext pc; unfold Code.index; rw [h.base]

theorem Applied.pat_get (h : Applied c c' k pat rep D) {j : Nat} (hj : j < pat.length) :
    c.instrs[k + j]? = pat[j]? := by
  have := congrArg (·[j]?) h.patAt
  rw [← this, List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem Applied.rep_get (h : Applied c c' k pat rep D) {j : Nat} (hj : j < pat.length) :
    c'.instrs[k + j]? = rep[j]? := by
  have hk : (c.instrs.take k).length = k := by
    simp only [List.length_take]; have := h.inside; omega
  rw [h.repAt, List.append_assoc, List.getElem?_append_right (by omega), hk, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [h.len]; exact hj)]

theorem Applied.out_get (h : Applied c c' k pat rep D) {j : Nat} (hj : j < k ∨ k + pat.length ≤ j) :
    c'.instrs[j]? = c.instrs[j]? := by
  have hk : (c.instrs.take k).length = k := by
    simp only [List.length_take]; have := h.inside; omega
  rw [h.repAt, List.append_assoc]
  rcases hj with hj | hj
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]
  · rw [List.getElem?_append_right (by omega), hk, List.getElem?_append_right (by rw [h.len]; omega),
      List.getElem?_drop, h.len]
    congr 1; omega

/-- Outside the block, both programs have the same instruction. -/
theorem Applied.instrAt_out (h : Applied c c' k pat rep D) {pc : W32} (hw : NotInWin c k pat.length pc) :
    c'.instrAt pc = c.instrAt pc := by
  unfold Code.instrAt; rw [h.index_eq]
  cases hi : c.index pc with
  | none => rfl
  | some j =>
    simp only [Option.bind_some]
    exact h.out_get (by have := hw j hi; omega)

/-- An instruction of `c` is at an address `c.addr j` with `j` in range. -/
theorem Applied.instrAt_some (_h : Applied c c' k pat rep D) {pc : W32} {i : Instruction}
    (hi : c.instrAt pc = some i) :
    ∃ j, c.index pc = some j ∧ pc = c.addr j ∧ j < c.instrs.length ∧ c.instrs[j]? = some i := by
  unfold Code.instrAt at hi
  cases hj : c.index pc with
  | none => rw [hj] at hi; cases hi
  | some j =>
    rw [hj] at hi
    simp only [Option.bind_some] at hi
    refine ⟨j, rfl, (Code.index_addr hj).symm, ?_, hi⟩
    rcases Nat.lt_or_ge j c.instrs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hi; cases hi

theorem Applied.fit_idx (h : Applied c c' k pat rep D) {j : Nat} (hj : j ≤ c.instrs.length) :
    4 * j < 2 ^ 32 := by
  have := h.fit; have := h.lenEq; omega

end facts

/-! ## The abstract step, in the shapes the proof needs -/

/-- Where a non-control step goes. -/
def nextPc (a : AState) : W32 := match a.pb with | none => a.pc + 4#32 | some t => t

theorem astep_simple {c : Code} {a : AState} {i : Instruction} (hi : c.instrAt a.pc = some i) :
    (∀ r v, simpleOp a.regs i = some (.write r v) →
      astep c a = .next ⟨nextPc a, none, wr a.regs r v, a.mem, a.km, a.erl⟩) ∧
    (∀ code, simpleOp a.regs i = some (.trap code) → astep c a = .trap code) := by
  refine ⟨fun r v hs => ?_, fun code hs => ?_⟩ <;>
  · unfold astep; rw [hi]; dsimp only
    rw [memOp_none_of_simpleOp hs]; dsimp only; rw [hs]; try rfl

theorem astep_zero {c : Code} {a b : AState} (h : astep c a = .next b) (h0 : a.regs 0 = 0#32) :
    b.regs 0 = 0#32 := by
  unfold astep at h
  repeat' split at h
  all_goals first
    | (cases h; exact wr_zero h0 _ _)
    | (cases h; exact h0)
    | cases h

/-- **The shape of an abstract step**: it goes to `nextPc` with nothing pending, or it is a control
transfer outside a slot. -/
theorem astep_shape {c : Code} {a b : AState} (h : astep c a = .next b) :
    ∃ i, c.instrAt a.pc = some i ∧
      ((b.pb = none ∧ b.pc = nextPc a) ∨
       (a.pb = none ∧ ∃ ctl, ctlOp a.pc a.regs i = some ctl ∧ b.pc = ctl.pc ∧ b.pb = ctl.pb)) := by
  unfold astep at h
  split at h
  · cases h
  · rename_i i hi
    refine ⟨i, hi, ?_⟩
    split at h
    · cases h; exact .inl ⟨rfl, rfl⟩
    · cases h; exact .inl ⟨rfl, rfl⟩
    · cases h
    · cases h
    · split at h
      · cases h; exact .inl ⟨rfl, rfl⟩
      · cases h
      · split at h
        · rename_i hpb
          split at h
          · rename_i hc; cases h; exact .inr ⟨hpb, _, hc, rfl, rfl⟩
          · rename_i hc; cases h; exact .inr ⟨hpb, _, hc, rfl, rfl⟩
          · cases h
        · cases h

/-- The memory effect of a program depends only on its base and length, so outside the block both
programs step alike. -/
theorem Applied.astep_out {c c' : Code} {k : Nat} {pat rep : List Instruction} {D : List Reg}
    (h : Applied c c' k pat rep D) {a : AState} (hw : NotInWin c k pat.length a.pc) :
    astep c' a = astep c a := by
  unfold astep; rw [h.instrAt_out hw, memOp_congr h.base h.words]

/-! ## Running the replacement block in `c'` -/

theorem ends_block {c' : Code} {P : AEnd → Prop} (l : List Instruction) :
    ∀ (m : Nat) (a : AState), 4 * (m + l.length) < 2 ^ 32 →
      (∀ j < l.length, c'.instrs[m + j]? = l[j]?) →
      (∀ j < l.length, c'.addr (m + j) ≠ c'.exit) →
      a.pc = c'.addr m → a.pb = none →
      (∀ R'', runBlock l a.regs = .ok R'' →
        Ends c' P ⟨c'.addr (m + l.length), none, R'', a.mem, a.km, a.erl⟩ → Ends c' P a) ∧
      (∀ code, runBlock l a.regs = .trap code → P (.trap code) → Ends c' P a) := by
  induction l with
  | nil =>
    intro m a _ _ _ hpc hpb
    refine ⟨fun R'' hr he => ?_, fun code hr => by cases hr⟩
    cases hr
    have : a = ⟨c'.addr (m + 0), none, a.regs, a.mem, a.km, a.erl⟩ := by
      rw [← hpb, Nat.add_zero, ← hpc]
    rw [this]; exact he
  | cons i is ih =>
    intro m a hfit hins hne hpc hpb
    have hi : c'.instrAt a.pc = some i := by
      rw [hpc, instrAt_addr (by simp at hfit; omega)]
      simpa using hins 0 (by simp)
    have hne0 : a.pc ≠ c'.exit := by rw [hpc]; simpa using hne 0 (by simp)
    have hs := astep_simple hi
    refine ⟨fun R'' hr he => ?_, fun code hr hP => ?_⟩
    · simp only [runBlock] at hr
      split at hr
      · rename_i r v hw
        refine .next hne0 (hs.1 r v hw) ?_
        have hnp : nextPc a = c'.addr (m + 1) := by
          simp only [nextPc, hpb, hpc, addr_succ]
        rw [hnp]
        refine (ih (m + 1) _ (by simp at hfit ⊢; omega) (fun j hj => ?_) (fun j hj => ?_) rfl rfl).1
          R'' hr ?_
        · have := hins (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · have := hne (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · simpa [Nat.add_assoc, Nat.add_comm 1 is.length] using he
      · cases hr
      · cases hr
    · simp only [runBlock] at hr
      split at hr
      · rename_i r v hw
        refine .next hne0 (hs.1 r v hw) ?_
        have hnp : nextPc a = c'.addr (m + 1) := by
          simp only [nextPc, hpb, hpc, addr_succ]
        rw [hnp]
        refine (ih (m + 1) _ (by simp at hfit ⊢; omega) (fun j hj => ?_) (fun j hj => ?_) rfl rfl).2
          code hr hP
        · have := hins (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · have := hne (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      · rename_i code' hw
        cases hr
        exact .trap hne0 (hs.2 _ hw) hP
      · cases hr

/-! ## What the checks give at one word -/

theorem ctlOK_at {c : Code} {k n j : Nat} {i : Instruction} (h : ctlOK c k n = true)
    (hj : j < c.instrs.length) (hi : c.instrs[j]? = some i) :
    ∃ T, ctlTargets (c.addr j) i = some T ∧
      (T = [] ∨ ((∀ t ∈ T, NotInterior c k n t) ∧ ¬ (k ≤ j + 1 ∧ j + 1 < k + n))) := by
  unfold ctlOK at h
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [hi] at this
  dsimp only at this
  split at this
  · cases this
  · rename_i hT; exact ⟨[], hT, .inl rfl⟩
  · rename_i T _ hT
    refine ⟨T, hT, .inr ⟨fun t ht => notInterior_of_B ?_, ?_⟩⟩
    · simp only [Bool.and_eq_true, List.all_eq_true] at this; exact this.1 t ht
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at this
      omega

theorem deadScan_cons {c : Code} {f m : Nat} {D : List Reg} (hD : D ≠ [])
    (h : deadScan c f m D = true) :
    ∃ f' i rds w, f = f' + 1 ∧ m + 1 < c.words.length ∧ c.instrs[m]? = some i ∧
      regInfo i = some (rds, w) ∧ (∀ r ∈ rds, r ∉ D) ∧
      deadScan c f' (m + 1) (if w = 0 then D else D.erase w) = true := by
  match D, f, h with
  | [], _, _ => exact absurd rfl hD
  | _ :: _, 0, h => simp [deadScan] at h
  | d :: ds, f' + 1, h =>
    simp only [deadScan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt, hrest⟩ := h
    split at hrest
    · rename_i i hi
      split at hrest
      · rename_i rds w hri
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrest
        exact ⟨f', i, rds, w, rfl, hlt, hi, hri, hrest.1, hrest.2⟩
      · cases hrest
    · cases hrest

/-! ## Blocks, one instruction at a time -/

theorem runBlock_mid {pat : List Instruction} {j : Nat} (hj : j < pat.length) {R R1 : Reg → W32}
    (h : runBlock (pat.take j) R = .ok R1) :
    runBlock pat R = runBlock (pat[j] :: pat.drop (j + 1)) R1 := by
  rw [show runBlock pat R = runBlock (pat.take j ++ pat.drop j) R by rw [List.take_append_drop],
    runBlock_append_ok h, List.drop_eq_getElem_cons hj]

theorem runBlock_take_succ {pat : List Instruction} {j : Nat} (hj : j < pat.length)
    {R R1 : Reg → W32} {r : Reg} {v : W32} (h : runBlock (pat.take j) R = .ok R1)
    (hs : simpleOp R1 pat[j] = some (.write r v)) :
    runBlock (pat.take (j + 1)) R = .ok (wr R1 r v) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, runBlock_append_ok h]
  simp [runBlock, hs]

/-! ## The simulation -/

/-- **The relation between a state of `c` and a state of `c'`**: the same state outside the block;
inside the block, `c`'s state has run `j` pattern instructions while `c'`'s waits at the block's
start; after the block, the same state except the registers `D`, which are dead. -/
inductive Rel (c : Code) (k : Nat) (pat : List Instruction) : AState → AState → Prop
  | sync {a : AState} : a.regs 0 = 0#32 → NotInWin c k pat.length a.pc →
      (∀ t, a.pb = some t → NotInterior c k pat.length t) → Rel c k pat a a
  | mid {a a' : AState} (j : Nat) : j < pat.length → a.pc = c.addr (k + j) → a.pb = none →
      a'.pc = c.addr k → a'.pb = none → a.mem = a'.mem → a.km = a'.km → a.erl = a'.erl →
      a'.regs 0 = 0#32 → runBlock (pat.take j) a'.regs = .ok a.regs → Rel c k pat a a'
  | tail {a a' : AState} (m f : Nat) (D : List Reg) : D ≠ [] → a.pc = c.addr m →
      k + pat.length ≤ m → a'.pc = a.pc → a.pb = none → a'.pb = none → a.mem = a'.mem →
      a.km = a'.km → a.erl = a'.erl → a.regs 0 = 0#32 → a'.regs 0 = 0#32 →
      AgreeOff D a.regs a'.regs → deadScan c f m D = true → Rel c k pat a a'

section main
variable {c c' : Code} {k : Nat} {pat rep : List Instruction} {D0 : List Reg}

/-- A state outside any slot into the block is related to itself. -/
theorem Applied.rel_self (h : Applied c c' k pat rep D0) {b : AState} (hz : b.regs 0 = 0#32)
    (hni : NotInterior c k pat.length b.pc)
    (hpb : ∀ t, b.pb = some t → NotInterior c k pat.length t ∧ NotInWin c k pat.length b.pc) :
    Rel c k pat b b := by
  by_cases hk : c.index b.pc = some k
  · have hbpb : b.pb = none := by
      cases hb : b.pb with
      | none => rfl
      | some t => exact absurd ⟨Nat.le_refl k, by have := h.pos; omega⟩ ((hpb t hb).2 k hk)
    exact .mid 0 h.pos (by simpa using (Code.index_addr hk).symm) hbpb (Code.index_addr hk).symm
      hbpb rfl rfl rfl hz (by simp [runBlock])
  · refine .sync hz (fun j hj hin => ?_) (fun t ht => (hpb t ht).1)
    rcases Nat.eq_or_lt_of_le hin.1 with he | hlt
    · subst he; exact hk hj
    · exact hni j hj ⟨hlt, hin.2⟩

theorem Applied.notInterior_addr (h : Applied c c' k pat rep D0) {m : Nat}
    (hm : m ≤ c.instrs.length) (hk : ¬ (k < m ∧ m < k + pat.length)) :
    NotInterior c k pat.length (c.addr m) := by
  intro j hj
  rw [index_addr_self (h.fit_idx hm)] at hj
  cases hj; exact hk

theorem Applied.exit_ne (h : Applied c c' k pat rep D0) {m : Nat} (hm : m ≤ c.instrs.length)
    (hne : m ≠ c.words.length - 1) : c.addr m ≠ c.exit := by
  intro he
  exact hne (addr_inj (h.fit_idx hm) (h.fit_idx (by have := h.lenEq; omega)) he)

theorem Applied.addr_eq_exit (h : Applied c c' k pat rep D0) {m : Nat} (hm : m ≤ c.instrs.length)
    (he : c.addr m = c.exit) : m = c.words.length - 1 :=
  Classical.byContradiction fun hne => h.exit_ne hm hne he

/-- **The composition theorem, relational form.** -/
theorem Applied.sim (h : Applied c c' k pat rep D0)
    (hS : ∀ R : Reg → W32, R 0 = 0#32 → (runBlock pat R).Equiv D0 (runBlock rep R))
    {P : AEnd → Prop} {a : AState} (he : Ends c P a) : ∀ a', Rel c k pat a a' → Ends c' P a' := by
  have hlen := h.lenEq
  have hin := h.inside
  have hpos := h.pos
  have hexit := h.exit
  -- the replacement block runs in `c'` from `a'` at the block's start
  have block : ∀ a' : AState, a'.pc = c.addr k → a'.pb = none →
      (∀ R'', runBlock rep a'.regs = .ok R'' →
        Ends c' P ⟨c.addr (k + pat.length), none, R'', a'.mem, a'.km, a'.erl⟩ → Ends c' P a') ∧
      (∀ code, runBlock rep a'.regs = .trap code → P (.trap code) → Ends c' P a') := by
    intro a' hpc hpb
    have := ends_block (c' := c') (P := P) rep k a' (by rw [h.len]; exact h.fit_idx hin)
      (fun j hj => h.rep_get (by rw [← h.len]; exact hj))
      (fun j hj => by
        have hj' : j < pat.length := h.len ▸ hj
        rw [h.addr_eq, h.exit_eq]
        exact h.exit_ne (by omega) (by omega))
      (by rw [h.addr_eq]; exact hpc) hpb
    rw [h.addr_eq, h.len] at this
    exact this
  induction he with
  | @exit a hpc hP =>
    intro a' hrel
    cases hrel with
    | sync => exact .exit (by rw [h.exit_eq]; exact hpc) hP
    | mid j hj hapc =>
      have := h.addr_eq_exit (by omega) (hapc ▸ hpc); omega
    | tail m f D hD hapc =>
      obtain ⟨_, _, _, _, _, hlt, _⟩ := deadScan_cons hD (by assumption)
      have := h.addr_eq_exit (by omega) (hapc ▸ hpc); omega
  | @next a b hne hs _ ih =>
    intro a' hrel
    cases hrel with
    | sync hz hw hpbt =>
      have hs' : astep c' a = .next b := (h.astep_out hw).trans hs
      refine .next (by rw [h.exit_eq]; exact hne) hs' (ih b ?_)
      obtain ⟨i, hi, hsh⟩ := astep_shape hs
      obtain ⟨j, hidx, hpcj, hjl, hij⟩ := h.instrAt_some hi
      have hjw := hw j hidx
      refine h.rel_self (astep_zero hs hz) ?_ ?_
      · rcases hsh with ⟨_, hbpc⟩ | ⟨hapb, ctl, hctl, hbpc, _⟩
        · rw [hbpc]; unfold nextPc
          cases hp : a.pb with
          | none => rw [hpcj, addr_succ]; exact h.notInterior_addr (by omega) (by omega)
          | some t => exact hpbt t hp
        · obtain ⟨T, hT, hTc⟩ := ctlOK_at h.ctl hjl hij
          have hl := ctlOp_targets (hpcj ▸ hctl) hT
          rcases hTc with rfl | ⟨hTn, hslot⟩
          · rcases hl with ⟨_, hm⟩ | ⟨_, _, _, hm⟩ <;> simp at hm
          · rcases hl with ⟨_, hm⟩ | ⟨hp4, _, _, _⟩
            · rw [hbpc]; exact hTn _ hm
            · rw [hbpc, hp4, addr_succ]; exact h.notInterior_addr (by omega) (by omega)
      · intro t hbt
        rcases hsh with ⟨hbpb, _⟩ | ⟨hapb, ctl, hctl, hbpc, hbpb⟩
        · rw [hbpb] at hbt; cases hbt
        · obtain ⟨T, hT, hTc⟩ := ctlOK_at h.ctl hjl hij
          have hl := ctlOp_targets (hpcj ▸ hctl) hT
          rcases hTc with rfl | ⟨hTn, hslot⟩
          · rcases hl with ⟨_, hm⟩ | ⟨_, _, _, hm⟩ <;> simp at hm
          · rcases hl with ⟨hpbn, _⟩ | ⟨hp4, t', ht', hm⟩
            · rw [hbpb, hpbn] at hbt; cases hbt
            · rw [hbpb, ht'] at hbt; cases hbt
              refine ⟨hTn _ hm, ?_⟩
              rw [hbpc, hp4, addr_succ]
              intro j' hj'
              rw [index_addr_self (h.fit_idx (by omega))] at hj'
              cases hj'; exact hslot
    | mid jj hj hapc hapb ha'pc ha'pb hmem hkm herl hz' hrun =>
      have hi : c.instrAt a.pc = some pat[jj] := by
        rw [hapc, instrAt_addr (h.fit_idx (by omega)), h.pat_get hj, List.getElem?_eq_getElem hj]
      have hE := hS a'.regs hz'
      rw [runBlock_mid hj hrun] at hE
      have hst := astep_simple hi
      cases hso : simpleOp a.regs pat[jj] with
      | none => simp [runBlock, hso, BRes.Equiv] at hE
      | some e =>
        cases e with
        | trap code => rw [hst.2 code hso] at hs; cases hs
        | write r v =>
          rw [hst.1 r v hso] at hs; cases hs
          have hnp : nextPc a = c.addr (k + (jj + 1)) := by
            simp only [nextPc, hapb, hapc, addr_succ, Nat.add_assoc]
          have hrun' := runBlock_take_succ hj hrun hso
          rcases Nat.lt_or_ge (jj + 1) pat.length with hlt | hge
          · exact ih a' (.mid (jj + 1) hlt hnp rfl ha'pc ha'pb hmem hkm herl hz' hrun')
          · have hjn : jj + 1 = pat.length := by omega
            rw [hjn, List.take_length] at hrun'
            have hE' := hS a'.regs hz'
            rw [hrun'] at hE'
            have hz1 : wr a.regs r v 0 = 0#32 :=
              wr_zero (runBlock_ok_zero hz' hrun) r v
            cases hrep : runBlock rep a'.regs with
            | trap _ => rw [hrep] at hE'; exact hE'.elim
            | unsupported => rw [hrep] at hE'; exact hE'.elim
            | ok R'' =>
              rw [hrep] at hE'
              refine (block a' ha'pc ha'pb).1 R'' hrep (ih _ ?_)
              rw [hnp, hjn]
              by_cases hD : D0 = []
              · subst hD
                have hR : wr a.regs r v = R'' := funext fun j => hE' j (by simp)
                rw [hR, ← hmem, ← hkm, ← herl]
                refine h.rel_self (hR ▸ hz1) (h.notInterior_addr hin (by omega)) ?_
                intro t ht; cases ht
              · exact .tail _ c.instrs.length D0 hD rfl (Nat.le_refl _) rfl rfl rfl hmem hkm herl hz1
                  (runBlock_ok_zero hz' hrep) hE' h.dead
    | tail m f D hD hapc hm ha'pc hapb ha'pb hmem hkm herl hz hz' hag hscan =>
      obtain ⟨f', i, rds, w, rfl, hlt, hi, hri, hrds, hscan'⟩ := deadScan_cons hD hscan
      have hia : c.instrAt a.pc = some i := by rw [hapc, instrAt_addr (h.fit_idx (by omega)), hi]
      have hwin : NotInWin c k pat.length a'.pc := by
        rw [ha'pc, hapc]; intro j hj
        rw [index_addr_self (h.fit_idx (by omega))] at hj; cases hj; omega
      have hia' : c'.instrAt a'.pc = some i := by rw [h.instrAt_out hwin, ha'pc, hia]
      obtain ⟨hdep, hex⟩ := regInfo_spec hri
      have hsame : simpleOp a.regs i = simpleOp a'.regs i :=
        hdep _ _ (fun r hr => hag r (hrds r hr))
      obtain ⟨e, he1, hcase⟩ := hex a.regs
      rcases hcase with ⟨v, rfl⟩ | ⟨code, rfl⟩
      · rw [(astep_simple hia).1 w v he1] at hs; cases hs
        have hs' := (astep_simple hia').1 w v (hsame ▸ he1)
        refine .next (by rw [ha'pc, h.exit_eq]; exact hne) hs' (ih _ ?_)
        have hnp : nextPc a = c.addr (m + 1) := by simp only [nextPc, hapb, hapc, addr_succ]
        have hnp' : nextPc a' = c.addr (m + 1) := by
          simp only [nextPc, ha'pb, ha'pc, hapc, addr_succ]
        rw [hnp, hnp']
        have hag' : AgreeOff (if w = 0 then D else D.erase w) (wr a.regs w v) (wr a'.regs w v) := by
          intro j hj
          unfold wr
          split
          · rfl
          · rename_i hn
            apply hag
            by_cases hw0 : w = 0
            · simpa [hw0] using hj
            · simp only [hw0, ↓reduceIte] at hj
              have hjw : j ≠ w := fun e => hn ⟨hw0, e⟩
              exact fun hjD => hj ((List.mem_erase_of_ne hjw).2 hjD)
        by_cases hD' : (if w = 0 then D else D.erase w) = []
        · rw [hD'] at hag'
          have hR : wr a.regs w v = wr a'.regs w v := funext fun j => hag' j (by simp)
          rw [hR, hmem, hkm, herl]
          exact h.rel_self (wr_zero hz' w v) (h.notInterior_addr (by omega) (by omega))
            (fun t ht => by cases ht)
        · exact .tail (m + 1) f' _ hD' rfl (by omega) rfl rfl rfl hmem hkm herl (wr_zero hz w v)
            (wr_zero hz' w v) hag' hscan'
      · rw [(astep_simple hia).2 code he1] at hs; cases hs
  | @trap a code hne hs hP =>
    intro a' hrel
    cases hrel with
    | sync _ hw _ => exact .trap (by rw [h.exit_eq]; exact hne) ((h.astep_out hw).trans hs) hP
    | mid jj hj hapc hapb ha'pc ha'pb hmem hkm herl hz' hrun =>
      have hi : c.instrAt a.pc = some pat[jj] := by
        rw [hapc, instrAt_addr (h.fit_idx (by omega)), h.pat_get hj, List.getElem?_eq_getElem hj]
      have hE := hS a'.regs hz'
      rw [runBlock_mid hj hrun] at hE
      have hst := astep_simple hi
      cases hso : simpleOp a.regs pat[jj] with
      | none => simp [runBlock, hso, BRes.Equiv] at hE
      | some e =>
        cases e with
        | write r v => rw [hst.1 r v hso] at hs; cases hs
        | trap code' =>
          rw [hst.2 code' hso] at hs; cases hs
          simp only [runBlock, hso] at hE
          cases hrep : runBlock rep a'.regs with
          | trap c2 =>
            rw [hrep] at hE; simp only [BRes.Equiv] at hE; subst hE
            exact (block a' ha'pc ha'pb).2 _ hrep hP
          | ok _ => rw [hrep] at hE; exact hE.elim
          | unsupported => rw [hrep] at hE; exact hE.elim
    | tail m f D hD hapc hm ha'pc hapb ha'pb hmem hkm herl hz hz' hag hscan =>
      obtain ⟨f', i, rds, w, rfl, hlt, hi, hri, hrds, hscan'⟩ := deadScan_cons hD hscan
      have hia : c.instrAt a.pc = some i := by rw [hapc, instrAt_addr (h.fit_idx (by omega)), hi]
      have hwin : NotInWin c k pat.length a'.pc := by
        rw [ha'pc, hapc]; intro j hj
        rw [index_addr_self (h.fit_idx (by omega))] at hj; cases hj; omega
      have hia' : c'.instrAt a'.pc = some i := by rw [h.instrAt_out hwin, ha'pc, hia]
      obtain ⟨hdep, hex⟩ := regInfo_spec hri
      have hsame : simpleOp a.regs i = simpleOp a'.regs i :=
        hdep _ _ (fun r hr => hag r (hrds r hr))
      obtain ⟨e, he1, hcase⟩ := hex a.regs
      rcases hcase with ⟨v, rfl⟩ | ⟨code', rfl⟩
      · rw [(astep_simple hia).1 w v he1] at hs; cases hs
      · rw [(astep_simple hia).2 code' he1] at hs; cases hs
        exact .trap (by rw [ha'pc, h.exit_eq]; exact hne) ((astep_simple hia').2 _ (hsame ▸ he1)) hP

end main

/-! ## The composition theorem -/

/-- **The composition theorem.** A sound rule, applied at word `k` of `c` where the decidable checks
pass (`Applied`), gives a program `c'` in which every abstract run of `c` that ends has a run from
the same state that ends the same way: `Ends c P a → Ends c' P a`, for every postcondition `P`, from
every state outside a slot and not inside the block. -/
theorem Ends.rewrite {r : Rule} (hr : r.Sound) {p : r.Params} (hp : r.side p) {c c' : Code}
    {k : Nat} (h : Applied c c' k (r.pat p) (r.rep p) (r.dead p)) {P : AEnd → Prop} {a : AState}
    (he : Ends c P a) (h0 : a.regs 0 = 0#32) (hpb : a.pb = none)
    (hpc : NotInterior c k (r.pat p).length a.pc) : Ends c' P a :=
  h.sim (hr p hp).2.2 he a (h.rel_self h0 hpc (by intro t ht; rw [hpb] at ht; cases ht))

/-- The same, through `Ends.sound`: the rewritten program, run by `step` from any state the abstract
state describes, finishes as the original's abstract run says. -/
theorem Ends.rewrite_sound {r : Rule} (hr : r.Sound) {p : r.Params} (hp : r.side p) {c c' : Code}
    {k : Nat} (h : Applied c c' k (r.pat p) (r.rep p) (r.dead p)) (hv' : c'.valid = true)
    {P : AEnd → Prop} {a : AState} (he : Ends c P a) (h0 : a.regs 0 = 0#32) (hpb : a.pb = none)
    (hpc : NotInterior c k (r.pat p).length a.pc) {s : State} (hf : Frame c' s) (ha : Abs a s) :
    ∃ t e, Finishes c'.exit s t ∧ P e ∧
      ∀ outs memOut, observe outs memOut t = e.observe outs memOut :=
  Ends.sound hv' (Ends.rewrite hr hp h he h0 hpb hpc) hf ha

theorem start_regs_zero (c : Code) (ins : List (Reg × InputType)) (x R : Reg → W32)
    (M : W32 → UInt8) (km erl : Bool) : (EquivSpec.start c ins x R M km erl).regs 0 = 0#32 := by
  simp [EquivSpec.start, EquivSpec.withInputs]

theorem notInterior_base (c : Code) (k n : Nat) : NotInterior c k n c.base := by
  intro j hj
  simp [Code.index] at hj
  omega

/-! ## Equivalences survive rewriting -/

/-- **The abstract form of `Holds`**: the premise of `holds_of_ends`, which every proof by the
`equiv_*` tactics establishes. -/
def AbsHolds (spec : EquivSpec) : Prop :=
  ∀ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm →
    ∀ (RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool),
    spec.MemOK xm MA kA eA → spec.MemOK xm MB kB eB → spec.AbsAgree x RA RB MA MB kA eA kB eB

theorem AbsHolds.holds {spec : EquivSpec} (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true) (h : AbsHolds spec) : spec.Holds :=
  EquivSpec.holds_of_ends spec hvA hvB h

/-- **Rewriting program B keeps an equivalence**: if A ≡ B is established abstractly, then A ≡ B'
for B' obtained from B by a sound rule at a checked place. No proof about B' is needed. -/
theorem AbsHolds.rewriteB {r : Rule} (hr : r.Sound) {p : r.Params} (hp : r.side p)
    {spec : EquivSpec} {src : Source} {k : Nat}
    (h : Applied spec.progB.code src.code k (r.pat p) (r.rep p) (r.dead p))
    (hh : AbsHolds spec) : AbsHolds { spec with progB := src } := by
  intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
  refine Ends.mono (fun eA hB => ?_) (hh x xm hx RA RB MA MB kA eA kB eB hmA hmB)
  have hst : EquivSpec.start src.code spec.inputs x RB MB kB eB =
      EquivSpec.start spec.progB.code spec.inputs x RB MB kB eB := by
    simp only [EquivSpec.start, h.base]
  show Ends src.code _ (EquivSpec.start src.code spec.inputs x RB MB kB eB)
  rw [hst]
  exact Ends.rewrite hr hp h hB (start_regs_zero ..) rfl (notInterior_base _ _ _)

/-- **Rewriting program A keeps an equivalence.** -/
theorem AbsHolds.rewriteA {r : Rule} (hr : r.Sound) {p : r.Params} (hp : r.side p)
    {spec : EquivSpec} {src : Source} {k : Nat}
    (h : Applied spec.progA.code src.code k (r.pat p) (r.rep p) (r.dead p))
    (hh : AbsHolds spec) : AbsHolds { spec with progA := src } := by
  intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
  have hst : EquivSpec.start src.code spec.inputs x RA MA kA eA =
      EquivSpec.start spec.progA.code spec.inputs x RA MA kA eA := by
    simp only [EquivSpec.start, h.base]
  show Ends src.code _ (EquivSpec.start src.code spec.inputs x RA MA kA eA)
  rw [hst]
  exact Ends.rewrite hr hp h (hh x xm hx RA RB MA MB kA eA kB eB hmA hmB) (start_regs_zero ..) rfl
    (notInterior_base _ _ _)

end Rewrite
