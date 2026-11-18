import Semantics.Rewrite.Rules
import Semantics.Rewrite.Compose

/-!
# Rewrite.Convert — a converter that only applies proved rules, proved correct once

* `Derives c c'`: `c'` is obtained from `c` by a sequence of sound rules, each applied where
  `Applied` holds. `Derives.ends`: every abstract run of `c` from its entry that ends has a run of
  `c'` that ends the same way.
* `appliedB`: `Applied` as one Boolean check (`Applied.of_B`).
* `convert rules c`: scans `c`, tries each rule at each word (an untrusted matcher proposes the
  parameters), keeps an application only when the side condition and `appliedB` pass.
  **`convert_derives`: for every program `c`, `Derives c (convert rules c).1`** — the converter is
  correct by construction, for every input program, with no proof per program.
-/

namespace Rewrite
open Equiv

/-! ## Derivations -/

/-- `c'` is `c` rewritten by a sequence of checked applications of sound rules. -/
inductive Derives : Code → Code → Prop
  | refl (c : Code) : Derives c c
  | step {c c' c'' : Code} (r : Rule) (hr : r.Sound) (p : r.Params) (hp : r.side p) (k : Nat)
      (h : Applied c c' k (r.pat p) (r.rep p) (r.dead p)) (hv : c'.valid = true) :
      Derives c' c'' → Derives c c''

theorem Derives.trans {c c' c'' : Code} (h₁ : Derives c c') (h₂ : Derives c' c'') :
    Derives c c'' := by
  induction h₁ with
  | refl => exact h₂
  | step r hr p hp k h hv _ ih => exact .step r hr p hp k h hv (ih h₂)

theorem Derives.base_eq {c c' : Code} (h : Derives c c') : c'.base = c.base := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ h _ _ ih => rw [ih, h.base]

theorem Derives.valid {c c' : Code} (h : Derives c c') (hv : c.valid = true) : c'.valid = true := by
  induction h with
  | refl => exact hv
  | step _ _ _ _ _ _ hv' _ ih => exact ih hv'

/-- **A derived program ends as the original does**, from the program's entry. -/
theorem Derives.ends {c c' : Code} (hd : Derives c c') {P : AEnd → Prop} {a : AState}
    (he : Ends c P a) (h0 : a.regs 0 = 0#32) (hpb : a.pb = none) (hpc : a.pc = c.base) :
    Ends c' P a := by
  induction hd with
  | refl => exact he
  | step r hr p hp k h _ _ ih =>
    exact ih (Ends.rewrite hr hp h he h0 hpb (hpc ▸ notInterior_base _ _ _)) (by rw [hpc, h.base])

/-- Through `Ends.sound`: run by `step` from any state the abstract entry state describes, the
derived program finishes as the original's abstract run says. -/
theorem Derives.sound {c c' : Code} (hd : Derives c c') (hv : c.valid = true) {P : AEnd → Prop}
    {a : AState} (he : Ends c P a) (h0 : a.regs 0 = 0#32) (hpb : a.pb = none)
    (hpc : a.pc = c.base) {s : State} (hf : Frame c' s) (ha : Abs a s) :
    ∃ t e, Finishes c'.exit s t ∧ P e ∧
      ∀ outs memOut, observe outs memOut t = e.observe outs memOut :=
  Ends.sound (hd.valid hv) (hd.ends he h0 hpb hpc) hf ha

/-- **An equivalence survives any derivation of program B.** -/
theorem AbsHolds.derivesB {spec : EquivSpec} {src : Source} (hd : Derives spec.progB.code src.code)
    (hh : AbsHolds spec) : AbsHolds { spec with progB := src } := by
  intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
  refine Ends.mono (fun eA hB => ?_) (hh x xm hx RA RB MA MB kA eA kB eB hmA hmB)
  have hst : EquivSpec.start src.code spec.inputs x RB MB kB eB =
      EquivSpec.start spec.progB.code spec.inputs x RB MB kB eB := by
    simp only [EquivSpec.start, hd.base_eq]
  show Ends src.code _ (EquivSpec.start src.code spec.inputs x RB MB kB eB)
  rw [hst]
  exact hd.ends hB (start_regs_zero ..) rfl rfl

/-! ## The check, as one Boolean -/

/-- `Applied` as a Boolean. -/
def appliedB (c c' : Code) (k : Nat) (pat rep : List Instruction) (D : List Reg) : Bool :=
  c.valid && decide (0 < pat.length) && decide (c'.base = c.base) &&
    decide (c'.words.length = c.words.length) && decide ((c.instrs.drop k).take pat.length = pat) &&
    decide (c'.instrs = c.instrs.take k ++ rep ++ c.instrs.drop (k + pat.length)) &&
    decide (rep.length = pat.length) && ctlOK c k pat.length &&
    decide (c.words.length - 1 < k ∨ k + pat.length ≤ c.words.length - 1) &&
    deadScan c c.instrs.length (k + pat.length) D

theorem Applied.of_B {c c' : Code} {k : Nat} {pat rep : List Instruction} {D : List Reg}
    (h : appliedB c c' k pat rep D = true) : Applied c c' k pat rep D := by
  simp only [appliedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hpos⟩, hb⟩, hw⟩, hpat⟩, hrep⟩, hlen⟩, hctl⟩, hex⟩, hdead⟩ := h
  exact ⟨hv, hpos, hb, hw, hpat, hrep, hlen, hctl, hex, hdead⟩

/-! ## The converter -/

/-- A rule with its proof, a decision procedure for its side condition and an (untrusted) matcher
that proposes parameters from the instructions at a position. -/
structure RuleImpl where
  name : String
  rule : Rule
  sound : rule.Sound
  dec : DecidablePred rule.side
  find : List Instruction → Option rule.Params

/-- `c` with the `n` words at `k` replaced by `rep` (encoded). -/
def replaceAt (c : Code) (k n : Nat) (rep : List Instruction) : Code :=
  { base := c.base, words := c.words.take k ++ rep.map encode ++ c.words.drop (k + n),
    instrs := c.instrs.take k ++ rep ++ c.instrs.drop (k + n) }

/-- Try one rule at word `k`: the matcher's proposal is kept only if every check passes. Returns the
new program and the length of the block. -/
def tryRule (ri : RuleImpl) (c : Code) (k : Nat) : Option (Code × Nat) :=
  match ri.find (c.instrs.drop k) with
  | none => none
  | some p =>
    let pat := ri.rule.pat p
    let c' := replaceAt c k pat.length (ri.rule.rep p)
    if @decide (ri.rule.side p) (ri.dec p) && appliedB c c' k pat (ri.rule.rep p) (ri.rule.dead p)
        && c'.valid then some (c', pat.length) else none

theorem tryRule_derives {ri : RuleImpl} {c c' : Code} {k n : Nat}
    (h : tryRule ri c k = some (c', n)) : Derives c c' := by
  unfold tryRule at h
  split at h
  · cases h
  · rename_i p _
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hs, ha⟩, hv⟩ := hc
      exact .step ri.rule ri.sound p (@of_decide_eq_true _ (ri.dec p) hs) k (Applied.of_B ha) hv
        (.refl _)
    · cases h

/-- The first rule that applies at `k`, with its name. -/
def tryRules : List RuleImpl → Code → Nat → Option (Code × Nat × String)
  | [], _, _ => none
  | ri :: rs, c, k =>
    match tryRule ri c k with
    | some (c', n) => some (c', n, ri.name)
    | none => tryRules rs c k

theorem tryRules_derives {rs : List RuleImpl} {c c' : Code} {k n : Nat} {nm : String}
    (h : tryRules rs c k = some (c', n, nm)) : Derives c c' := by
  induction rs with
  | nil => cases h
  | cons ri rs ih =>
    simp only [tryRules] at h
    split at h
    · rename_i c'' n' hr; cases h; exact tryRule_derives hr
    · exact ih h

/-- Scan from word `k`, applying the first rule that passes at each word (blocks do not overlap). -/
def convertFrom (rules : List RuleImpl) : Nat → Code → Nat → Code × List (String × Nat)
  | 0, c, _ => (c, [])
  | fuel + 1, c, k =>
    if c.instrs.length ≤ k then (c, []) else
    match tryRules rules c k with
    | some (c', n, nm) =>
      let r := convertFrom rules fuel c' (k + n)
      (r.1, (nm, k) :: r.2)
    | none => convertFrom rules fuel c (k + 1)

/-- **The converter**: the rewritten program and the log of (rule, word) applications. -/
def convert (rules : List RuleImpl) (c : Code) : Code × List (String × Nat) :=
  convertFrom rules (c.instrs.length + 1) c 0

theorem convertFrom_derives (rules : List RuleImpl) :
    ∀ fuel c k, Derives c (convertFrom rules fuel c k).1 := by
  intro fuel
  induction fuel with
  | zero => intro c k; exact .refl c
  | succ fuel ih =>
    intro c k
    simp only [convertFrom]
    split
    · exact .refl c
    · split
      · rename_i c' n nm hr
        exact (tryRules_derives hr).trans (ih c' (k + n))
      · exact ih c (k + 1)

/-- **The converter is correct by construction**: for every program and every rule list, its output
is a derivation of the input, so (`Derives.ends`, `Derives.sound`) every run of the input that ends
is matched by a run of the output that ends the same way. -/
theorem convert_derives (rules : List RuleImpl) (c : Code) : Derives c (convert rules c).1 :=
  convertFrom_derives rules _ c 0

/-- **Converter correctness, stated on `step`.** -/
theorem convert_sound (rules : List RuleImpl) {c : Code} (hv : c.valid = true) {P : AEnd → Prop}
    {a : AState} (he : Ends c P a) (h0 : a.regs 0 = 0#32) (hpb : a.pb = none)
    (hpc : a.pc = c.base) {s : State} (hf : Frame (convert rules c).1 s) (ha : Abs a s) :
    ∃ t e, Finishes (convert rules c).1.exit s t ∧ P e ∧
      ∀ outs memOut, observe outs memOut t = e.observe outs memOut :=
  (convert_derives rules c).sound hv he h0 hpb hpc hf ha

/-! ## Matchers and the rule set -/

/-- `2^k` with `k < 15`, as a `Fin 15`. -/
def log2Small (w : W32) : Option (Fin 15) :=
  let n := w.toNat
  let k := Nat.log2 n
  if h : k < 15 then (if 2 ^ k = n then some ⟨k, h⟩ else none) else none

instance : DecidablePred selectR6.side := fun p => by unfold selectR6; dsimp only; infer_instance
instance : DecidablePred mulPow2Dead.side := fun p => by unfold mulPow2Dead; dsimp only; infer_instance
instance : DecidablePred mulPow2Keep.side := fun p => by unfold mulPow2Keep; dsimp only; infer_instance

def selectR6Impl : RuleImpl where
  name := "select-mask→seleqz/selnez"
  rule := selectR6
  sound := selectR6_sound
  dec := inferInstance
  find
    | .sltu _ c t :: .subu _ _ _ :: .xor a b d :: _ =>
      some (regIdx d, regIdx a, regIdx b, regIdx c, regIdx t)
    | _ => none

def mulPow2DeadImpl : RuleImpl where
  name := "mul-by-2^k→sll (scratch dead)"
  rule := mulPow2Dead
  sound := mulPow2Dead_sound
  dec := inferInstance
  find
    | .addiu _ t imm :: .mul rs _ rd :: _ =>
      (log2Small imm).map fun kk => (regIdx rd, regIdx rs, regIdx t, kk)
    | _ => none

def mulPow2KeepImpl : RuleImpl where
  name := "mul-by-2^k→sll (scratch kept)"
  rule := mulPow2Keep
  sound := mulPow2Keep_sound
  dec := inferInstance
  find
    | .addiu _ t imm :: .mul rs _ rd :: _ =>
      (log2Small imm).map fun kk => (regIdx rd, regIdx rs, regIdx t, kk)
    | _ => none

/-- The demo rule set, most aggressive first. -/
def demoRules : List RuleImpl := [selectR6Impl, mulPow2DeadImpl, mulPow2KeepImpl]

end Rewrite
