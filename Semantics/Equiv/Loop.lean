import Semantics.Equiv.Spec

/-!
# Equiv.Loop — loops: invariants and measures

Three tiers (the tactics are in `Tactic.lean`):

1. **Constant trip count**: nothing to do. The symbolic executor (`equiv_run`) evaluates the loop
   condition, which is closed, and unrolls.
2. **Small declared range** of the input that bounds the loop (`InputType.unsigned lo hi`):
   `holds_of_enum` splits the claim into one claim per value; each is a constant-trip-count claim.
3. **Any input**: a loop invariant and a measure (written by the user, or inferred by `EquivCheck`,
   `Infer.lean`). `Ends.loop` is the rule on the
   abstract machine (sound by `Ends.sound`): from the loop head, the body either leaves the loop
   (`Seg` reaches the exit, or traps) or comes back to the head with the invariant re-established and
   the measure smaller. `Ends.ofSeg` gets from the start to the head.

The same rules, stated once on the concrete `step`/`run` (so that they can be used without the
abstract machine): `run_invariant` (one program) and `run_invariant₂` (a pair of programs run side by
side, the invariant relating the two states; a program that is done waits for the other).
-/

namespace Equiv

/-! ## The rules on `step`/`run` -/

/-- **Invariant + measure on `step`.** If `I` holds, and from every state satisfying `I` that is not
done, one `step` keeps `I` and decreases `μ`, then from any `I`-state some `run` reaches a done state
satisfying `I`. -/
theorem run_invariant (I done : State → Prop) (μ : State → Nat)
    (h : ∀ s, I s → ¬ done s → I (step s) ∧ μ (step s) < μ s) :
    ∀ s, I s → ∃ n, done (run s n) ∧ I (run s n) := by
  intro s hs
  induction hm : μ s using Nat.strongRecOn generalizing s with
  | _ m ih =>
    by_cases hd : done s
    · exact ⟨0, hd, hs⟩
    · obtain ⟨hs', hlt⟩ := h s hs hd
      obtain ⟨n, hn, hIn⟩ := ih (μ (step s)) (by omega) (step s) hs' rfl
      exact ⟨n + 1, hn, hIn⟩

/-- **The relational rule**: two programs run side by side (a program that is done waits). If the
relational invariant `I sA sB` holds, and from every related pair that is not done on both sides the
side-by-side step keeps `I` and decreases `μ`, then both reach done states, related by `I`. -/
theorem run_invariant₂ (I : State → State → Prop) (doneA doneB : State → Prop)
    [DecidablePred doneA] [DecidablePred doneB] (μ : State → State → Nat)
    (h : ∀ sA sB, I sA sB → ¬ (doneA sA ∧ doneB sB) →
      I (if doneA sA then sA else step sA) (if doneB sB then sB else step sB) ∧
      μ (if doneA sA then sA else step sA) (if doneB sB then sB else step sB) < μ sA sB) :
    ∀ sA sB, I sA sB → ∃ nA nB, doneA (run sA nA) ∧ doneB (run sB nB) ∧
      I (run sA nA) (run sB nB) := by
  intro sA sB hI
  induction hm : μ sA sB using Nat.strongRecOn generalizing sA sB with
  | _ m ih =>
    by_cases hd : doneA sA ∧ doneB sB
    · exact ⟨0, 0, hd.1, hd.2, hI⟩
    · obtain ⟨hI', hlt⟩ := h sA sB hI hd
      obtain ⟨nA, nB, hA, hB, hIn⟩ := ih _ (by omega) _ _ hI' rfl
      refine ⟨if doneA sA then nA else nA + 1, if doneB sB then nB else nB + 1, ?_, ?_, ?_⟩
      · by_cases ha : doneA sA <;> simp only [ha, ↓reduceIte] at hA ⊢ <;> exact hA
      · by_cases hb : doneB sB <;> simp only [hb, ↓reduceIte] at hB ⊢ <;> exact hB
      · by_cases ha : doneA sA <;> by_cases hb : doneB sB <;>
          simp only [ha, hb, ↓reduceIte] at hIn ⊢ <;> exact hIn

/-! ## The rules on the abstract machine -/

/-- **A run segment**: from `a`, the abstract run reaches the exit (`P`), traps (`P`), or arrives at
`cut` outside a delay slot (`Q`). -/
inductive Seg (c : Code) (cut : W32) (P : AEnd → Prop) (Q : AState → Prop) : AState → Prop
  | exit {a : AState} : a.pc = c.exit → P (.exit a) → Seg c cut P Q a
  | cut {a : AState} : a.pc ≠ c.exit → a.pc = cut → a.pb = none → Q a → Seg c cut P Q a
  | next {a b : AState} : a.pc ≠ c.exit → astep c a = .next b → Seg c cut P Q b → Seg c cut P Q a
  | trap {a : AState} {code : W32} : a.pc ≠ c.exit → astep c a = .trap code → P (.trap code) →
      Seg c cut P Q a

/-- The tactic's form of a segment step (as `Ends.step`). -/
theorem Seg.step {c : Code} {cut : W32} {P : AEnd → Prop} {Q : AState → Prop} {a : AState}
    (hne : a.pc ≠ c.exit)
    (h : match astep c a with
      | .next b => Seg c cut P Q b
      | .trap code => P (.trap code)
      | .stuck => False) : Seg c cut P Q a := by
  cases hs : astep c a with
  | next b => rw [hs] at h; exact .next hne hs h
  | trap code => rw [hs] at h; exact .trap hne hs h
  | stuck => rw [hs] at h; exact h.elim

/-- A segment ending where the run can go on (`Q` → `Ends`) is a run. -/
theorem Ends.ofSeg {c : Code} {cut : W32} {P : AEnd → Prop} {Q : AState → Prop}
    (hQ : ∀ a, a.pc = cut → a.pb = none → Q a → Ends c P a) {a : AState} (h : Seg c cut P Q a) :
    Ends c P a := by
  induction h with
  | exit hpc hP => exact .exit hpc hP
  | cut _ hpc hpb hq => exact hQ _ hpc hpb hq
  | next hne hs _ ih => exact .next hne hs ih
  | trap hne hs hP => exact .trap hne hs hP

/-- `$zero` reads 0, the other registers `R`. -/
def zeroR (R : Reg → W32) : Reg → W32 := fun j => if j = 0 then 0#32 else R j

/-- **The loop rule.** `head` is the loop head; `J` the invariant on the register values there, `m`
the measure. If from every head state satisfying `J` (with `$zero = 0`) the body (at least one
instruction) either leaves the loop with `P`, or comes back to the head with `J` again and a smaller
`m`, then the run from every such head state ends with `P`. -/
theorem Ends.loop {c : Code} {P : AEnd → Prop} (head : W32) (J : (Reg → W32) → Prop)
    (m : (Reg → W32) → Nat) (hne : head ≠ c.exit)
    (hbody : ∀ (R : Reg → W32) (M : W32 → UInt8) (km erl : Bool), J (zeroR R) →
      match astep c ⟨head, none, zeroR R, M, km, erl⟩ with
      | .next b => Seg c head P (fun a' => a'.regs 0 = 0#32 ∧ J a'.regs ∧ m a'.regs < m (zeroR R)) b
      | .trap code => P (.trap code)
      | .stuck => False) :
    ∀ a : AState, a.pc = head → a.pb = none → a.regs 0 = 0#32 → J a.regs → Ends c P a := by
  intro a hpc hpb h0 hR
  induction hm : m a.regs using Nat.strongRecOn generalizing a with
  | _ k ih =>
    have ha : a = ⟨head, none, a.regs, a.mem, a.km, a.erl⟩ := by
      cases a; simp only at hpc hpb; subst hpc hpb; rfl
    rw [ha]
    generalize a.regs = R at h0 hR hm
    generalize a.mem = M
    generalize a.km = km
    generalize a.erl = erl
    have hz : zeroR R = R := by
      funext j; unfold zeroR; by_cases hj : j = 0
      · subst hj; simp [h0]
      · simp [hj]
    have hb := hbody R M km erl (by rw [hz]; exact hR)
    rw [hz] at hb
    cases hs : astep c ⟨head, none, R, M, km, erl⟩ with
    | next b =>
      rw [hs] at hb
      refine .next hne hs (Ends.ofSeg ?_ hb)
      rintro a' hpc' hpb' ⟨h0', hJ, hlt⟩
      exact ih (m a'.regs) (by omega) a' hpc' hpb' h0' hJ rfl
    | trap code => rw [hs] at hb; exact .trap hne hs hb
    | stuck => rw [hs] at hb; exact hb.elim

/-- **The loop rule, from the start**: a segment from `a` to the loop head (arriving there with `J`),
and the body obligation of `Ends.loop`. -/
theorem Ends.ofLoop {c : Code} {P : AEnd → Prop} (head : W32) (J : (Reg → W32) → Prop)
    (m : (Reg → W32) → Nat) (hne : head ≠ c.exit)
    (hbody : ∀ (R : Reg → W32) (M : W32 → UInt8) (km erl : Bool), J (zeroR R) →
      match astep c ⟨head, none, zeroR R, M, km, erl⟩ with
      | .next b => Seg c head P (fun a' => a'.regs 0 = 0#32 ∧ J a'.regs ∧ m a'.regs < m (zeroR R)) b
      | .trap code => P (.trap code)
      | .stuck => False)
    {a : AState} (hentry : Seg c head P (fun a' => a'.regs 0 = 0#32 ∧ J a'.regs) a) : Ends c P a :=
  Ends.ofSeg (fun a' hpc hpb hq => Ends.loop head J m hne hbody a' hpc hpb hq.1 hq.2) hentry

/-- Weakening the end condition. -/
theorem Ends.mono {c : Code} {P Q : AEnd → Prop} (hPQ : ∀ e, P e → Q e) {a : AState}
    (h : Ends c P a) : Ends c Q a := by
  induction h with
  | exit hpc hP => exact .exit hpc (hPQ _ hP)
  | next hne hs _ ih => exact .next hne hs ih
  | trap hne hs hP => exact .trap hne hs (hPQ _ hP)

/-- **A goal put aside**: `Later p` is `p`, wrapped in a structure so that the symbolic executor
(which evaluates by `whnf`) leaves it alone. The run of program B is wrapped in it while program A is
being run (with A's loop rule), and taken up afterwards with B's own loop rule (`equiv_prove_loops`). -/
structure Later (p : Prop) : Prop where
  intro ::
  get : p

/-! ## Enumerating a small range -/

namespace EquivSpec

/-- **`Holds` by enumeration of one input** with a declared unsigned range `[lo, hi]`: it suffices to
prove the abstract-run obligation for each value `k` of that input separately (the obligation
mentions the input only through `x`, which is then known to be `k` at `r`). -/
theorem holds_of_enum (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true) (r : Reg) (lo hi : Nat)
    (hty : (r, InputType.unsigned lo hi) ∈ spec.inputs)
    (h : ∀ k ∈ List.range' lo (hi + 1 - lo), ∀ (x : Reg → W32) (xm : W32 → W32),
      spec.Admissible x xm → ∀ (RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool),
      spec.MemOK xm MA kA eA → spec.MemOK xm MB kB eB →
      spec.AbsAgree (fun j => if j = r then BitVec.ofNat 32 k else x j) RA RB MA MB kA eA kB eB) :
    spec.Holds := by
  apply holds_of_ends spec hvA hvB
  intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
  have hr := hx.1 _ hty
  simp only [InputType.admits, decide_eq_true_eq] at hr
  have hk : (x r).toNat ∈ List.range' lo (hi + 1 - lo) := by
    rw [List.mem_range']; exact ⟨(x r).toNat - lo, by omega, by omega⟩
  have hxeq : (fun j => if j = r then BitVec.ofNat 32 (x r).toNat else x j) = x := by
    funext j; by_cases hj : j = r
    · subst hj; simp
    · simp [hj]
  have := h _ hk x xm hx RA RB MA MB kA eA kB eB hmA hmB
  rwa [hxeq] at this

/-- The obligation of `holds_of_ends_later`: `AbsAgree` with B's run put aside (`Later`) until A's
run ends. -/
def AbsAgreeL (spec : EquivSpec) (x RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool) :
    Prop :=
  Ends spec.progA.code (fun eA' => Later (Ends spec.progB.code
      (fun eB' => eA'.observe spec.outputs spec.memOut = eB'.observe spec.outputs spec.memOut)
      (start spec.progB.code spec.inputs x RB MB kB eB)))
    (start spec.progA.code spec.inputs x RA MA kA eA)

/-- **`Holds` from the abstract runs, B's run put aside**: as `holds_of_ends`, with the obligation
`AbsAgreeL` (each program can then be given its own loop rule). -/
theorem holds_of_ends_later (spec : EquivSpec) (hvA : spec.progA.code.valid = true)
    (hvB : spec.progB.code.valid = true)
    (h : ∀ (x : Reg → W32) (xm : W32 → W32), spec.Admissible x xm →
      ∀ (RA RB : Reg → W32) (MA MB : W32 → UInt8) (kA eA kB eB : Bool),
      spec.MemOK xm MA kA eA → spec.MemOK xm MB kB eB → spec.AbsAgreeL x RA RB MA MB kA eA kB eB) :
    spec.Holds :=
  holds_of_ends spec hvA hvB fun x xm hx RA RB MA MB kA eA kB eB hmA hmB =>
    (h x xm hx RA RB MA MB kA eA kB eB hmA hmB).mono fun _ hl => hl.get

end EquivSpec
end Equiv
