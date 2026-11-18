import Lean.Elab.Tactic
import Semantics.Equiv.Loader
import Semantics.Equiv.Loop
import Semantics.Equiv.ArithNorm
import Semantics.Specs.SelfModifying

/-!
# Equiv.Tactic — symbolic execution by evaluation

The tactics prove `EquivSpec.Holds` / `EquivSpec.Refuted` through `holds_of_ends`,
`refuted_of_ends`, `holds_of_enum` and the loop rule `Ends.loop`. What they do is evaluation:

* `equiv_whnf`: replace the goal by its weak head normal form (with the discriminants of a stuck
  `match` reduced too). On `match astep c a with …` this runs the abstract machine one instruction.
* `equiv_step` / `equiv_run`: at the exit take `Ends.exit` (`decide` proves `pc = exit`); otherwise
  `Ends.step` and evaluate; inside a loop segment the same with `Seg.*`, stopping at the loop head;
  when the evaluation is stuck on a condition that depends on the inputs (a branch, an overflow
  check), `equiv_split` cases on it (deciding it with `decide` when it is closed, and discarding a
  case whose condition is impossible once the register reads are evaluated).
* `equiv_prove` (straight-line code and forward branches), `equiv_refute [(r, v), …]` (a concrete
  input; everything is evaluation), `equiv_prove_enum r lo hi` (tier 2: enumerate a small declared
  range of one input; six values of a loop counter take about 15 s), `equiv_prove_loop` (tier 3: a
  loop in program A with a user invariant and measure). Each ends with a controlled `simp_all only`
  (`equiv_simp`) and `bv_omega`; goals they cannot close are left to the user, stated over the input
  values `x r` (and, for loops, the register values at the loop head).

Every step is checked by the kernel: `decide` and the `whnf` replacements are definitional unfolding
of `astep`, whose soundness is `Ends.sound`.

* `equiv_prove_loops loopA (…) loopB (…)`: a loop in A, in B or in both, each with its own invariant
  and measure (`Ends.ofLoop`; B's run is put aside with `Later` while A runs). `EquivCheck` infers
  the invariants (`Infer.lean`). Its arithmetic phase is the ring phase `equiv_ring` (`grind`).

Limits: the executor knows the instructions of `simpleOp`/`memOp`/`ctlOp` (no FPU, no LL/SC, no
`b*zalc`); a register jump (`jr`, `jalr`) must reach a known address (a `$ra` set by `jal` is one);
memory addresses must be concrete when a load or store executes (a pointer held in an input register
is not handled); one loop per program, with an invariant on registers only.
-/

namespace Equiv

open Lean Elab Tactic Meta

/-- `whnf` at transparency `all`; if the evaluation fails (e.g. it hits the recursion limit on a
closed arithmetic condition), the term unchanged. -/
def whnfSafe (e : Expr) : MetaM Expr :=
  tryCatchRuntimeEx (withTransparency .all <| whnf e) (fun _ => pure e)

/-- Weak head normal form that also reduces the discriminants of a stuck `match` (bounded depth),
stopping at `if-then-else`: a stuck evaluation of the abstract machine then shows the condition it
is stuck on, which `split` can case on. A stuck application of one of this framework's definitions
(`astep`, …) is unfolded once by delta, so that its own stuck `match` becomes visible. -/
def deepHead : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | n + 1, e => do
    if e.isAppOf ``ite || e.isAppOf ``dite then return e
    let e1 ← whnfSafe e
    match ← matchMatcherApp? e1 with
    | some app =>
      let mut changed := false
      let mut discrs := #[]
      for d in app.discrs do
        let d0 ← deepHead n d
        -- a constructor application: also reduce its arguments (nested patterns)
        let d' ← do
          let f := d0.getAppFn
          if let .const cn _ := f then
            if (← getEnv).isConstructor cn then
              let args ← d0.getAppArgs.mapM (deepHead n)
              pure (mkAppN f args)
            else pure d0
          else pure d0
        if d' != d then changed := true
        discrs := discrs.push d'
      if !changed then return e1
      let e' := { app with discrs := discrs }.toExpr
      let e'' ← whnfSafe e'
      if e'' != e' then deepHead n e'' else return e'
    | none =>
      let ours := match e1.getAppFn.constName? with
        | some c => c.getRoot == `Equiv
        | none => false
      if !ours then return e1
      match ← withTransparency .all <| delta? e1 with
      | some e2 =>
        let e2 ← whnfCore e2
        if e2 != e1 then deepHead n e2 else return e1
      | none => return e1

/-- Replace the main goal by `deepHead` of it. Fails if nothing changes. -/
elab "equiv_whnf" : tactic => liftMetaTactic1 fun g => do
  let t ← g.getType
  let t' ← deepHead 64 t
  if t' == t then throwError "equiv_whnf: no progress"
  g.replaceTargetDefEq t'

/-- Unfold the `EquivSpec` constant of a goal `EquivSpec.Holds spec` / `EquivSpec.Refuted spec`. -/
elab "equiv_unfold_spec" : tactic => do
  let t ← getMainTarget
  let t ← whnfR t
  let some e := t.getAppArgs.back? | throwError "equiv_unfold_spec: unexpected goal"
  if let .const n _ := e.getAppFn then
    evalTactic (← `(tactic| unfold $(mkIdent n):ident))

/-- The simp set that evaluates reads of the abstract register file (`wr`, `zeroR`, `withInputs`,
register numbers, literal immediates and register names). Used on branch conditions. -/
macro "equiv_regs_simp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [Equiv.wr, Equiv.zeroR, Equiv.EquivSpec.withInputs, _root_.regIdx, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Fin.reduceOfNat, Fin.reduceEq, Fin.isValue, ↓reduceIte,
    Fin.ofNat_zero, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and,
    false_and, List.any_cons, List.any_nil, Fin.reduceBEq, Bool.or_self, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, BEq.rfl, beq_iff_eq, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
    _root_.signExt16, _root_.zeroExt16, BitVec.reduceSignExtend, BitVec.reduceHShiftLeft,
    BitVec.reduceExtractLsb', BitVec.reduceExtractLsb, BitVec.reduceSetWidth, BitVec.reduceEq,
    BitVec.reduceBEq, BitVec.reduceToNat, BitVec.reduceSShiftRight, BitVec.reduceZeroExtend, BitVec.extractLsb_ofNat, BitVec.reduceOr,
    BitVec.reduceAnd, Equiv.Reg.zero, Equiv.Reg.at, Equiv.Reg.v0, Equiv.Reg.v1, Equiv.Reg.a0,
    Equiv.Reg.a1, Equiv.Reg.a2, Equiv.Reg.a3, Equiv.Reg.t0, Equiv.Reg.t1, Equiv.Reg.t2, Equiv.Reg.t3,
    Equiv.Reg.t4, Equiv.Reg.t5, Equiv.Reg.t6, Equiv.Reg.t7, Equiv.Reg.s0, Equiv.Reg.s1, Equiv.Reg.s2,
    Equiv.Reg.s3, Equiv.Reg.s4, Equiv.Reg.s5, Equiv.Reg.s6, Equiv.Reg.s7, Equiv.Reg.t8, Equiv.Reg.t9,
    Equiv.Reg.k0, Equiv.Reg.k1, Equiv.Reg.gp, Equiv.Reg.sp, Equiv.Reg.fp, Equiv.Reg.ra,
    Equiv.inputOf, List.lookup, Option.getD_some, Nat.reduceSub, Nat.reduceShiftRight, BitVec.reduceOfNat, Nat.reduceAdd] $(loc)?)

/-- The first `if-then-else` in the goal (outermost first): if its condition is closed, decide it
(`decide`, kernel evaluation) and take that branch; otherwise case-split on it, simplify that `if` in
both cases, and evaluate the register reads in the new hypothesis (`equiv_regs_simp`), which closes a
case whose condition is impossible (e.g. a loop counter that is known in this run). -/
elab "equiv_split" : tactic => withMainContext do
  let t ← getMainTarget
  let some e := t.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars)
    | throwError "equiv_split: no if-then-else in the goal"
  let stx ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| first
    | (have h_dec : $stx := by decide
       simp only [h_dec, ↓reduceIte])
    | (have h_dec : ¬ $stx := by decide
       simp only [h_dec, ↓reduceIte])
    | (by_cases h_split : $stx <;> simp only [h_split, ↓reduceIte, not_false_eq_true] <;>
       try equiv_regs_simp at h_split)))

/-- Fail unless the goal is syntactically an `Ends` (resp. `Seg`) proposition (so that `refine` does
not try to unfold a stuck goal while unifying). -/
elab "equiv_is_ends" : tactic => do
  let t ← getMainTarget
  unless t.isAppOf ``Equiv.Ends do throwError "not an Ends goal"
elab "equiv_is_seg" : tactic => do
  let t ← getMainTarget
  unless t.isAppOf ``Equiv.Seg do throwError "not a Seg goal"

/-- Fail on a goal put aside (`Later`, see `equiv_prove_loops`); `equiv_is_later`: fail otherwise. -/
elab "equiv_not_later" : tactic => do
  let t ← getMainTarget
  if t.isAppOf ``Equiv.Later then throwError "a goal put aside (Later)"
elab "equiv_is_later" : tactic => do
  let t ← getMainTarget
  unless t.isAppOf ``Equiv.Later do throwError "not a goal put aside (Later)"

/-- Fail if the goal has an `if-then-else` (a `pc` that depends on a branch condition is split
first, by `equiv_split`). -/
elab "equiv_no_ite" : tactic => do
  let t ← getMainTarget
  if (t.find? fun e => e.isAppOfArity ``ite 5).isSome then throwError "the goal has an if-then-else"

/-- Decide a closed fact about `pc` (`pc = exit`, `pc ≠ cut`, …). A `pc` that came from a register
(the target of `jr`/`jalr`, a link written by `jal`) is a read of the abstract register function,
whose value is closed but whose term mentions the inputs: it is evaluated first
(`equiv_regs_simp`). -/
macro "equiv_decide_pc" : tactic => `(tactic| first
  | (dsimp only; decide)
  | (equiv_no_ite; equiv_regs_simp; done)
  | (equiv_no_ite; equiv_regs_simp; decide))

/-- One step of the symbolic execution (see `equiv_run`). A goal put aside (`Later`) is left alone. -/
macro "equiv_step" : tactic => `(tactic|
  (equiv_not_later
   first
    | (equiv_is_ends
       refine Equiv.Ends.exit ?pc ?_
       case pc => equiv_decide_pc
       try equiv_whnf
       try dsimp only)
    | (equiv_is_ends
       refine Equiv.Ends.step ?pc ?_
       case pc => equiv_decide_pc
       equiv_whnf
       try dsimp only)
    | (equiv_is_seg
       refine Equiv.Seg.exit ?pc ?_
       case pc => equiv_decide_pc
       try equiv_whnf
       try dsimp only)
    | (equiv_is_seg
       refine Equiv.Seg.cut ?ne ?pc ?pb ?_
       case ne => equiv_decide_pc
       case pc => equiv_decide_pc
       case pb => rfl
       try dsimp only)
    | (equiv_is_seg
       refine Equiv.Seg.step ?pc ?_
       case pc => equiv_decide_pc
       equiv_whnf
       try dsimp only)
    | (simp only [Equiv.memOp]
       try equiv_regs_simp
       equiv_whnf
       try dsimp only)
    | (equiv_split <;> (try equiv_whnf) <;> (try dsimp only))))

/-- The worklist of `equiv_run`, with the step tactic `step`. -/
def runWith (step : TSyntax `tactic) : TacticM Unit := do
  let mut pending := (← getGoals)
  let mut finished : Array MVarId := #[]
  for _ in [0:20000] do
    match pending with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then
        pending := rest
      else
        setGoals [g]
        let saved ← saveState
        let ok ← tryCatchRuntimeEx (do evalTactic step; pure true)
          (fun _ => do saved.restore; pure false)
        if ok then
          pending := (← getGoals) ++ rest
        else
          finished := finished.push g
          pending := rest
  setGoals (finished.toList ++ pending)

/-- Symbolically execute: apply `equiv_step` to every goal until no goal makes progress. An
iterative worklist (not `repeat'`), so that long runs do not exhaust the recursion depth; at most
`20000` steps (a loop whose trip count depends on a symbolic input would otherwise unroll
without end: use `equiv_prove_enum` or `equiv_prove_loop`). -/
elab "equiv_run" : tactic => do runWith (← `(tactic| equiv_step))

/-- `equiv_run` for a run on concrete values (`equiv_refute`): after each step the register reads
are evaluated (`equiv_regs_simp`), so that the terms of a long run (a loop) stay small. -/
elab "equiv_run_concrete" : tactic => do
  runWith (← `(tactic| (equiv_step; try equiv_regs_simp)))

/-- The simp set that turns the outcomes of the abstract runs into equations over the input values:
the outcome constructors, the register writes `wr`, the start register file, register numbers,
immediates. -/
macro "equiv_simp" : tactic => `(tactic|
  simp_all only [Equiv.AEnd.observe, List.map_cons, List.map_nil, Outcome.exit.injEq,
    Outcome.exception.injEq, List.cons.injEq, and_true, true_and, reduceCtorEq, Equiv.InputType.admits,
    decide_eq_true_eq, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, Nat.reduceMul, Nat.reduceLT,
    decide_true, decide_false, Option.some.injEq, Equiv.aReadByte, Equiv.aReadHalf, Equiv.aReadWord, Equiv.aBytePA,
    Equiv.aHalfPA, Equiv.aWordPA, Equiv.aTrans, Equiv.aPut, Equiv.aWriteByte, Equiv.aWriteHalf,
    Equiv.aWriteWord, _root_.fixedMappingPA, _root_.isUseg, _root_.profile, join4_byteOfValue,
    Option.map_some, Option.map_none, Equiv.regionBytes, Equiv.memOf, BitVec.ofNat_eq_ofNat,
    List.flatMap_nil, List.flatMap_cons, List.range_succ, List.range_zero, List.map_append,
    List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil,
    BitVec.or_zero, BitVec.zero_or, ← BitVec.neg_eq_not_add, ite_eq_right_iff, ite_eq_left_iff,
    imp_false, Equiv.wr, Equiv.zeroR, Equiv.EquivSpec.withInputs, _root_.regIdx, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Fin.reduceOfNat, Fin.reduceEq, Fin.isValue, ↓reduceIte,
    Fin.ofNat_zero, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and,
    false_and, List.any_cons, List.any_nil, Fin.reduceBEq, Bool.or_self, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, BEq.rfl, beq_iff_eq, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
    _root_.signExt16, _root_.zeroExt16, BitVec.reduceSignExtend, BitVec.reduceHShiftLeft,
    BitVec.reduceExtractLsb', BitVec.reduceExtractLsb, BitVec.reduceSetWidth, BitVec.reduceEq,
    BitVec.reduceBEq, BitVec.reduceToNat, BitVec.reduceSShiftRight, BitVec.reduceZeroExtend, BitVec.extractLsb_ofNat, BitVec.reduceOr,
    BitVec.reduceAnd, Equiv.Reg.zero, Equiv.Reg.at, Equiv.Reg.v0, Equiv.Reg.v1, Equiv.Reg.a0,
    Equiv.Reg.a1, Equiv.Reg.a2, Equiv.Reg.a3, Equiv.Reg.t0, Equiv.Reg.t1, Equiv.Reg.t2, Equiv.Reg.t3,
    Equiv.Reg.t4, Equiv.Reg.t5, Equiv.Reg.t6, Equiv.Reg.t7, Equiv.Reg.s0, Equiv.Reg.s1, Equiv.Reg.s2,
    Equiv.Reg.s3, Equiv.Reg.s4, Equiv.Reg.s5, Equiv.Reg.s6, Equiv.Reg.s7, Equiv.Reg.t8, Equiv.Reg.t9,
    Equiv.Reg.k0, Equiv.Reg.k1, Equiv.Reg.gp, Equiv.Reg.sp, Equiv.Reg.fp, Equiv.Reg.ra,
    Equiv.inputOf, List.lookup, Option.getD_some, Nat.reduceSub, Nat.reduceShiftRight, BitVec.reduceOfNat, Nat.reduceAdd])

/-- **The arithmetic phase**: signed comparisons as `toNat` facts, the sign mask `x >>s 31` as a case
split, `and`/`or`/`xor` with 0 and all ones simplified, then `bv_omega` (`ArithNorm.lean`). Fails
(and changes nothing) if the goal is not closed. -/
macro "equiv_arith" : tactic => `(tactic| (
  try simp only [Equiv.ArithNorm.asSigned_nonneg_iff, Equiv.ArithNorm.asSigned_neg_iff,
    Equiv.ArithNorm.asSigned_lt_iff, Equiv.ArithNorm.asSigned_le_iff, Equiv.ArithNorm.sshiftRight_31,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.zero_add] at *
  repeat' split
  all_goals (try simp only [Equiv.ArithNorm.and_zero, Equiv.ArithNorm.zero_and,
    Equiv.ArithNorm.and_ones, Equiv.ArithNorm.ones_and, Equiv.ArithNorm.or_zero,
    Equiv.ArithNorm.zero_or, Equiv.ArithNorm.or_ones, Equiv.ArithNorm.ones_or,
    Equiv.ArithNorm.xor_zero, Equiv.ArithNorm.zero_xor, Equiv.ArithNorm.xor_ones,
    Equiv.ArithNorm.ones_xor, Equiv.ArithNorm.xor_xor_cancel, Equiv.ArithNorm.xor_xor_cancel',
    BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero] at *)
  all_goals bv_omega))

/-- **The ring phase**: `grind` (Lean core), whose commutative-ring solver works modulo `2^32` on
`BitVec 32` (products of inputs and registers, as loop invariants have them: `t9 = a0 * (a1 - t0)`),
together with its linear arithmetic on `toNat`. Fails (and changes nothing) if the goal is not
closed. -/
macro "equiv_ring" : tactic => `(tactic| grind)

/-- The ring phase after turning signed comparisons into `toNat` facts (`ArithNorm`). -/
macro "equiv_signed_ring" : tactic => `(tactic| (
  simp only [_root_.asSigned, Equiv.InputType.admits, decide_eq_true_eq,
    BitVec.toInt_eq_toNat_cond] at *
  grind))

/-- Close a goal about signed overflow / signed comparisons through `toInt` and `omega`. -/
macro "equiv_int" : tactic => `(tactic| (
  simp only [_root_.addOverflows, _root_.subOverflows, _root_.asSigned, decide_eq_true_eq,
    decide_eq_false_iff_not, BitVec.toInt_add, BitVec.toInt_sub, Int.bmod_def] at *
  have := BitVec.toInt_lt (x := (0 : BitVec 32))
  omega))

/-- Evaluate the closed address arithmetic of the input-memory facts (`MemOK`): each becomes
`M pa = byte`, a rewrite rule for the symbolic runs. -/
macro "equiv_mem_simp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [Equiv.aReadByte, Equiv.aBytePA, Equiv.aTrans, _root_.fixedMappingPA, _root_.isUseg,
    _root_.profile, Option.map_some, Option.map_none, Option.some.injEq, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
    BitVec.reduceAdd, BitVec.reduceToNat, BitVec.reduceAnd, BitVec.reduceOfNat, decide_true,
    decide_false, Bool.false_eq_true, BitVec.ofNat_eq_ofNat, BitVec.add_zero] $(loc)?)

/-- Introduce the input (`x`, `xm`), the other registers, the memories, modes and `ERL` bits, and
the facts about them (`Admissible`, `MemOK`): when memory is declared, Kernel Mode with `ERL = 0` is
substituted and the input words' bytes become rewrite rules. -/
macro "equiv_intro" : tactic => `(tactic| (
  intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
  simp only [Equiv.EquivSpec.Admissible, Equiv.EquivSpec.MemOK, Equiv.EquivSpec.usesMemory,
    Equiv.EquivSpec.memWords, List.forall_mem_cons, List.not_mem_nil, List.isEmpty,
    List.flatMap_cons, List.flatMap_nil, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.map_append,
    false_implies, implies_true, and_true, true_and, Bool.not_true, Bool.not_false, Bool.or_false,
    Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, forall_const,
    Equiv.EquivSpec.AbsAgree, Equiv.EquivSpec.AbsAgreeL, Equiv.EquivSpec.start] at hx hmA hmB ⊢
  try (obtain ⟨⟨hkA, heA⟩, hmA⟩ := hmA; subst hkA heA)
  try (obtain ⟨⟨hkB, heB⟩, hmB⟩ := hmB; subst hkB heB)
  try equiv_mem_simp at hmA hmB))

/-- **Prove `spec.Holds`**: unfold the spec, reduce to the abstract runs (`holds_of_ends`), run both
programs symbolically, and close the outcome equations with `simp`/`bv_omega`. Goals that remain are
facts about the input values `x r`. -/
macro "equiv_prove" : tactic => `(tactic| (
  equiv_unfold_spec
  apply Equiv.EquivSpec.holds_of_ends _ (by decide) (by decide)
  equiv_intro
  equiv_run
  all_goals (try equiv_simp)
  all_goals (try bv_omega)
  all_goals (try equiv_int)
  all_goals (try equiv_arith)
  all_goals (try equiv_ring)))

/-- **Prove `spec.Refuted` from a concrete input** `l` (a list of (register, value) pairs; every
other register 0): reduce to the abstract runs from those register values (`refuted_of_ends`), run
both programs (everything is concrete, so the run is evaluation), and show the outcomes differ. -/
syntax "equiv_refute " term (" mem " term)? : tactic

macro_rules
  | `(tactic| equiv_refute $l) => `(tactic| equiv_refute $l mem [])
  | `(tactic| equiv_refute $l mem $m) => `(tactic| (
    equiv_unfold_spec
    apply Equiv.EquivSpec.refuted_of_ends _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (Equiv.inputOf $l) (Equiv.memOf $m) (by decide) (by decide)
    intro MA MB hmA hmB
    simp only [Equiv.EquivSpec.MemOK, Equiv.EquivSpec.usesMemory, Equiv.EquivSpec.memWords,
      List.forall_mem_cons, List.not_mem_nil, List.isEmpty, List.flatMap_cons, List.flatMap_nil,
      List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.append_nil, List.map_append, false_implies, implies_true, and_true,
      true_and, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.or_true,
      Bool.true_or, forall_const, Equiv.EquivSpec.AbsDiffer, Equiv.EquivSpec.start] at hmA hmB ⊢
    try equiv_mem_simp at hmA hmB
    equiv_run_concrete
    all_goals equiv_simp
    all_goals decide))

/-- **Prove `spec.Holds` when program A has a loop** (tier 3): `head` is the address of A's loop head,
`inv x R` the invariant on A's register values `R` at the head for the input `x`, `measure x R` a
natural number that every iteration decreases. The tactic runs A to the head (`Ends.ofSeg`), applies
the loop rule (`Ends.loop`), runs the body symbolically — on leaving the loop it goes on to the exit
and then runs program B — and simplifies. What remains are the arithmetic obligations: the invariant
at entry, the invariant and the decrease after one iteration, and the outcome equality at the exit
(given the invariant and the exit condition). -/
syntax "equiv_prove_loop" "(" &"head" " := " term ")" "(" &"inv" " := " term ")"
  "(" &"measure" " := " term ")" : tactic

macro_rules
  | `(tactic| equiv_prove_loop (head := $h) (inv := $J) (measure := $m)) => `(tactic| (
    equiv_unfold_spec
    apply Equiv.EquivSpec.holds_of_ends _ (by decide) (by decide)
    intro x xm hx RA RB MA MB kA eA kB eB hmA hmB
    simp only [Equiv.EquivSpec.Admissible, Equiv.EquivSpec.MemOK, Equiv.EquivSpec.usesMemory,
      Equiv.EquivSpec.memWords, List.forall_mem_cons, List.not_mem_nil, List.isEmpty,
      List.flatMap_cons, List.flatMap_nil, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.map_append,
      false_implies, implies_true, and_true, true_and, Bool.not_true, Bool.not_false, Bool.or_false,
      Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, forall_const,
      Equiv.EquivSpec.AbsAgree, Equiv.EquivSpec.start] at hx hmA hmB ⊢
    try (obtain ⟨⟨hkA, heA⟩, hmA⟩ := hmA; subst hkA heA)
    try (obtain ⟨⟨hkB, heB⟩, hmB⟩ := hmB; subst hkB heB)
    refine Equiv.Ends.ofSeg (cut := $h)
      (Q := fun a => a.regs 0 = 0#32 ∧ $J x a.regs) ?loop ?entry
    case' loop =>
      rintro a hpc hpb ⟨h0, hJ⟩
      refine Equiv.Ends.loop $h ($J x) ($m x) (by decide) ?_ a hpc hpb h0 hJ
      intro R M km erl hJ
      equiv_whnf
      equiv_run
    case' entry => equiv_run
    all_goals (try equiv_simp)
    all_goals (try bv_omega)
    all_goals (try equiv_arith)
    all_goals (try equiv_ring)))

/-- **Prove `spec.Holds` by enumerating one input** (tier 2): the input `r` is declared
`.unsigned lo hi` in the spec; the claim is split into one claim per value, each proved by symbolic
execution with that value (a loop bounded by it is unrolled). Practical for ranges of a few dozen
values. -/
syntax "equiv_prove_enum " term:max term:max term:max : tactic

macro_rules
  | `(tactic| equiv_prove_enum $r $lo $hi) => `(tactic| (
    equiv_unfold_spec
    apply Equiv.EquivSpec.holds_of_enum _ (by decide) (by decide) $r $lo $hi (by decide)
    simp only [List.range', List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Nat.reduceAdd, Nat.reduceSub]
    and_intros
    all_goals (
      equiv_intro
      equiv_run)
    all_goals (try equiv_simp)
    all_goals (try bv_omega)
    all_goals (try equiv_arith)
    all_goals (try equiv_ring)))

end Equiv

namespace Equiv

/-- A loop of one program for `equiv_prove_loops`: its head (the address the loop rule cuts at), the
invariant `fun x R => …` on the input `x` and the register values `R` at the head, and the measure
`fun x R => …` (a natural number every iteration decreases). -/
syntax equivLoopSpec := "(" &"head" " := " term ")" "(" &"inv" " := " term ")"
  "(" &"measure" " := " term ")"

/-- **Prove `spec.Holds` when A, B or both have a loop**: `equiv_prove_loops loopA (head := …)
(inv := …) (measure := …) loopB (…)`, either part optional (a program without one is run by plain
symbolic execution, which unrolls a loop with a constant trip count). A's run comes first (with its
loop rule, `Ends.ofLoop`); B's run is put aside (`Later`, `holds_of_ends_later`) and taken up at each
end of A's, with B's loop rule. What remains, closed by the arithmetic phases (`bv_omega`,
`equiv_arith`, `equiv_ring`) or left open: each invariant at entry and after one iteration, each
measure decreasing, and the outcome equality at the two exits. -/
syntax "equiv_prove_loops" (&" loopA " equivLoopSpec)? (&" loopB " equivLoopSpec)? : tactic

open _root_.Lean in
/-- The run of one program: with its loop rule when a loop is given, else plain `equiv_run`. -/
def loopPhase (x : Ident) : Option (TSyntax ``equivLoopSpec) → MacroM (TSyntax `tactic)
  | none => `(tactic| equiv_run)
  | some l => match l with
    | `(equivLoopSpec| (head := $h) (inv := $J) (measure := $m)) => `(tactic| (
        refine Equiv.Ends.ofLoop $h ($J $x) ($m $x) (by decide) ?_ ?_
        intro R M km erl hJ
        equiv_whnf
        equiv_run))
    | _ => Macro.throwUnsupported

macro_rules
  | `(tactic| equiv_prove_loops $[loopA $a]? $[loopB $b]?) => do
    let x := Lean.mkIdent `x
    let phaseA ← loopPhase x a
    let phaseB ← loopPhase x b
    `(tactic| (
      equiv_unfold_spec
      apply Equiv.EquivSpec.holds_of_ends_later _ (by decide) (by decide)
      intro $x:ident xm hx RA RB MA MB kA eA kB eB hmA hmB
      simp only [Equiv.EquivSpec.Admissible, Equiv.EquivSpec.MemOK, Equiv.EquivSpec.usesMemory,
        Equiv.EquivSpec.memWords, List.forall_mem_cons, List.not_mem_nil, List.isEmpty,
        List.flatMap_cons, List.flatMap_nil, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.map_append,
        false_implies, implies_true, and_true, true_and, Bool.not_true, Bool.not_false, Bool.or_false,
        Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, forall_const,
        Equiv.EquivSpec.AbsAgreeL, Equiv.EquivSpec.start] at hx hmA hmB ⊢
      try (obtain ⟨⟨hkA, heA⟩, hmA⟩ := hmA; subst hkA heA)
      try (obtain ⟨⟨hkB, heB⟩, hmB⟩ := hmB; subst hkB heB)
      try equiv_mem_simp at hmA hmB
      $phaseA
      all_goals (try (equiv_is_later; refine Equiv.Later.intro ?_; $phaseB))
      all_goals (try equiv_simp)
      all_goals (try and_intros)
      all_goals (try equiv_ring)
      all_goals (try equiv_signed_ring)))

end Equiv
