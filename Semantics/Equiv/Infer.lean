import Semantics.Equiv.Check

/-!
# Equiv.Infer — loop invariants guessed from concrete runs (untrusted; the kernel checks)

`EquivCheck --prove` needs, for a program with a loop whose trip count depends on the input, a loop
invariant and a measure (`equiv_prove_loops`). This file guesses them **without a human and without
an LLM**, from runs of the model's own `step`; nothing here is trusted: the guess is written into the
Lean proof file and only the kernel's check of that file counts.

1. **The loop** (`loopOf`): the target of the program's backward branch or jump is the loop head (one
   loop per program; the registers its conditional branches and `slt*` compare are the *guards*).
2. **Constant trip count** (`tripCount`): if every sampled run passes the head the same number of
   times, plain symbolic execution unrolls the loop and no invariant is needed.
3. **Samples**: the register file at the first `K` arrivals at the head (outside a delay slot), from
   random admissible inputs, the other registers random.
4. **Fitting** (`fitAff`, `fitRegs`): every register `r` whose head values are affine in the
   iteration count `k`, `R r = α r + β r * k` (mod 2^32), with `α r` and `β r` affine forms in the
   input registers (fitted by perturbing one input at a time, then validated on every sample).
5. **Candidates** (`candidates`): a *counter* `c` (constant step, ±1 preferred); for every other
   fitted register `R r = α r + β r * (R c - α c)` (`k` eliminated through the counter; the
   multiplied form `β c * (R r - α r) = β r * (R c - α c)` when the step is not ±1); `R r = α r` for
   the registers the loop does not change; unsigned order facts between the counter and the guards;
   a measure `(R p - R q).toNat` over the guards that decreases on every sampled iteration (with its
   residue modulo the step when the step is not 1).
6. **Houdini** (`houdini`): candidates are tested for inductiveness on random states satisfying all of
   them (the counter at a random `k`, every other register random): one iteration is run with `step`
   from the head, and a candidate that fails afterwards is dropped; repeated until nothing changes.
   `EquivCheck` then lets Lean check the result and, if goals stay open, retries with one candidate
   less (`Cli.lean`).
-/

namespace Equiv.Infer

open Equiv.Check

/-! ## Register files -/

/-- A register file (32 values). -/
abbrev Regs := Array W32

def Regs.get (R : Regs) (r : Reg) : W32 := R.getD r.val 0#32
def Regs.fn (R : Regs) : Reg → W32 := fun j => if j = 0 then 0#32 else R.get j
def Regs.ofFn (f : Reg → W32) : Regs := (List.finRange 32).toArray.map fun j => if j = 0 then 0#32 else f j
def snap (s : State) : Regs := (List.finRange 32).toArray.map (readReg s)

/-! ## The loop -/

/-- A loop: its head (the target of the backward branch), the backward branch, and the registers its
conditional branches and `slt*` compare. -/
structure LoopInfo where
  head : W32
  back : W32
  guards : List Reg

/-- The target of a delay-slot branch or `j` at `pc`. -/
def branchTarget (pc : W32) : Instruction → Option W32
  | .beq _ _ off | .bne _ _ off | .blez _ off | .bgtz _ off | .bltz _ off | .bgez _ off =>
    some (pc + 4#32 + (signExt16 off <<< 2))
  | .j t => some (((pc + 4#32) &&& 0xf0000000#32) ||| ((t &&& 0x3FFFFFF#32) <<< 2))
  -- the Release 6 compact branches (no delay slot), as in `ctlOp`
  | .bc off => some (pc + 4#32 + (signExt26 off <<< 2))
  | .beqc _ _ off | .bnec _ _ off | .bltc _ _ off | .bgec _ _ off | .bltuc _ _ off | .bgeuc _ _ off
  | .blezc _ off | .bgezc _ off | .bgtzc _ off | .bltzc _ off =>
    some (pc + 4#32 + (signExt16 off <<< 2))
  | .beqzc _ off | .bnezc _ off => some (pc + 4#32 + (signExt21 off <<< 2))
  | _ => none

/-- The registers an instruction compares (a conditional branch, `slt*`). -/
def guardRegsOf : Instruction → List Reg
  | .beq rs rt _ | .bne rs rt _ | .slt rs rt _ | .sltu rs rt _ => [regIdx rs, regIdx rt]
  | .blez rs _ | .bgtz rs _ | .bltz rs _ | .bgez rs _ | .slti rs _ _ | .sltiu rs _ _ => [regIdx rs]
  | .beqc rs rt _ | .bnec rs rt _ | .bltc rs rt _ | .bgec rs rt _ | .bltuc rs rt _ | .bgeuc rs rt _ =>
    [regIdx rs, regIdx rt]
  | .blezc rt _ | .bgezc rt _ | .bgtzc rt _ | .bltzc rt _ => [regIdx rt]
  | .beqzc rs _ | .bnezc rs _ => [regIdx rs]
  | _ => []

/-- The loops of a program: one per distinct head (the target `t ≤ pc` of a branch or jump at `pc`). -/
def loopsOf (c : Code) : List LoopInfo := Id.run do
  let mut res : List LoopInfo := []
  for k in List.range c.instrs.length do
    let pc := c.addr k
    let some i := c.instrs[k]? | continue
    let some t := branchTarget pc i | continue
    unless t.toNat ≤ pc.toNat && (c.index t).isSome do continue
    let lo := ((t - c.base).toNat / 4)
    let body := (c.instrs.drop lo).take (k + 2 - lo)
    let gs := (body.flatMap guardRegsOf).filter (· != 0) |>.eraseDups
    match res.find? (·.head == t) with
    | some _ => res := res.map fun l => if l.head == t then
        { l with back := pc, guards := (l.guards ++ gs).eraseDups } else l
    | none => res := res ++ [{ head := t, back := pc, guards := gs }]
  return res

/-! ## Runs -/

/-- Run from `s` (fuel steps at most), recording the register file at each arrival at `head` outside
a delay slot, until `maxV` arrivals, the exit or an exception. `true`: the run ended. -/
def visits (c : Code) (head : W32) (maxV : Nat) : Nat → State → Array Regs → Array Regs × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, s, acc =>
    if s.pc = c.exit then (acc, true) else
    let acc := if s.pc = head && s.pendingBranch.isNone then acc.push (snap s) else acc
    if acc.size ≥ maxV then (acc, false) else
    let s' := step s
    if s'.cp0Status &&& statusExlMask ≠ 0#32 then (acc, true) else visits c head maxV fuel s' acc

/-- One iteration from a state at the head: the register file at the next arrival there, if the run
comes back (not at the exit, no exception, within the fuel). -/
def oneIteration (c : Code) (head : W32) : Nat → State → Option Regs
  | 0, _ => none
  | fuel + 1, s =>
    let s' := step s
    if s'.cp0Status &&& statusExlMask ≠ 0#32 then none
    else if s'.pc = c.exit then none
    else if s'.pc = head && s'.pendingBranch.isNone then some (snap s')
    else oneIteration c head fuel s'

/-- A concrete input: the whole register file (input registers and the others) and the input memory
words. -/
structure Point where
  X : Regs
  mem : List (W32 × W32)

/-- A sample: a point and the register files at the head. -/
structure Sample where
  pt : Point
  vs : Array Regs

def Point.start (spec : EquivSpec) (c : Code) (p : Point) : State :=
  startState spec c p.X.fn (memOf p.mem)

def sampleOf (spec : EquivSpec) (c : Code) (head : W32) (k : Nat) (p : Point) : Sample :=
  ⟨p, (visits c head k spec.fuel (p.start spec c) #[]).1⟩

/-- `n` random points (admissible inputs, the other registers and the memory random). -/
def randomPoints (spec : EquivSpec) (n : Nat) (seed : UInt64) : List Point :=
  let (ins, oth) := randomInputs spec.inputs spec.memWords n seed
  (ins.zip oth).map fun ((inp, mem), o) => ⟨Regs.ofFn (assign inp o), mem⟩

/-! ## Affine forms in the inputs -/

/-- `c0 + Σ c * x r` (mod 2^32) over input registers `r`. -/
structure Aff where
  c0 : W32
  cs : List (Reg × W32)
  deriving BEq

def Aff.eval (a : Aff) (X : Regs) : W32 := a.cs.foldl (fun acc (r, c) => acc + c * X.get r) a.c0
def Aff.isConst (a : Aff) : Bool := a.cs.isEmpty
def Aff.isZero (a : Aff) : Bool := a.cs.isEmpty && a.c0 == 0#32
def Aff.usesX (a : Aff) : Bool := !a.cs.isEmpty

/-- A word as a Lean literal. -/
def lit (w : W32) : String := if w.toNat < 65536 then s!"{w.toNat}#32" else s!"0x{w.toHex}#32"

/-- The Lean text of an affine form (negative coefficients as subtractions); `paren`: wrapped in
parentheses when it has more than one term. -/
def Aff.lean (a : Aff) (paren : Bool := false) : String :=
  let term (c : W32) (t : String) : Bool × String :=
    let neg := c.toNat ≥ 2147483648
    let m := if neg then 0#32 - c else c
    (neg, if t.isEmpty then lit m else if m == 1#32 then t else s!"{lit m} * {t}")
  let pieces := (if a.c0 == 0#32 then [] else [term a.c0 ""]) ++
    a.cs.map fun (r, c) => term c s!"x {r.val}"
  match pieces with
  | [] => "0#32"
  | (n0, t0) :: rest =>
    let first := if n0 then s!"0#32 - {t0}" else t0
    let s := rest.foldl (fun acc (n, t) => acc ++ (if n then " - " else " + ") ++ t) first
    if paren && (pieces.length > 1 || n0) then s!"({s})" else s

/-- Fit `f` as an affine form in the inputs `ins`: `f` at the base point and at the base point with
one input increased by 1 (`perts`, in the order of `ins`). -/
def fitAff (ins : List Reg) (f : Sample → Option W32) (base : Sample) (perts : List Sample) :
    Option Aff := do
  let v0 ← f base
  let cs ← (ins.zip perts).mapM fun (r, s) => do pure (r, (← f s) - v0)
  let cs := cs.filter (·.2 != 0#32)
  pure ⟨v0 - cs.foldl (fun acc (r, c) => acc + c * base.pt.X.get r) 0#32, cs⟩

/-! ## Candidates -/

/-- A candidate conjunct of the invariant: its Lean text (over `x` and `R`) and its value on an input
register file `X` and head register file `R`. `kind` orders the retries (0 first to drop). -/
structure Fact where
  text : String
  usesX : Bool
  kind : Nat
  holds : Regs → Regs → Bool

/-- A candidate measure `(R p - R q).toNat`. -/
structure Measure where
  p : Reg
  q : Reg
  deriving BEq

def Measure.eval (m : Measure) (R : Regs) : Nat := (R.get m.p - R.get m.q).toNat
def Measure.text (m : Measure) : String :=
  if m.q = 0 then s!"(R {m.p.val}).toNat" else s!"(R {m.p.val} - R {m.q.val}).toNat"

/-- A fitted register: its value at the `k`-th arrival is `α + β * k`. -/
structure Fit where
  r : Reg
  α : Aff
  β : Aff

/-- The fitted registers: those whose head values are affine in `k` on every sample. -/
def fitRegs (ins : List Reg) (base : Sample) (perts samples : List Sample) : List Fit :=
  (List.finRange 32).filterMap fun r => do
    if r = 0 then none
    let α ← fitAff ins (fun s => s.vs[0]?.map (·.get r)) base perts
    let β ← fitAff ins (fun s => do let v1 ← s.vs[1]?; let v0 ← s.vs[0]?; pure (v1.get r - v0.get r))
      base perts
    let ok := (base :: perts ++ samples).all fun s =>
      (List.range s.vs.size).all fun k =>
        s.vs[k]!.get r == α.eval s.pt.X + β.eval s.pt.X * BitVec.ofNat 32 k
    if ok then some ⟨r, α, β⟩ else none

/-- The value of a fitted register at iteration `k`. -/
def Fit.at (f : Fit) (X : Regs) (k : W32) : W32 := f.α.eval X + f.β.eval X * k

/-- The fact relating a fitted register to the counter `c`. -/
def relFact (c f : Fit) : Fact :=
  let bc := c.β.c0
  let rc := s!"R {c.r.val}"
  let rr := s!"R {f.r.val}"
  let usesX := f.α.usesX || f.β.usesX || c.α.usesX
  let plus (a : String) (b : String) := if a == "0#32" then b else s!"{a} + {b}"
  let times (b : Aff) (t : String) := if b.isConst && b.c0 == 1#32 then t else s!"{b.lean true} * {t}"
  let dk := if c.α.isZero then rc else s!"({rc} - {c.α.lean true})"
  let kd := if c.α.isZero then s!"(0#32 - {rc})" else s!"({c.α.lean true} - {rc})"
  if bc == 1#32 then
    { text := s!"{rr} = {plus (f.α.lean) (times f.β dk)}", usesX, kind := 1,
      holds := fun X R => R.get f.r == f.α.eval X + f.β.eval X * (R.get c.r - c.α.eval X) }
  else if bc == 0#32 - 1#32 then
    { text := s!"{rr} = {plus (f.α.lean) (times f.β kd)}", usesX, kind := 1,
      holds := fun X R => R.get f.r == f.α.eval X + f.β.eval X * (c.α.eval X - R.get c.r) }
  else
    { text := s!"{lit bc} * ({rr} - {f.α.lean}) = {f.β.lean true} * {dk}", usesX, kind := 1,
      holds := fun X R => bc * (R.get f.r - f.α.eval X) == f.β.eval X * (R.get c.r - c.α.eval X) }

/-- The candidates for a loop: the facts and the measures, in order of preference. -/
def candidates (loop : LoopInfo) (fits : List Fit) (allSamples : List Sample) :
    Option (Fit × List Fact × List Measure) := do
  let steps := fits.filter fun f => f.β.isConst && !f.β.isZero
  let pref (f : Fit) : Nat :=
    (if loop.guards.contains f.r then 0 else 2) + (if f.β.c0 == 1#32 || f.β.c0 == 0#32 - 1#32 then 0 else 1)
  let c ← (steps.toArray.qsort (fun a b => pref a < pref b)).toList.head?
  let same := fits.filter (·.β.isZero) |>.map fun f =>
    { text := s!"R {f.r.val} = {f.α.lean}", usesX := f.α.usesX, kind := 2,
      holds := fun X R => R.get f.r == f.α.eval X : Fact }
  let rels := fits.filter (fun f => !f.β.isZero && f.r != c.r) |>.map (relFact c)
  let heads := allSamples.flatMap fun s => s.vs.toList.map (s.pt.X, ·)
  let order := (loop.guards.filter (· != c.r)).flatMap fun q =>
    [({ text := s!"(R {c.r.val}).toNat ≤ (R {q.val}).toNat", usesX := false, kind := 0,
        holds := fun _ R => decide ((R.get c.r).toNat ≤ (R.get q).toNat) } : Fact),
     { text := s!"(R {q.val}).toNat ≤ (R {c.r.val}).toNat", usesX := false, kind := 0,
       holds := fun _ R => decide ((R.get q).toNat ≤ (R.get c.r).toNat) }]
  let order := order.filter fun f => heads.all fun (X, R) => f.holds X R
  let regs := (c.r :: loop.guards).eraseDups ++ [0]
  let ms := regs.flatMap fun p => regs.filterMap fun q => if p == q then none else some (Measure.mk p q)
  let decreasing (m : Measure) := allSamples.all fun s =>
    (List.range (s.vs.size - 1)).all fun k => m.eval s.vs[k+1]! < m.eval s.vs[k]!
  let ms := ms.filter decreasing
  -- the residue of the measure modulo its step, when the step is a power of two above 1
  let residues := ms.filterMap fun m => do
    let s ← allSamples.find? (·.vs.size ≥ 2)
    let d := m.eval s.vs[0]! - m.eval s.vs[1]!
    if d ≤ 1 || d &&& (d - 1) != 0 then none
    let v := m.eval s.vs[0]! % d
    if heads.all (fun (_, R) => m.eval R % d == v) then
      some ({ text := s!"{m.text} % {d} = {v}", usesX := false, kind := 0,
              holds := fun _ R => m.eval R % d == v } : Fact)
    else none
  pure (c, same ++ rels ++ order ++ residues.take 1, ms)

/-! ## Houdini -/

/-- Keep the facts and measures that survive one iteration from random states satisfying all the
facts (the fitted registers at a random iteration `k`, the others random). -/
def houdini (spec : EquivSpec) (code : Code) (loop : LoopInfo) (fits : List Fit) (facts : List Fact)
    (ms : List Measure) (pts : List Point) (seed : UInt64) : List Fact × List Measure := Id.run do
  let mut facts := facts
  let mut ms := ms
  let mut s := if seed = 0 then 0x2545F4914F6CDD1D else seed
  for _round in [0:8] do
    let mut changed := false
    let mut t := 0
    for p in pts do
      t := t + 1
      s := xorshift s
      let k : W32 := if t % 2 == 0 then BitVec.ofNat 32 s.toNat else BitVec.ofNat 32 (s.toNat % 16)
      let mut R : Regs := #[]
      for j in List.finRange 32 do
        s := xorshift s
        R := R.push (match fits.find? (·.r == j) with
          | some f => f.at p.X k
          | none => if j = 0 then 0#32 else BitVec.ofNat 32 s.toNat)
      unless facts.all (·.holds p.X R) do continue
      let st := { setRegs (p.start spec code) (Regs.fn R) with pc := loop.head, pendingBranch := none }
      match oneIteration code loop.head (40 * code.words.length + 40) st with
      | none => pure ()
      | some R' =>
        let keep := facts.filter (·.holds p.X R')
        if keep.length != facts.length then facts := keep; changed := true
        let keepM := ms.filter fun m => m.eval R' < m.eval R
        if keepM.length != ms.length then ms := keepM; changed := true
    if !changed then break
  return (facts, ms)

/-! ## The plan for one program -/

/-- An inferred loop proof: the head, the invariant's conjuncts, the measure. -/
structure LoopProof where
  head : W32
  facts : List Fact
  measure : Measure

/-- The Lean text of the invariant. -/
def LoopProof.inv (lp : LoopProof) : String :=
  let x := if lp.facts.any (·.usesX) then "x" else "_"
  match lp.facts with
  | [] => s!"fun {x} _ => True"
  | fs => s!"fun {x} R => " ++ " ∧\n          ".intercalate (fs.map (·.text))

/-- The `loopA (…)`/`loopB (…)` part of `equiv_prove_loops`. -/
def LoopProof.tactic (lp : LoopProof) (which : String) : String :=
  s!"{which} (head := 0x{lp.head.toHex}#32)
      (inv := {lp.inv})
      (measure := fun _ R => {lp.measure.text})"

/-- What the proof does with one program. -/
inductive Plan where
  /-- no loop: plain symbolic execution -/
  | straight
  /-- a loop with the same trip count on every sampled input: unrolled by symbolic execution -/
  | unroll (trips : Nat)
  /-- a loop with an inferred invariant -/
  | loop (lp : LoopProof)
  /-- no plan, and why -/
  | fail (why : String)

def Plan.describe : Plan → String
  | .straight => "no loop"
  | .unroll n => s!"loop with a constant trip count ({n} arrivals at the head): unrolled"
  | .loop lp => s!"loop at 0x{lp.head.toHex}: inferred invariant ({lp.facts.length} conjuncts), measure {lp.measure.text}"
  | .fail why => why

/-- The constant number of arrivals at the head on `pts`, if it is the same on all (at most 256). -/
def tripCount (spec : EquivSpec) (c : Code) (head : W32) (pts : List Point) : Option Nat := do
  let ns ← pts.mapM fun p =>
    let (vs, ended) := visits c head 300 spec.fuel (p.start spec c) #[]
    if ended then some vs.size else none
  let n ← ns.head?
  if ns.all (· == n) && n ≤ 256 then some n else none

/-- **The plan for program `c`** (see the module docstring). -/
def analyze (spec : EquivSpec) (c : Code) (seed : UInt64) : Plan := Id.run do
  match loopsOf c with
  | [] => return .straight
  | [loop] =>
    let edgePts := (edgeInputs spec.inputs 64).flatMap fun inp => (memPatterns spec).map fun m =>
      (⟨Regs.ofFn (assign inp), m⟩ : Point)
    let pts := randomPoints spec 48 seed
    if let some n := tripCount spec c loop.head (edgePts.take 64 ++ pts.take 16) then
      return .unroll n
    let ins := spec.inputs.map Prod.fst
    let K := 8
    let samples := pts.map (sampleOf spec c loop.head K)
    let some base := samples.find? (·.vs.size ≥ 3)
      | return .fail s!"loop at 0x{loop.head.toHex}: fewer than 3 iterations on every sampled input"
    -- one input increased by 1, the rest of the point (other registers, memory) from other samples
    let others := (randomPoints spec (ins.length + 1) (seed + 77))
    let perts := (ins.zip others).map fun (r, o) =>
      sampleOf spec c loop.head K
        ⟨(Regs.ofFn fun j => if ins.contains j then base.pt.X.get j else o.X.get j).set! r.val
          (base.pt.X.get r + 1#32), o.mem⟩
    let valid := samples ++ (edgePts.take 32).map (sampleOf spec c loop.head K)
    let fits := fitRegs ins base perts valid
    match candidates loop fits (base :: perts ++ valid) with
    | none => return .fail s!"loop at 0x{loop.head.toHex}: no register steps by a constant (no counter)"
    | some (_, facts, ms) =>
      let (facts, ms) := houdini spec c loop fits facts ms (randomPoints spec 64 (seed + 99)) (seed + 5)
      match ms.head? with
      | none => return .fail s!"loop at 0x{loop.head.toHex}: no decreasing measure found"
      | some m => return .loop ⟨loop.head, facts, m⟩
  | ls => return .fail s!"{ls.length} loops (heads {ls.map fun l => s!"0x{l.head.toHex}"}): one loop per program is supported"

/-! ## Register jumps -/

/-- The register a register jump (`jalr`, `jr`, `jic`, `jialc`) takes its target from. -/
def jumpReg : Instruction → Option Reg
  | .jalr rs _ | .jalrHb rs _ => some (regIdx rs)
  | .jic rt _ | .jialc rt _ => some (regIdx rt)
  | _ => none

/-- The targets each register jump of `c` reached on the sampled inputs (pc, distinct targets). -/
def jumpTargets (spec : EquivSpec) (c : Code) (pts : List Point) : List (W32 × List W32) := Id.run do
  let jumps := (List.range c.instrs.length).filterMap fun k =>
    (c.instrs[k]?.bind jumpReg).map fun r => (c.addr k, r)
  if jumps.isEmpty then return []
  let mut seen : List (W32 × List W32) := jumps.map fun (pc, _) => (pc, [])
  for p in pts do
    let mut st := p.start spec c
    for _ in [0:spec.fuel] do
      if st.pc = c.exit then break
      if let some (_, r) := jumps.find? (·.1 == st.pc) then
        let t := readReg st r
        seen := seen.map fun (pc, ts) => if pc == st.pc && !ts.contains t then (pc, ts ++ [t]) else (pc, ts)
      let st' := step st
      if st'.cp0Status &&& statusExlMask ≠ 0#32 then break
      st := st'
  return seen

/-- A note for the report when a register jump's target depends on the input: the symbolic executor
follows a register jump only to a known address (`ctlOp`, `Basic.lean`), so the proof will be stuck
there. -/
def jumpNote (spec : EquivSpec) (c : Code) (seed : UInt64) : Option String :=
  match (jumpTargets spec c (randomPoints spec 16 seed)).filter (·.2.length > 1) with
  | [] => none
  | js => some ("register jump with an input-dependent target (not supported: the symbolic executor " ++
      "needs a known address) at " ++ ", ".intercalate (js.map fun (pc, ts) =>
        s!"0x{pc.toHex} (targets seen: {(ts.take 4).map fun t => s!"0x{t.toHex}"})"))

end Equiv.Infer
