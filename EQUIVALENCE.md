# Program equivalence on the MIPS32 Release 6 semantics

`Semantics/Equiv/` and the `EquivCheck` executable answer one question about two MIPS programs, A and B: **for
every admissible input, do they behave the same?** The answer is a report with four separate levels. The highest
level is a Lean theorem checked by the kernel.

The semantics underneath is the project's `step`, which is proved to refine the transcription of the MIPS32
Release 6 manuals (`step_eq_manual`, see `OVERVIEW.md`). A proof here therefore means the programs agree under the
architecture as the model formalises it, not just under one emulator.

## The question, as a definition

A check is an `EquivSpec` (`Semantics/Equiv/Spec.lean`):

| Field | Meaning |
|---|---|
| `progA`, `progB` | the two programs, as assembly text, assembled by the project assembler (`asm!`, `Source.lean`) |
| `inputs` | input registers, each with a type: `any`, `signed lo hi`, `unsigned lo hi`, `nonzero` |
| `outputs` | output registers, compared when the programs exit |
| `memIn` | input memory: typed words at fixed addresses |
| `memOut` | output memory: bytes at fixed addresses, compared when the programs exit |
| `fuel` | the bound on the tactics' symbolic execution, in instructions (`EquivCheck --fuel` bounds its test runs) |

`spec.Holds`, unfolded: for every admissible input (registers and input memory), and for all machine states `sA`, `sB`
in which A and B are **loaded** and hold that input, both runs **finish**, with the **same outcome**. The three terms
mean:
- **loaded** (`Loaded`, `Basic.lean`): the program's words are in memory and are what a fetch returns; `pc` is at the
  first word; the program is not in a delay slot; `Status.EXL = 0`; no interrupt can be taken; it is not in standby.
  With memory regions, it also runs in Kernel Mode with `ERL = 0`.
- **finish** (`Finishes`): running `step` reaches the program's last instruction, or an instruction before it takes
  an exception. `Holds` therefore implies that both programs terminate.
- **same outcome** (`observe`): either both exit normally with equal output registers and equal output bytes, or
  both take an exception with the same `Cause.ExcCode`, for example Integer Overflow or Address Error.

Exceptions are part of the comparison, not assumed away. A trapping `add` against a wrapping `addu` is a
difference: `EquivCheck` reports `A: exception ExcCode 12`, `B: exit … 0x80000000`.

Two side theorems:
- `Loaded.exists` (`Loader.lean`): the precondition is satisfiable for every register and memory input, so `Holds`
  is never vacuous.
- `Refuted.not_holds` (`Spec.lean`): a refutation really excludes equivalence, because `Finishes` is deterministic.

`spec.Refuted`: there is one admissible input whose runs both finish with different outcomes.

## How a proof goes

- **The symbolic executor.** `astep` (`Basic.lean`, memory in `Mem.lean`) is an abstract machine over the `pc`, the
  pending branch, a register function and physical memory. Its one soundness theorem, `Ends.sound`, says that if the
  abstract run ends in `e`, then `step` finishes in a state whose outcome is the one `e` describes. A store into the
  program's own words is refused (`storeSafe`), not assumed impossible.
- **The tactics** (`Tactic.lean`):
  - `equiv_prove` evaluates both programs symbolically and compares the results. It handles straight-line code,
    forward branches and delay slots.
  - `equiv_refute [(reg, value)] mem […]` proves `Refuted` from one concrete input, by kernel evaluation.
  - `equiv_prove_enum r lo hi` proves an input with a small declared range by checking every value.
  - `equiv_prove_loop` handles one loop, given a user invariant and measure. It rests on the generic small-step rules
    `run_invariant` and `run_invariant₂` (the second is relational, over the pair of states) in `Loop.lean`.
- **The arithmetic phase** `equiv_arith` (`ArithNorm.lean`) turns signed comparisons and sign masks (`x >>s 31`)
  into case splits on `toNat` facts, then calls `bv_omega`. A goal that is still open is shown to the user. It is
  never hidden.

## The executable: `EquivCheck`

```sh
lake exe EquivCheck A.asm B.asm --in a0:i32 --in a1:u32[0,100] --out t9 --prove --json report.json
lake exe EquivCheck A.asm B.asm --mem-in 0x10010000:4 --mem-out 0x10010020:16 --prove
```

The report's levels each state their scope, and none implies another:

| Level | What it means |
|---|---|
| **Tested** | the edge values of the declared input types; every difference is listed with its input and both outcomes |
| **Statistical** | uniform random inputs under the declared types (other registers random), with N and the seed |
| **Rule coverage** | the instruction kinds each program executed |
| **Proved** | the Lean file it writes (`equiv_prove`, or `equiv_refute` on the first difference), checked with `lake env lean` under `--prove`, and its `#print axioms`. The result is proved, refuted, or open goals (printed, and in the JSON as `proved.open_goals`, with a marked place in the file to close them) |

Exit code: 0 no difference found, 1 a difference found, 2 usage or assembly error.

## The proved examples (`Semantics/Equiv/Examples.lean`, programs in `tests/equiv/`)

| Theorem | Pair | Result |
|---|---|---|
| `mul_pow2_equiv`, `mul_const5_equiv` | `mul` vs shift / shift-and-add | equivalent, all inputs |
| `sub_twos_complement_equiv` | `subu` vs `nor`+`addiu`+`addu` | equivalent, all inputs |
| `div_pow2_correct_equiv`, `mod_pow2_correct_equiv` | `div`/`mod` by 4 vs a bias-corrected shift; the trapping `sub` is proved not to overflow | equivalent, all inputs |
| `div_pow2_buggy_refuted`, `mod_pow2_buggy_refuted` | `div`/`mod` by 4 vs a raw `sra`/`andi` | refuted at `$a0 = -1` |
| `abs_equiv`, `max_equiv`, `sign_equiv` | branch vs branchless idiom | equivalent, all inputs (plain `equiv_prove`) |
| `mul_loop_equiv` | repeated-addition loop vs `mul` | equivalent for all `$a0`, `$a1` (loop invariant) |
| `mul_loop_small_equiv` | the same pair, `$a1 ∈ [0,5]` | equivalent (enumeration) |
| `sum4_equiv`, `memcpy4_equiv` | loop vs unrolled, over memory | equivalent, all memory contents |
| `memcpy4_offbyone_refuted` | a copy that misses the last word | refuted: source 1,2,3,4, byte 12 differs (4 vs 0) |
| `load_misaligned_refuted` | aligned vs misaligned `lw` | refuted: one exits, the other takes Address Error (Release 6 profile pin, MD00086 Vol II-A Rev 6.06, LW, p.235) |

`EquivHarness` (gate step 6) runs the same pairs as tests and checks that each `tests/equiv` file is byte-identical
to the text embedded in `Examples.lean`, so the proved program and the tested file cannot drift apart.

## Limits

- **Instructions the executor knows:** the integer ALU, `add`/`sub` with their trap, loads and stores, the delay-slot
  branches and `j`, `syscall` and `break`. Not supported: the FPU, compact branches, `jal`/`jr` (no calls),
  LL/SC.
- **Memory addresses** must be concrete when a load or store executes; a pointer passed in an input register is not
  handled.
- **Loops:** one loop, in program A, with an invariant over registers only; no invariant inference. A declared small
  input range (`equiv_prove_enum`) avoids the invariant.
- **The outcome compares** output registers, output memory and the exception code. It does not compare EPC, other
  registers, or memory outside `memOut`.
- **Not trusted surface:** these theorems are not in `Statements.lean` or the comparator; `lake check` replays them
  like every other proof.
