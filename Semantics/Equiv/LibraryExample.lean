import Semantics.Equiv.Tactic
import Semantics.Equiv.Source

/-!
# Equiv.LibraryExample — using the equivalence checker from Lean, in a few lines

A downstream Lean user states an equivalence as an `EquivSpec` (two programs as assembly text, the
input registers with their admissible values, the output registers) and proves `spec.Holds` (equal
outcome for every admissible input) or `spec.Refuted` (a concrete input where the outcomes differ).
Nothing else is needed: `asm!` assembles the text when the file is elaborated, the tactics run both
programs symbolically, and the kernel checks the result against the model's `step`
(`Ends.sound`).

| Situation | Proof |
|---|---|
| no loop, or loops with a constant trip count; calls (`jal`/`jalr`/`jr`) to known addresses | `equiv_prove` |
| a counterexample is known | `equiv_refute [(reg, value), …]` (`mem [(addr, word), …]` for memory) |
| a loop whose trip count depends on the input | `equiv_prove_loops loopA (…) loopB (…)` with an invariant and a measure per loop |
| an input with a small declared unsigned range | `equiv_prove_enum r lo hi` |

The invariant does not have to be written by hand: `lake exe EquivCheck A.asm B.asm --in … --out …
--prove` infers it from concrete runs and writes the proof (see `strength_reduction_equiv` below,
whose invariants are EquivCheck's output, unedited).

**From outside Lean** (`--json FILE`): read `verdict` (`proved_equivalent`, `proved_refuted`,
`difference_found`, `no_difference_found`); for a difference, `tested.differences` /
`statistical.differences` (each `{input, A, B}`); for a proof, `proved.status`, `proved.axioms`,
`proved.method`, `proved.invariants` and, when a proof attempt failed, `proved.open_goals`. The exit
code is 0 (no difference found), 1 (a difference found) or 2 (usage or assembly error). The field
list is in `Report.json` (`Check.lean`); `schema` is its version.
-/

namespace Equiv.LibraryExample
open Equiv Equiv.Reg

/-! ## Straight-line code: `equiv_prove` -/

/-- `3 * x + y`: two additions against a shift and an addition. -/
def triplePlus : EquivSpec where
  progA := asm! "
.text
main:
    addu  $t0, $a0, $a0
    addu  $t0, $t0, $a0
    addu  $t9, $t0, $a1
    li    $v0, 10
    syscall
"
  progB := asm! "
.text
main:
    sll   $t0, $a0, 1
    addu  $t0, $t0, $a0
    addu  $t9, $t0, $a1
    li    $v0, 10
    syscall
"
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

theorem triplePlus_equiv : triplePlus.Holds := by equiv_prove

/-! ## A wrong rewrite: `equiv_refute` -/

/-- `x / 2` (signed, toward zero) against an arithmetic shift, which rounds toward minus infinity. -/
def halfWrong : EquivSpec where
  progA := asm! "
.text
main:
    addiu $t0, $zero, 2
    div   $t9, $a0, $t0
    li    $v0, 10
    syscall
"
  progB := asm! "
.text
main:
    sra   $t9, $a0, 1
    li    $v0, 10
    syscall
"
  inputs := [(a0, .any)]
  outputs := [t9]

/-- At `$a0 = -1`: `-1 / 2 = 0`, but `-1 >> 1 = -1`. -/
theorem halfWrong_refuted : halfWrong.Refuted := by equiv_refute [(a0, 0xFFFFFFFF)]

/-! ## A loop: `equiv_prove_loops`, invariant from `EquivCheck` -/

/-- `a0 + 3 * a1`: a loop adding 3, `$a1` times (`$a1` unsigned, up to 2^32 - 1 iterations), against
`mul`. -/
def addLoop : EquivSpec where
  progA := asm! ".text
main:
    addu  $t9, $a0, $zero
    addu  $t0, $a1, $zero
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $t9, 3
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"
  progB := asm! ".text
main:
    addiu $t0, $zero, 3
    mul   $t9, $a1, $t0
    addu  $t9, $t9, $a0
    li    $v0, 10
    syscall
"
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- The invariant and measure are `EquivCheck --prove`'s output, unedited (the counter `$t0` steps
by -1 from `$a1`, `$t9` by 3 from `$a0`). The ring phase closes the arithmetic. -/
theorem addLoop_equiv : addLoop.Holds := by
  equiv_prove_loops
    loopA (head := 0x00400008#32)
      (inv := fun x R => R 4 = x 4 ∧
          R 5 = x 5 ∧
          R 25 = x 4 + 3#32 * (x 5 - R 8))
      (measure := fun _ R => (R 8).toNat)

/-! ## A call: `equiv_prove` follows `jal` and `jr $ra` -/

/-- `2 * x` in a helper called with `jal` (the helper is placed before `main`'s code, and the exit is
the last word). -/
def callTwice : EquivSpec where
  progA := asm! "
.text
main:
    j     start
    sll   $zero, $zero, 0
double:
    jr    $ra
    addu  $v1, $a0, $a0
start:
    jal   double
    sll   $zero, $zero, 0
    addu  $t9, $v1, $zero
    li    $v0, 10
    syscall
"
  progB := asm! "
.text
main:
    sll   $t9, $a0, 1
    li    $v0, 10
    syscall
"
  inputs := [(a0, .any)]
  outputs := [t9]

theorem callTwice_equiv : callTwice.Holds := by equiv_prove

end Equiv.LibraryExample
