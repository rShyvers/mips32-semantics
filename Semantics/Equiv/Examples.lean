import Semantics.Equiv.Tactic
import Semantics.Equiv.Source
import Semantics.Equiv.Arith

/-!
# Equiv.Examples — the `tests/equiv` pairs, proved for all inputs or refuted

Each program below is the **verbatim text** of its `tests/equiv/*.asm` file (`asm!` assembles it with
the project assembler; `EquivHarness` checks the text against the file and runs both programs on test
inputs). Each pair is an `EquivSpec` (input `$a0`, plus `$a1` for the subtraction pair; output `$t9`),
and each headline theorem is `spec.Holds` (equivalent for **every** input) or `spec.Refuted` (a
concrete input where the outcomes differ). `Holds`/`Refuted` are defined in `Spec.lean`; the
docstrings below spell them out.

What is assumed about the start states is only `Loaded` (`Basic.lean`): the program's words are in
memory at `textBase`, `pc` is there, not in a delay slot, `Status.EXL = 0`, no interrupt can be taken,
not in standby. Overflow is not assumed away: the outcome of a run that traps is an exception, which
`Holds` compares.
-/

namespace Equiv.Examples
open Equiv Equiv.Reg

/-! ## The programs (verbatim `tests/equiv/*.asm`) -/


/-- `tests/equiv/mul_pow2_base.asm`, verbatim. -/
def mulPow2Base : Source := asm! r#"# mul_pow2_base.asm — $t9 = $a0 * 8 (mod 2^32), with the Release 6 MUL (MD00086 Vol II-A Rev 6.06,
# MUL MUH MULU MUHU, p.300-301). Input: $a0 (signed). Output: $t9. Exits cleanly (syscall 10) so
# EquivHarness can read $t9 back.
.text
main:
    li   $t1, 8
    mul  $t9, $a0, $t1
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mul_pow2_shift.asm`, verbatim. -/
def mulPow2Shift : Source := asm! r#"# mul_pow2_shift.asm — $t9 = $a0 * 8, computed as a left shift instead of a
# multiply. Claimed equivalent to mul_pow2_base.asm for every 32-bit input:
# left-shift by k and multiply-by-2^k agree exactly modulo 2^32, and neither
# `sll` nor `mult`/`mflo` traps on overflow (unlike `add`/`sub`), so there is
# no edge case where the two diverge.
.text
main:
    sll  $t9, $a0, 3
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mul_const5_base.asm`, verbatim. -/
def mulConst5Base : Source := asm! r#"# mul_const5_base.asm — $t9 = $a0 * 5 (mod 2^32), with the Release 6 MUL (low word of the product;
# MD00086 Vol II-A Rev 6.06, MUL MUH MULU MUHU, p.300-301).
.text
main:
    li   $t1, 5
    mul  $t9, $a0, $t1
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mul_const5_shiftadd.asm`, verbatim. -/
def mulConst5ShiftAdd : Source := asm! r#"# mul_const5_shiftadd.asm — $t9 = $a0 * 5, computed as (x << 2) + x = 4x + x.
# Deliberately uses `addu`, not `add`: `mult`/`mflo` never traps, it just
# returns the low 32 bits of the true product, so the only way to match it
# exactly for every input (including ones where x*5 overflows 32 bits
# signed) is a non-trapping add. With `add` instead, this pair would
# spuriously diverge (halt vs. wrap) on large inputs even though the
# strength-reduction itself is correct — `addu` avoids that.
.text
main:
    sll  $t0, $a0, 2
    addu $t9, $t0, $a0
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/div_pow2_base.asm`, verbatim. -/
def divPow2Base : Source := asm! r#"# div_pow2_base.asm — $t9 = $a0 / 4, signed, truncating toward zero, with the Release 6 DIV
# (MD00086 Vol II-A Rev 6.06, DIV MOD DIVU MODU, p.168-169: "(A div B)*B + (A mod B) = A, where
# (A mod B) has same sign as the dividend A").
.text
main:
    li   $t1, 4
    div  $t9, $a0, $t1
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/div_pow2_shift_buggy.asm`, verbatim. -/
def divPow2ShiftBuggy : Source := asm! r#"# div_pow2_shift_buggy.asm — the classic WRONG "replace division by a power
# of two with a right shift" optimization. `sra` rounds toward negative
# infinity, but MIPS signed `div` (div_pow2_base.asm) rounds toward zero;
# the two disagree on every negative dividend that isn't an exact multiple
# of 4 (e.g. -1 / 4: div gives 0, this gives -1). EquivHarness is expected
# to report this pair as NOT equivalent — it exists to prove the harness
# actually catches a real, classic bug, not just confirm correct code.
.text
main:
    sra  $t9, $a0, 2
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/div_pow2_shift_correct.asm`, verbatim. -/
def divPow2ShiftCorrect : Source := asm! r#"# div_pow2_shift_correct.asm — $a0 / 4, signed, truncating toward zero, via
# shift — but with the standard bias correction for negative dividends
# (add divisor-1 before shifting) that div_pow2_shift_buggy.asm is missing.
# Claimed equivalent to div_pow2_base.asm for every 32-bit input.
#
# Real MIPS32 branches/jumps always execute the instruction in their delay
# slot before transferring control (docs/spec/SPEC-NOTES.md §9 item 1), so
# `beq` and `j` below are each followed by a genuine no-op
# (`sll $zero, $zero, 0`) as their delay-slot instruction. This leaves the
# branch targets (and therefore the biasing `addiu`'s being skipped exactly
# when $a0 >= 0) unchanged: the nop after `beq` executes harmlessly then
# control still lands on `Lnonneg` when taken, and the nop after `j`
# executes harmlessly then control still lands on `Lend`.
.text
main:
    slt  $t1, $a0, $zero     # t1 = 1 if $a0 < 0, else 0
    beq  $t1, $zero, Lnonneg
    sll  $zero, $zero, 0
    addiu $t2, $a0, 3        # bias: divisor - 1, only needed when negative
    sra  $t9, $t2, 2
    j    Lend
    sll  $zero, $zero, 0
Lnonneg:
    sra  $t9, $a0, 2
Lend:
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mod_pow2_base.asm`, verbatim. -/
def modPow2Base : Source := asm! r#"# mod_pow2_base.asm — $t9 = $a0 % 4, signed, the remainder taking the sign of the dividend: e.g.
# -1 % 4 = -1, not 3. The Release 6 MOD (MD00086 Vol II-A Rev 6.06, DIV MOD DIVU MODU, p.168-169).
.text
main:
    li   $t1, 4
    mod  $t9, $a0, $t1
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mod_pow2_mask_buggy.asm`, verbatim. -/
def modPow2MaskBuggy : Source := asm! r#"# mod_pow2_mask_buggy.asm — the classic WRONG "replace mod-power-of-two with
# a bitmask" optimization. `andi` is a logical mask: it always returns a
# small non-negative value. MIPS signed remainder (mod_pow2_base.asm) takes
# the sign of the dividend, so this disagrees on every negative dividend
# that isn't an exact multiple of 4 (e.g. -1 % 4: div gives -1, this gives
# 3). EquivHarness is expected to report this pair as NOT equivalent.
.text
main:
    andi $t9, $a0, 3
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/mod_pow2_mask_correct.asm`, verbatim. -/
def modPow2MaskCorrect : Source := asm! r#"# mod_pow2_mask_correct.asm — $a0 % 4, signed, via shift + multiply-back:
# rem = $a0 - ($a0 / 4) * 4, where the quotient is the same bias-corrected
# truncating shift as div_pow2_shift_correct.asm. Claimed equivalent to
# mod_pow2_base.asm for every 32-bit input.
#
# Real MIPS32 branches/jumps always execute the instruction in their delay
# slot before transferring control (docs/spec/SPEC-NOTES.md §9 item 1), so
# `beq` and `j` below are each followed by a genuine no-op
# (`sll $zero, $zero, 0`) as their delay-slot instruction. This leaves the
# branch targets (and therefore the biasing `addiu`'s being skipped exactly
# when $a0 >= 0) unchanged: the nop after `beq` executes harmlessly then
# control still lands on `Lnonneg` when taken, and the nop after `j`
# executes harmlessly then control still lands on `Lcomputed`.
.text
main:
    slt  $t1, $a0, $zero     # t1 = 1 if $a0 < 0, else 0
    beq  $t1, $zero, Lnonneg
    sll  $zero, $zero, 0
    addiu $t2, $a0, 3
    sra  $t4, $t2, 2
    j    Lcomputed
    sll  $zero, $zero, 0
Lnonneg:
    sra  $t4, $a0, 2
Lcomputed:
    sll  $t5, $t4, 2         # t5 = quotient * 4
    sub  $t9, $a0, $t5       # t9 = $a0 - quotient*4 = remainder
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/sub_base.asm`, verbatim. -/
def subBase : Source := asm! r#"# sub_base.asm — $t9 = $a0 - $a1, direct subtraction. Uses `subu` (not
# `sub`) so the result is plain 32-bit wraparound subtraction with no
# overflow trap — the property the bitwise variant (sub_twos_complement.asm)
# is claimed to match exactly, for every input, with no overflow edge case
# to reconcile.
.text
main:
    subu $t9, $a0, $a1
    li   $v0, 10
    syscall
"#

/-- `tests/equiv/sub_twos_complement.asm`, verbatim. -/
def subTwosComplement : Source := asm! r#"# sub_twos_complement.asm — $t9 = $a0 - $a1, computed with no subtract
# instruction at all: negate $a1 bitwise (two's complement: ~y + 1, where
# `nor $t,$a1,$zero` computes ~$a1) and add. x - y = x + (~y + 1) mod 2^32
# always, for every pair of 32-bit values, so this is claimed equivalent to
# sub_base.asm's `subu` unconditionally — no bias correction, no excluded
# input, unlike the div/mod pairs above.
.text
main:
    nor   $t0, $a1, $zero    # t0 = ~$a1
    addiu $t1, $t0, 1        # t1 = ~$a1 + 1 = -$a1 (mod 2^32)
    addu  $t9, $a0, $t1      # t9 = $a0 + (-$a1) = $a0 - $a1 (mod 2^32)
    li    $v0, 10
    syscall
"#


/-! ## The pairs -/

/-- `mul_pow2_base.asm` vs `mul_pow2_shift.asm`: x * 8: `mul` vs a left shift. -/
def mulPow2 : EquivSpec where
  progA := mulPow2Base
  progB := mulPow2Shift
  inputs := [(a0, .any)]
  outputs := [t9]

/-- `mul_const5_base.asm` vs `mul_const5_shiftadd.asm`: x * 5: `mul` vs `(x << 2) + x`. -/
def mulConst5 : EquivSpec where
  progA := mulConst5Base
  progB := mulConst5ShiftAdd
  inputs := [(a0, .any)]
  outputs := [t9]

/-- `sub_base.asm` vs `sub_twos_complement.asm`: a - b: `subu` vs negate-and-add. -/
def subTwos : EquivSpec where
  progA := subBase
  progB := subTwosComplement
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- `div_pow2_base.asm` vs `div_pow2_shift_correct.asm`: x / 4 (signed, toward zero): `div` vs bias-corrected `sra`. -/
def divPow2Correct : EquivSpec where
  progA := divPow2Base
  progB := divPow2ShiftCorrect
  inputs := [(a0, .any)]
  outputs := [t9]

/-- `mod_pow2_base.asm` vs `mod_pow2_mask_correct.asm`: x % 4 (signed): `mod` vs `x - (q << 2)` with the bias-corrected quotient `q`. -/
def modPow2Correct : EquivSpec where
  progA := modPow2Base
  progB := modPow2MaskCorrect
  inputs := [(a0, .any)]
  outputs := [t9]

/-- `div_pow2_base.asm` vs `div_pow2_shift_buggy.asm`: x / 4: `div` vs a plain `sra` (the classic wrong optimization). -/
def divPow2Buggy : EquivSpec where
  progA := divPow2Base
  progB := divPow2ShiftBuggy
  inputs := [(a0, .any)]
  outputs := [t9]

/-- `mod_pow2_base.asm` vs `mod_pow2_mask_buggy.asm`: x % 4: `mod` vs a plain `andi` mask (the classic wrong optimization). -/
def modPow2Buggy : EquivSpec where
  progA := modPow2Base
  progB := modPow2MaskBuggy
  inputs := [(a0, .any)]
  outputs := [t9]


/-! ## The theorems -/

/-- A sign hypothesis of the symbolic run (`asSigned x < asSigned 0` or its negation) as a `toInt` fact. -/
macro "sign_hyp" : tactic => `(tactic| (simp only [asSigned, BitVec.toInt_zero] at *; omega))


/-- **x * 8: `mul` vs a left shift: equivalent for every input.**

```
mul_pow2_base.asm         mul_pow2_shift.asm
main:                     main:
    li   $t1, 8               sll  $t9, $a0, 3
    mul  $t9, $a0, $t1        li   $v0, 10
    li   $v0, 10              syscall
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with
the programs loaded (`Loaded`) that hold that input, both runs end (`Finishes`: they arrive at their
final `syscall`, or take an exception first) with the same outcome (`observe`): both exit with the
same `$t9`, or both take the same exception. Proof: `equiv_prove` (symbolic execution of both
programs, checked by the kernel). -/
theorem mul_pow2_equiv : mulPow2.Holds := by equiv_prove

/-- **x * 5: `mul` vs `(x << 2) + x`: equivalent for every input.**

```
mul_const5_base.asm       mul_const5_shiftadd.asm
main:                     main:
    li   $t1, 5               sll  $t0, $a0, 2
    mul  $t9, $a0, $t1        addu $t9, $t0, $a0
    li   $v0, 10              li   $v0, 10
    syscall                   syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with
the programs loaded (`Loaded`) that hold that input, both runs end (`Finishes`: they arrive at their
final `syscall`, or take an exception first) with the same outcome (`observe`): both exit with the
same `$t9`, or both take the same exception. Proof: `equiv_prove` (symbolic execution of both
programs, checked by the kernel). -/
theorem mul_const5_equiv : mulConst5.Holds := by equiv_prove

/-- **a - b: `subu` vs negate-and-add: equivalent for every input.**

```
sub_base.asm              sub_twos_complement.asm
main:                     main:
    subu $t9, $a0, $a1        nor   $t0, $a1, $zero
    li   $v0, 10              addiu $t1, $t0, 1
    syscall                   addu  $t9, $a0, $t1
                              li    $v0, 10
                              syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, `$a1`, from any two states with
the programs loaded (`Loaded`) that hold that input, both runs end (`Finishes`: they arrive at their
final `syscall`, or take an exception first) with the same outcome (`observe`): both exit with the
same `$t9`, or both take the same exception. Proof: `equiv_prove` (symbolic execution of both
programs, checked by the kernel). -/
theorem sub_twos_complement_equiv : subTwos.Holds := by equiv_prove

/-- **x / 4 (signed, toward zero): `div` vs bias-corrected `sra`: equivalent for every input.**

```
div_pow2_base.asm         div_pow2_shift_correct.asm
main:                     main:
    li   $t1, 4               slt  $t1, $a0, $zero
    div  $t9, $a0, $t1        beq  $t1, $zero, Lnonneg
    li   $v0, 10              sll  $zero, $zero, 0
    syscall                   addiu $t2, $a0, 3
                              sra  $t9, $t2, 2
                              j    Lend
                              sll  $zero, $zero, 0
                          Lnonneg:
                              sra  $t9, $a0, 2
                          Lend:
                              li   $v0, 10
                              syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with
the programs loaded (`Loaded`) that hold that input, both runs end (`Finishes`: they arrive at their
final `syscall`, or take an exception first) with the same outcome (`observe`): both exit with the
same `$t9`, or both take the same exception. Proof: `equiv_prove` (symbolic execution of both
programs, checked by the kernel); the two branches of the variant leave one bit-vector fact each, `Arith.sdiv4_neg` and `Arith.sdiv4_nonneg`. -/
theorem div_pow2_correct_equiv : divPow2Correct.Holds := by
  equiv_prove
  all_goals first
    | exact Arith.sdiv4_neg _ (by sign_hyp)
    | exact Arith.sdiv4_nonneg _ (by sign_hyp)

/-- **x % 4 (signed): `mod` vs `x - (q << 2)` with the bias-corrected quotient `q`: equivalent for every input.**

```
mod_pow2_base.asm         mod_pow2_mask_correct.asm
main:                     main:
    li   $t1, 4               slt  $t1, $a0, $zero
    mod  $t9, $a0, $t1        beq  $t1, $zero, Lnonneg
    li   $v0, 10              sll  $zero, $zero, 0
    syscall                   addiu $t2, $a0, 3
                              sra  $t4, $t2, 2
                              j    Lcomputed
                              sll  $zero, $zero, 0
                          Lnonneg:
                              sra  $t4, $a0, 2
                          Lcomputed:
                              sll  $t5, $t4, 2
                              sub  $t9, $a0, $t5
                              li   $v0, 10
                              syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with
the programs loaded (`Loaded`) that hold that input, both runs end (`Finishes`: they arrive at their
final `syscall`, or take an exception first) with the same outcome (`observe`): both exit with the
same `$t9`, or both take the same exception. Proof: `equiv_prove` (symbolic execution of both
programs, checked by the kernel); on each branch the variant's trapping `sub` is proved not to overflow (`Arith.sub_shl2_no_overflow_neg`/`_nonneg`: an Integer Overflow there would be a different outcome, and the proof shows it cannot happen), and the remainder is `Arith.srem4_neg`/`_nonneg`. -/
theorem mod_pow2_correct_equiv : modPow2Correct.Holds := by
  equiv_prove
  all_goals first
    | exact Arith.srem4_neg _ (by sign_hyp)
    | exact Arith.srem4_nonneg _ (by sign_hyp)
    | (exfalso
       first
       | (rw [Arith.sub_shl2_no_overflow_neg _ (by sign_hyp)] at *; contradiction)
       | (rw [Arith.sub_shl2_no_overflow_nonneg _ (by sign_hyp)] at *; contradiction))

/-- **x / 4: `div` vs a plain `sra` (the classic wrong optimization): NOT equivalent.**

```
div_pow2_base.asm         div_pow2_shift_buggy.asm
main:                     main:
    li   $t1, 4               sra  $t9, $a0, 2
    div  $t9, $a0, $t1        li   $v0, 10
    li   $v0, 10              syscall
    syscall
```

**Claim** (`EquivSpec.Refuted`, unfolded): there is an input — `$a0 = -1 (0xFFFFFFFF)` — and states with
the programs loaded holding it, whose runs both end with **different** outcomes: `div` gives `$t9 = 0` (truncation toward zero), `sra` gives `$t9 = -1` (rounding toward minus infinity).
Proof: `equiv_refute` (symbolic execution on that input, checked by the kernel). -/
theorem div_pow2_buggy_refuted : divPow2Buggy.Refuted := by equiv_refute [(a0, 0xFFFFFFFF)]

/-- **x % 4: `mod` vs a plain `andi` mask (the classic wrong optimization): NOT equivalent.**

```
mod_pow2_base.asm         mod_pow2_mask_buggy.asm
main:                     main:
    li   $t1, 4               andi $t9, $a0, 3
    mod  $t9, $a0, $t1        li   $v0, 10
    li   $v0, 10              syscall
    syscall
```

**Claim** (`EquivSpec.Refuted`, unfolded): there is an input — `$a0 = -1 (0xFFFFFFFF)` — and states with
the programs loaded holding it, whose runs both end with **different** outcomes: `mod` gives `$t9 = -1` (the sign of the dividend), `andi` gives `$t9 = 3`.
Proof: `equiv_refute` (symbolic execution on that input, checked by the kernel). -/
theorem mod_pow2_buggy_refuted : modPow2Buggy.Refuted := by equiv_refute [(a0, 0xFFFFFFFF)]


/-! ## A loop: multiplication by repeated addition -/

/-- `tests/equiv/mul_loop.asm`, verbatim. -/
def mulLoop : Source := asm! r#"# mul_loop.asm — $t9 = $a0 * $a1 (mod 2^32) by repeated addition: add $a0 to $t9, $a1 times
# ($a1 read as unsigned, so up to 2^32 - 1 iterations). Equivalent to mul_direct.asm.
.text
main:
    addu  $t9, $zero, $zero      # t9 = 0
    addu  $t0, $a1, $zero        # t0 = a1, the counter
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $t9, $a0          # t9 = t9 + a0
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/mul_direct.asm`, verbatim. -/
def mulDirect : Source := asm! r#"# mul_direct.asm — $t9 = $a0 * $a1 (mod 2^32) with the Release 6 MUL (MD00086 Vol II-A Rev 6.06,
# MUL MUH MULU MUHU, p.300-301).
.text
main:
    mul   $t9, $a0, $a1
    li    $v0, 10
    syscall
"#

/-- The loop against `mul`, for every `$a0` and every `$a1`. -/
def mulLoopAll : EquivSpec where
  progA := mulLoop
  progB := mulDirect
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- The same pair with `$a1` declared in `[0, 5]` (tier 2: enumeration). -/
def mulLoopSmall : EquivSpec where
  progA := mulLoop
  progB := mulDirect
  inputs := [(a0, .any), (a1, .unsigned 0 5)]
  outputs := [t9]

/-- **x * y by repeated addition vs `mul`: equivalent for every input** (tier 3: a loop invariant).

```
mul_loop                                  mul_direct
    addu  $t9, $zero, $zero                   mul   $t9, $a0, $a1
    addu  $t0, $a1, $zero                     li    $v0, 10
loop:                                         syscall
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $t9, $a0
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, `$a1` (any 32-bit words; the loop
runs `$a1` times, up to 2^32 - 1), from any two states with the programs loaded that hold that input,
both runs end with the same outcome: both exit with the same `$t9` (the product modulo 2^32).
Proof: `equiv_prove_loop` with the invariant `$t9 = $a0 * ($a1 - $t0) ∧ $a0 unchanged` at the loop
head `0x00400008` and the measure `$t0` (unsigned), then four arithmetic facts: the invariant at entry,
after one iteration (`Arith.mul_sub_step`), the measure decreases (`Arith.counter_dec`), and at the
exit (`$t0 = 0`) it gives the product. -/
theorem mul_loop_equiv : mulLoopAll.Holds := by
  equiv_prove_loop (head := 0x00400008#32)
    (inv := fun x R => R 25 = x 4 * (x 5 - R 8) ∧ R 4 = x 4)
    (measure := fun _ R => (R 8).toNat)
  all_goals first
    | simp only [BitVec.add_zero, BitVec.sub_self, BitVec.mul_zero]
    | simp only [BitVec.sub_zero]
    | exact ⟨Arith.mul_sub_step _ _ _, Arith.counter_dec _ ‹_›⟩

-- six unrolled runs of the loop in one declaration (measured: see the commit)
set_option maxHeartbeats 1000000 in
/-- **The same pair with `$a1 ∈ [0, 5]`: equivalent for every such input**, by enumerating the six
values of `$a1` (tier 2; no invariant, every run is unrolled). The claim is `Holds` of `mulLoopSmall`,
whose input type for `$a1` is `.unsigned 0 5`. -/
theorem mul_loop_small_equiv : mulLoopSmall.Holds := by
  equiv_prove_enum a1 0 5

/-! ## Branch vs branchless idioms (proved by plain `equiv_prove`, arithmetic phase `equiv_arith`) -/

/-- `tests/equiv/abs_branch.asm`, verbatim. -/
def absBranch : Source := asm! r#"# abs_branch.asm — $t9 = |$a0| (wrapping: |INT_MIN| = INT_MIN), with a branch.
.text
main:
    addu  $t9, $a0, $zero
    bgez  $a0, done
    sll   $zero, $zero, 0
    subu  $t9, $zero, $a0
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/abs_branchless.asm`, verbatim. -/
def absBranchless : Source := asm! r#"# abs_branchless.asm — $t9 = |$a0| without a branch: m = a0 >> 31 (all ones if negative),
# (a0 ^ m) - m.
.text
main:
    sra   $t0, $a0, 31
    xor   $t1, $a0, $t0
    subu  $t9, $t1, $t0
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/max_branch.asm`, verbatim. -/
def maxBranch : Source := asm! r#"# max_branch.asm — $t9 = max($a0, $a1) (signed), with a branch.
.text
main:
    addu  $t9, $a0, $zero
    slt   $t0, $a0, $a1
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $a1, $zero
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/max_branchless.asm`, verbatim. -/
def maxBranchless : Source := asm! r#"# max_branchless.asm — $t9 = max($a0, $a1) (signed) without a branch:
# c = (a0 < a1); m = 0 - c (all ones if a0 < a1); t9 = a0 ^ ((a0 ^ a1) & m).
.text
main:
    slt   $t0, $a0, $a1
    subu  $t1, $zero, $t0
    xor   $t2, $a0, $a1
    and   $t2, $t2, $t1
    xor   $t9, $a0, $t2
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/sign_branch.asm`, verbatim. -/
def signBranch : Source := asm! r#"# sign_branch.asm — $t9 = sign($a0): -1, 0 or 1, with branches.
.text
main:
    addiu $t9, $zero, 0
    beq   $a0, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $zero, 1
    bgez  $a0, done
    sll   $zero, $zero, 0
    addiu $t9, $zero, -1
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/sign_branchless.asm`, verbatim. -/
def signBranchless : Source := asm! r#"# sign_branchless.asm — $t9 = sign($a0) without a branch: (a0 >> 31) | (-a0 >>> 31)
# (arithmetic shift gives -1 for negative; the logical shift of -a0 gives 1 for positive).
.text
main:
    sra   $t0, $a0, 31
    subu  $t1, $zero, $a0
    srl   $t1, $t1, 31
    or    $t9, $t0, $t1
    li    $v0, 10
    syscall
"#

/-- `abs_branch.asm` vs `abs_branchless.asm`: |x| (wrapping): a branch vs `(x ^ m) - m` with the sign mask `m = x >> 31`. -/
def absPair : EquivSpec where
  progA := absBranch
  progB := absBranchless
  inputs := [(a0, .any)]
  outputs := [t9]

/-- **|x| (wrapping): a branch vs `(x ^ m) - m` with the sign mask `m = x >> 31`: equivalent for every input.**

```
abs_branch.asm               abs_branchless.asm
main:                        main:
    addu  $t9, $a0, $zero        sra   $t0, $a0, 31
    bgez  $a0, done              xor   $t1, $a0, $t0
    sll   $zero, $zero, 0        subu  $t9, $t1, $t0
    subu  $t9, $zero, $a0        li    $v0, 10
done:                            syscall
    li    $v0, 10
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with the
programs loaded that hold that input, both runs end with the same outcome (both exit with the same
`$t9`). Proof: `equiv_prove`, with no lemma specific to the pair: the symbolic runs split on the
branch condition, and the arithmetic phase (`equiv_arith`) turns the sign mask and the comparison
into `toNat` facts for `bv_omega`. -/
theorem abs_equiv : absPair.Holds := by equiv_prove

/-- `max_branch.asm` vs `max_branchless.asm`: signed max: a branch vs `a ^ ((a ^ b) & -(a < b))`. -/
def maxPair : EquivSpec where
  progA := maxBranch
  progB := maxBranchless
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- **signed max: a branch vs `a ^ ((a ^ b) & -(a < b))`: equivalent for every input.**

```
max_branch.asm                max_branchless.asm
main:                         main:
    addu  $t9, $a0, $zero         slt   $t0, $a0, $a1
    slt   $t0, $a0, $a1           subu  $t1, $zero, $t0
    beq   $t0, $zero, done        xor   $t2, $a0, $a1
    sll   $zero, $zero, 0         and   $t2, $t2, $t1
    addu  $t9, $a1, $zero         xor   $t9, $a0, $t2
done:                             li    $v0, 10
    li    $v0, 10                 syscall
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, `$a1`, from any two states with the
programs loaded that hold that input, both runs end with the same outcome (both exit with the same
`$t9`). Proof: `equiv_prove`, with no lemma specific to the pair: the symbolic runs split on the
branch condition, and the arithmetic phase (`equiv_arith`) turns the sign mask and the comparison
into `toNat` facts for `bv_omega`. -/
theorem max_equiv : maxPair.Holds := by equiv_prove

/-- `sign_branch.asm` vs `sign_branchless.asm`: sign(x) in {-1, 0, 1}: branches vs `(x >> 31) | ((-x) >>> 31)`. -/
def signPair : EquivSpec where
  progA := signBranch
  progB := signBranchless
  inputs := [(a0, .any)]
  outputs := [t9]

/-- **sign(x) in {-1, 0, 1}: branches vs `(x >> 31) | ((-x) >>> 31)`: equivalent for every input.**

```
sign_branch.asm               sign_branchless.asm
main:                         main:
    addiu $t9, $zero, 0           sra   $t0, $a0, 31
    beq   $a0, $zero, done        subu  $t1, $zero, $a0
    sll   $zero, $zero, 0         srl   $t1, $t1, 31
    addiu $t9, $zero, 1           or    $t9, $t0, $t1
    bgez  $a0, done               li    $v0, 10
    sll   $zero, $zero, 0         syscall
    addiu $t9, $zero, -1
done:
    li    $v0, 10
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every input `$a0`, from any two states with the
programs loaded that hold that input, both runs end with the same outcome (both exit with the same
`$t9`). Proof: `equiv_prove`, with no lemma specific to the pair: the symbolic runs split on the
branch condition, and the arithmetic phase (`equiv_arith`) turns the sign mask and the comparison
into `toNat` facts for `bv_omega`. -/
theorem sign_equiv : signPair.Holds := by equiv_prove

/-! ## Memory: input and output regions, loads and stores, Address Error -/

/-- `tests/equiv/sum4_loop.asm`, verbatim. -/
def sumLoop : Source := asm! r#"# sum4_loop.asm — $t9 = the sum (mod 2^32) of the 4 words at 0x10010000, with a loop.
# Input: the array (an input memory region). Output: $t9. Equivalent to sum4_unrolled.asm.
.text
main:
    lui   $t0, 0x1001            # t0 = 0x10010000, the array
    addiu $t1, $zero, 4          # t1 = 4 words left
    addu  $t9, $zero, $zero      # t9 = 0
loop:
    beq   $t1, $zero, done
    sll   $zero, $zero, 0
    lw    $t2, 0($t0)
    addu  $t9, $t9, $t2
    addiu $t0, $t0, 4
    addiu $t1, $t1, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/sum4_unrolled.asm`, verbatim. -/
def sumUnrolled : Source := asm! r#"# sum4_unrolled.asm — $t9 = the sum (mod 2^32) of the 4 words at 0x10010000, unrolled.
.text
main:
    lui   $t0, 0x1001
    lw    $t2, 0($t0)
    lw    $t3, 4($t0)
    lw    $t4, 8($t0)
    lw    $t5, 12($t0)
    addu  $t9, $t2, $t3
    addu  $t9, $t9, $t4
    addu  $t9, $t9, $t5
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/memcpy4_loop.asm`, verbatim. -/
def memcpyLoop : Source := asm! r#"# memcpy4_loop.asm — copy the 4 words at 0x10010000 to 0x10010020, with a loop.
# Input: both regions. Output: the destination region (16 bytes).
.text
main:
    lui   $t0, 0x1001            # source
    addiu $t1, $t0, 32           # destination
    addiu $t3, $zero, 4          # words left
loop:
    beq   $t3, $zero, done
    sll   $zero, $zero, 0
    lw    $t2, 0($t0)
    sw    $t2, 0($t1)
    addiu $t0, $t0, 4
    addiu $t1, $t1, 4
    addiu $t3, $t3, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/memcpy4_unrolled.asm`, verbatim. -/
def memcpyUnrolled : Source := asm! r#"# memcpy4_unrolled.asm — copy the 4 words at 0x10010000 to 0x10010020, unrolled.
# Equivalent to memcpy4_loop.asm.
.text
main:
    lui   $t0, 0x1001
    lw    $t2, 0($t0)
    sw    $t2, 32($t0)
    lw    $t2, 4($t0)
    sw    $t2, 36($t0)
    lw    $t2, 8($t0)
    sw    $t2, 40($t0)
    lw    $t2, 12($t0)
    sw    $t2, 44($t0)
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/memcpy4_offbyone.asm`, verbatim. -/
def memcpyOffByOne : Source := asm! r#"# memcpy4_offbyone.asm — the classic off-by-one: the loop copies only 3 of the 4 words (the counter
# starts at n - 1). NOT equivalent to memcpy4_loop.asm: the last destination word is not written.
.text
main:
    lui   $t0, 0x1001            # source
    addiu $t1, $t0, 32           # destination
    addiu $t3, $zero, 3          # words left: one too few
loop:
    beq   $t3, $zero, done
    sll   $zero, $zero, 0
    lw    $t2, 0($t0)
    sw    $t2, 0($t1)
    addiu $t0, $t0, 4
    addiu $t1, $t1, 4
    addiu $t3, $t3, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/load_aligned.asm`, verbatim. -/
def loadAligned : Source := asm! r#"# load_aligned.asm — $t9 = the word at 0x10010000.
.text
main:
    lui   $t0, 0x1001
    lw    $t9, 0($t0)
    li    $v0, 10
    syscall
"#

/-- `tests/equiv/load_misaligned.asm`, verbatim. -/
def loadMisaligned : Source := asm! r#"# load_misaligned.asm — the same load from 0x10010002, a misaligned word address. Release 6 lets
# hardware support misalignment (MD00086 Vol II-A Rev 6.06, LW, p.235: "Release 6 allows hardware to
# provide address misalignment support in lieu of requiring natural alignment"); the model's profile
# raises Address Error (AdEL, ExcCode 4) instead. NOT equivalent to load_aligned.asm: one run exits,
# the other takes an exception.
.text
main:
    lui   $t0, 0x1001
    lw    $t9, 2($t0)
    li    $v0, 10
    syscall
"#

/-- `sum4_loop.asm` vs `sum4_unrolled.asm`: the array (input memory) summed into `$t9`. -/
def sum4 : EquivSpec where
  progA := sumLoop
  progB := sumUnrolled
  inputs := []
  outputs := [t9]
  memIn := [{ base := 0x10010000, words := 4 }]

/-- `memcpy4_loop.asm` vs `memcpy4_unrolled.asm`: the destination region is the output. -/
def memcpy4 : EquivSpec where
  progA := memcpyLoop
  progB := memcpyUnrolled
  inputs := []
  outputs := []
  -- the source array and the destination (an input too: its initial contents)
  memIn := [{ base := 0x10010000, words := 4 }, { base := 0x10010020, words := 4 }]
  memOut := [(0x10010020, 16)]

/-- `memcpy4_loop.asm` vs `memcpy4_offbyone.asm`. -/
def memcpy4Bug : EquivSpec where
  progA := memcpyLoop
  progB := memcpyOffByOne
  inputs := []
  outputs := []
  -- the source array and the destination (an input too: its initial contents)
  memIn := [{ base := 0x10010000, words := 4 }, { base := 0x10010020, words := 4 }]
  memOut := [(0x10010020, 16)]

/-- `load_aligned.asm` vs `load_misaligned.asm`. -/
def loadAlign : EquivSpec where
  progA := loadAligned
  progB := loadMisaligned
  inputs := []
  outputs := [t9]
  memIn := [{ base := 0x10010000, words := 2 }]

/-- **The sum of a 4-word array, loop vs unrolled: equivalent for every array.**

```
sum4_loop.asm                   sum4_unrolled.asm
main:                           main:
    lui   $t0, 0x1001               lui   $t0, 0x1001
    addiu $t1, $zero, 4             lw    $t2, 0($t0)
    addu  $t9, $zero, $zero         lw    $t3, 4($t0)
loop:                               lw    $t4, 8($t0)
    beq   $t1, $zero, done          lw    $t5, 12($t0)
    sll   $zero, $zero, 0           addu  $t9, $t2, $t3
    lw    $t2, 0($t0)               addu  $t9, $t9, $t4
    addu  $t9, $t9, $t2             addu  $t9, $t9, $t5
    addiu $t0, $t0, 4               li    $v0, 10
    addiu $t1, $t1, -1              syscall
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every contents of the 4 words at `0x10010000` (input
memory), from any two states with the programs loaded that hold those words (Kernel Mode, `ERL = 0`),
both runs end with the same outcome: both exit with the same `$t9`. The loop has a constant trip
count, so `equiv_prove` unrolls it; the loads read the input words through the abstract memory. -/
theorem sum4_equiv : sum4.Holds := by equiv_prove

/-- **A 4-word copy, loop vs unrolled: equivalent for every source and destination contents**, the
output being the 16 destination bytes.

```
memcpy4_loop.asm                memcpy4_unrolled.asm
main:                           main:
    lui   $t0, 0x1001               lui   $t0, 0x1001
    addiu $t1, $t0, 32              lw    $t2, 0($t0)
    addiu $t3, $zero, 4             sw    $t2, 32($t0)
loop:                               lw    $t2, 4($t0)
    beq   $t3, $zero, done          sw    $t2, 36($t0)
    sll   $zero, $zero, 0           lw    $t2, 8($t0)
    lw    $t2, 0($t0)               sw    $t2, 40($t0)
    sw    $t2, 0($t1)               lw    $t2, 12($t0)
    addiu $t0, $t0, 4               sw    $t2, 44($t0)
    addiu $t1, $t1, 4               li    $v0, 10
    addiu $t3, $t3, -1              syscall
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
```

**Claim** (`EquivSpec.Holds`, unfolded): for every contents of the source and destination words,
from any two states with the programs loaded that hold them, both runs exit with the same 16 bytes at
`0x10010020` (`observe` reads them with `readMemByte`). -/
theorem memcpy4_equiv : memcpy4.Holds := by equiv_prove

/-- **The off-by-one copy: NOT equivalent.**

```
memcpy4_loop.asm                memcpy4_offbyone.asm
main:                           main:
    lui   $t0, 0x1001               lui   $t0, 0x1001
    addiu $t1, $t0, 32              addiu $t1, $t0, 32
    addiu $t3, $zero, 4             addiu $t3, $zero, 3
loop:                           loop:
    beq   $t3, $zero, done          beq   $t3, $zero, done
    sll   $zero, $zero, 0           sll   $zero, $zero, 0
    lw    $t2, 0($t0)               lw    $t2, 0($t0)
    sw    $t2, 0($t1)               sw    $t2, 0($t1)
    addiu $t0, $t0, 4               addiu $t0, $t0, 4
    addiu $t1, $t1, 4               addiu $t1, $t1, 4
    addiu $t3, $t3, -1              addiu $t3, $t3, -1
    beq   $zero, $zero, loop        beq   $zero, $zero, loop
    sll   $zero, $zero, 0           sll   $zero, $zero, 0
done:                           done:
    li    $v0, 10                   li    $v0, 10
    syscall                         syscall
```

**Claim** (`EquivSpec.Refuted`, unfolded): with the source words `1, 2, 3, 4` and the destination
words `0, 0, 0, 0` (every register 0), both runs exit, and the destination differs: the correct loop
leaves byte 12 = `4`, the off-by-one leaves it `0`. -/
theorem memcpy4_offbyone_refuted : memcpy4Bug.Refuted := by
  equiv_refute [] mem [(0x10010000, 1), (0x10010004, 2), (0x10010008, 3), (0x1001000c, 4),
    (0x10010020, 0), (0x10010024, 0), (0x10010028, 0), (0x1001002c, 0)]

/-- **Aligned vs misaligned load: NOT equivalent** — the outcome of the misaligned one is an
exception (Address Error, AdEL = ExcCode 4), the aligned one exits.

```
load_aligned.asm         load_misaligned.asm
main:                    main:
    lui   $t0, 0x1001        lui   $t0, 0x1001
    lw    $t9, 0($t0)        lw    $t9, 2($t0)
    li    $v0, 10            li    $v0, 10
    syscall                  syscall
```

**Claim** (`EquivSpec.Refuted`, unfolded): with the input words 0 (every register 0), program A exits
and program B takes Address Error, so the outcomes differ. -/
theorem load_misaligned_refuted : loadAlign.Refuted := by
  equiv_refute [] mem [(0x10010000, 0), (0x10010004, 0)]


/-! ## Inferred loop invariants (`EquivCheck --prove`, no hand-written Lean)

The invariants and measures below are **EquivCheck's output, unedited**: guessed from concrete runs
of `step` (`Infer.lean`: registers affine in the iteration count, fitted over the inputs, filtered by
a Houdini pass) and written into the proof by the tool; the kernel checks them like any other proof
term. `equiv_prove_loops` runs each program with its own loop rule (`Ends.ofLoop`), B's run put aside
until A's ends (`Later`), and closes the arithmetic with `bv_omega`, `equiv_arith` and the ring
phase `equiv_ring` (`grind`, whose commutative-ring solver works modulo 2^32). -/

/-- `tests/equiv/strength_index.asm`, verbatim. -/
def strengthIndex : Source := asm! r#"# strength_index.asm — $t9 = the address of word $a1 of the array at $a0, by stepping an index:
# i = 0, 1, …, $a1 ($a1 read as unsigned), p = $a0 + (i << 2). Equivalent to strength_pointer.asm.
.text
main:
    addu  $t0, $zero, $zero      # i = 0
    addu  $t9, $a0, $zero        # p = a0
loop:
    beq   $t0, $a1, done
    sll   $zero, $zero, 0
    addiu $t0, $t0, 1            # i = i + 1
    sll   $t1, $t0, 2            # t1 = i * 4
    addu  $t9, $a0, $t1          # p = a0 + i * 4
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/strength_pointer.asm`, verbatim. -/
def strengthPointer : Source := asm! r#"# strength_pointer.asm — $t9 = the address of word $a1 of the array at $a0, by strength reduction:
# the pointer steps by 4, $a1 times ($a1 read as unsigned). Equivalent to strength_index.asm.
.text
main:
    addu  $t9, $a0, $zero        # p = a0
    addu  $t0, $a1, $zero        # n = a1, the counter
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $t9, 4            # p = p + 4
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/count_loop.asm`, verbatim. -/
def countLoop : Source := asm! r#"# count_loop.asm — $t9 = $a0 + 7 * $a1 by a counting loop: for (i = 0; i < $a1; i++) t9 += 7,
# with a signed comparison (slt). Equivalent to count_closed.asm for $a1 >= 0 (for a negative $a1
# the loop does not run).
.text
main:
    addu  $t9, $a0, $zero        # acc = a0
    addu  $t0, $zero, $zero      # i = 0
loop:
    slt   $t1, $t0, $a1          # i < a1 ?
    beq   $t1, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $t9, 7            # acc = acc + 7
    addiu $t0, $t0, 1            # i = i + 1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/count_closed.asm`, verbatim. -/
def countClosed : Source := asm! r#"# count_closed.asm — $t9 = $a0 + 7 * $a1 (mod 2^32) in closed form: (a1 << 3) - a1 + a0.
.text
main:
    sll   $t1, $a1, 3            # 8 * a1
    subu  $t1, $t1, $a1          # 7 * a1
    addu  $t9, $a0, $t1
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/shl4_loop.asm`, verbatim. -/
def shl4Loop : Source := asm! r#"# shl4_loop.asm — $t9 = $a0 * 16 (mod 2^32) by doubling 4 times in a loop (a constant trip count).
# Equivalent to shl4_unrolled.asm.
.text
main:
    addu  $t9, $a0, $zero        # t9 = a0
    addiu $t0, $zero, 4          # 4 iterations
loop:
    addu  $t9, $t9, $t9          # t9 = 2 * t9
    addiu $t0, $t0, -1
    bne   $t0, $zero, loop
    sll   $zero, $zero, 0
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/shl4_unrolled.asm`, verbatim. -/
def shl4Unrolled : Source := asm! r#"# shl4_unrolled.asm — $t9 = $a0 * 16 (mod 2^32): the loop of shl4_loop.asm unrolled.
.text
main:
    addu  $t9, $a0, $a0
    addu  $t9, $t9, $t9
    addu  $t9, $t9, $t9
    addu  $t9, $t9, $t9
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/mul_loop_offbyone.asm`, verbatim. -/
def mulLoopOffByOne : Source := asm! r#"# mul_loop_offbyone.asm — a WRONG repeated-addition multiplication: the counter starts at $a1 + 1,
# so it adds $a0 one time too many ($t9 = $a0 * ($a1 + 1)). Not equivalent to mul_direct.asm.
.text
main:
    addu  $t9, $zero, $zero      # t9 = 0
    addiu $t0, $a1, 1            # t0 = a1 + 1 (the bug)
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addu  $t9, $t9, $a0          # t9 = t9 + a0
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/call_helper.asm`, verbatim. -/
def callHelper : Source := asm! r#"# call_helper.asm — $t9 = 3 * $a0 + $a1, computing 3 * x in a helper called with JAL and returning
# with JR $ra (in Release 6, JALR with rd = 0). Equivalent to call_inlined.asm.
.text
main:
    j     start
    sll   $zero, $zero, 0
triple:                          # $v1 = 3 * $a0
    addu  $v1, $a0, $a0
    jr    $ra
    addu  $v1, $v1, $a0          # in the delay slot of the return
start:
    jal   triple
    sll   $zero, $zero, 0
    addu  $t9, $v1, $a1
    li    $v0, 10
    syscall
"#
/-- `tests/equiv/call_inlined.asm`, verbatim. -/
def callInlined : Source := asm! r#"# call_inlined.asm — $t9 = 3 * $a0 + $a1 with the helper of call_helper.asm inlined.
.text
main:
    addu  $v1, $a0, $a0
    addu  $v1, $v1, $a0
    addu  $t9, $v1, $a1
    li    $v0, 10
    syscall
"#

/-- `mul_loop.asm` vs `mul_direct.asm` (`mulLoopAll`), proved with EquivCheck's invariant. -/
theorem mul_loop_auto_equiv : mulLoopAll.Holds := by
  equiv_prove_loops
    loopA (head := 0x00400008#32)
      (inv := fun x R => R 4 = x 4 ∧
          R 5 = x 5 ∧
          R 25 = x 4 * (x 5 - R 8))
      (measure := fun _ R => (R 8).toNat)

/-- `strength_index.asm` vs `strength_pointer.asm`: `a0 + (i << 2)` against a pointer stepped by 4. -/
def strength : EquivSpec where
  progA := strengthIndex
  progB := strengthPointer
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- **Strength reduction, a loop on each side: equivalent for every `$a0`, `$a1`** (up to 2^32 - 1
iterations). Program A keeps `$t9 = $a0 + 4 * i` with the index `i` in `$t0` counting up to `$a1`;
program B keeps `$t9 = $a0 + 4 * ($a1 - n)` with `n` in `$t0` counting down to 0. Both invariants
and measures are EquivCheck's. -/
theorem strength_equiv : strength.Holds := by
  equiv_prove_loops
    loopA (head := 0x00400008#32)
      (inv := fun x R => R 4 = x 4 ∧
          R 5 = x 5 ∧
          R 25 = x 4 + 4#32 * R 8 ∧
          (R 8).toNat ≤ (R 5).toNat)
      (measure := fun _ R => (R 5 - R 8).toNat)
    loopB (head := 0x00400008#32)
      (inv := fun x R => R 4 = x 4 ∧
          R 5 = x 5 ∧
          R 25 = x 4 + 4#32 * (x 5 - R 8))
      (measure := fun _ R => (R 8).toNat)

/-- `count_loop.asm` vs `count_closed.asm` with `$a1 ∈ [0, 2^31 - 1]` (signed). -/
def countPair : EquivSpec where
  progA := countLoop
  progB := countClosed
  inputs := [(a0, .any), (a1, .signed 0 2147483647)]
  outputs := [t9]

/-- **A counting loop (`i < n`, signed) vs its closed form `a0 + 7 * a1`: equivalent for every
`$a1 ≥ 0`.** The order fact `i ≤ n` of the inferred invariant and the declared range of `$a1` give
`i = n` at the exit. -/
theorem count_equiv : countPair.Holds := by
  equiv_prove_loops
    loopA (head := 0x00400008#32)
      (inv := fun x R => R 4 = x 4 ∧
          R 5 = x 5 ∧
          R 25 = x 4 + 7#32 * R 8 ∧
          (R 8).toNat ≤ (R 5).toNat)
      (measure := fun _ R => (R 5 - R 8).toNat)

/-- The same pair with `$a1` any word. -/
def countAny : EquivSpec where
  progA := countLoop
  progB := countClosed
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- **Without the range, NOT equivalent**: at `$a1 = -1` the loop does not run (`$t9 = 0`) while the
closed form gives `-7`. The counterexample is EquivCheck's. -/
theorem count_any_refuted : countAny.Refuted := by
  equiv_refute [(a0, 0x00000000), (a1, 0xffffffff)]

/-- `shl4_loop.asm` vs `shl4_unrolled.asm`: doubling 4 times in a loop vs unrolled. -/
def shl4 : EquivSpec where
  progA := shl4Loop
  progB := shl4Unrolled
  inputs := [(a0, .any)]
  outputs := [t9]

/-- **A loop with a constant trip count vs its unrolling: equivalent for every `$a0`.** `$t9`
doubles each iteration, not affine in the iteration count, so no invariant is inferred; EquivCheck
sees the same trip count on every sampled input and lets `equiv_prove` unroll the loop. -/
theorem shl4_equiv : shl4.Holds := by equiv_prove

/-- `mul_loop_offbyone.asm` vs `mul_direct.asm`. -/
def mulOffByOne : EquivSpec where
  progA := mulLoopOffByOne
  progB := mulDirect
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- **An off-by-one multiplication loop: NOT equivalent.** At `$a0 = 1`, `$a1 = -1` the counter
`$a1 + 1` is 0, so the loop does not run (`$t9 = 0`), while `mul` gives `-1`. The counterexample is
EquivCheck's (the difference with the shortest runs). -/
theorem mul_offbyone_refuted : mulOffByOne.Refuted := by
  equiv_refute [(a0, 0x00000001), (a1, 0xffffffff)]

/-- `call_helper.asm` vs `call_inlined.asm`: a helper called with `jal`, returning with `jr $ra`. -/
def callPair : EquivSpec where
  progA := callHelper
  progB := callInlined
  inputs := [(a0, .any), (a1, .any)]
  outputs := [t9]

/-- **A call to a helper vs the helper inlined: equivalent for every input**, by plain
`equiv_prove`: `jal` links `$ra` to a concrete address, and `jr $ra` (`jalr $zero, $ra`) jumps back to
it (`ctlOp`, `Basic.lean`). -/
theorem call_equiv : callPair.Holds := by equiv_prove

end Equiv.Examples
