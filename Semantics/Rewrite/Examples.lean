import Semantics.Rewrite.Convert
import Semantics.Equiv.Source

/-!
# Rewrite.Examples — the converter on concrete programs

The converter (`convert demoRules`) runs on assembled programs; `#guard` checks which rules it
applied, and that it refuses where a check fails (a scratch register read later, a branch into the
block). Its correctness needs no proof here: `convert_derives` covers every program.
-/

namespace Rewrite.Examples
open Equiv Rewrite

/-- A Release 2 branch-free select, then `* 4` through a constant register. -/
def selectMul : Source := asm! "
.text
main:
    sltu  $t1, $zero, $a2
    subu  $t1, $zero, $t1
    xor   $t0, $a0, $a1
    and   $t0, $t0, $t1
    xor   $t0, $t0, $a1
    addiu $t2, $zero, 4
    mul   $t9, $t0, $t2
    addiu $t1, $zero, 0
    addiu $t2, $zero, 0
    li    $v0, 10
    syscall
"

#guard (convert demoRules selectMul.code).2 ==
  [("select-mask→seleqz/selnez", 0), ("mul-by-2^k→sll (scratch dead)", 5)]

-- The output: `seleqz`, `selnez`, `or`, two `nop`s, `sll`, `nop`, then the rest unchanged.
#guard (convert demoRules selectMul.code).1.instrs.take 7 ==
  [.seleqz 5#32 6#32 9#32, .selnez 4#32 6#32 8#32, .or 8#32 9#32 8#32, nop, nop,
   .sll 25#32 8#32 2#32, nop]

/-- The scratch register `$t1` is read after the block: the select rule is refused (its dead-register
check fails), the `mul` rule keeps `$t2` (it is read by the `addu`). -/
def scratchLive : Source := asm! "
.text
main:
    sltu  $t1, $zero, $a2
    subu  $t1, $zero, $t1
    xor   $t0, $a0, $a1
    and   $t0, $t0, $t1
    xor   $t0, $t0, $a1
    addu  $t3, $t1, $zero
    addiu $t2, $zero, 4
    mul   $t9, $t0, $t2
    addu  $t9, $t9, $t2
    li    $v0, 10
    syscall
"

#guard (convert demoRules scratchLive.code).2 == [("mul-by-2^k→sll (scratch kept)", 6)]

/-- A branch lands inside the select block: refused. -/
def branchInto : Source := asm! "
.text
main:
    beq   $a3, $zero, inside
    sll   $zero, $zero, 0
    sltu  $t1, $zero, $a2
    subu  $t1, $zero, $t1
inside:
    xor   $t0, $a0, $a1
    and   $t0, $t0, $t1
    xor   $t0, $t0, $a1
    addiu $t1, $zero, 0
    li    $v0, 10
    syscall
"

#guard (convert demoRules branchInto.code).2 == []

/-- A register jump anywhere: refused (its target is not known statically). -/
def withJr : Source := asm! "
.text
main:
    addiu $t2, $zero, 8
    mul   $t9, $a0, $t2
    addiu $t2, $zero, 0
    jr    $ra
    sll   $zero, $zero, 0
    li    $v0, 10
    syscall
"

#guard (convert demoRules withJr.code).2 == []

/-- **The converted `selectMul` ends as the original does**, for every postcondition and from every
entry state: an instance of the converter's correctness theorem, with nothing proved about this
program. -/
theorem selectMul_converted {P : AEnd → Prop} {a : AState} (he : Ends selectMul.code P a)
    (h0 : a.regs 0 = 0#32) (hpb : a.pb = none) (hpc : a.pc = selectMul.code.base) :
    Ends (convert demoRules selectMul.code).1 P a :=
  (convert_derives demoRules selectMul.code).ends he h0 hpb hpc

end Rewrite.Examples
