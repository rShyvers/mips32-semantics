# abs_branchless.asm — $t9 = |$a0| without a branch: m = a0 >> 31 (all ones if negative),
# (a0 ^ m) - m.
.text
main:
    sra   $t0, $a0, 31
    xor   $t1, $a0, $t0
    subu  $t9, $t1, $t0
    li    $v0, 10
    syscall
