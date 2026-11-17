# max_branchless.asm — $t9 = max($a0, $a1) (signed) without a branch:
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
