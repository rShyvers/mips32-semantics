# g1_B.asm — $t9 = a0 + a1, computed through the callee-saved $s0 (clobbered, not restored).
.text
main:
    addu  $s0, $a0, $a1
    move  $t9, $s0
    li    $v0, 10
    syscall
