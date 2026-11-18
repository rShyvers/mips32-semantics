# g1_A.asm — $t9 = a0 + a1.
.text
main:
    addu  $t9, $a0, $a1
    li    $v0, 10
    syscall
