# g3_A.asm — s0 += 1, then the trapping add t9 = a0 + a1.
.text
main:
    addiu $s0, $s0, 1
    add   $t9, $a0, $a1
    li    $v0, 10
    syscall
