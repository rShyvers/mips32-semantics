# g3_B.asm — the same two instructions, scheduled the other way round (the add first).
.text
main:
    add   $t9, $a0, $a1
    addiu $s0, $s0, 1
    li    $v0, 10
    syscall
