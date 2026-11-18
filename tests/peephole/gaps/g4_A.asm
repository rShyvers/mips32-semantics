# g4_A.asm — store a0 at 0x10010000, then the trapping add.
.text
main:
    lui   $t0, 0x1001
    sw    $a0, 0($t0)
    add   $t9, $a0, $a1
    li    $v0, 10
    syscall
