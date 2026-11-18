# g2_A.asm — store a0 at 0x10010000.
.text
main:
    lui   $t0, 0x1001
    sw    $a0, 0($t0)
    li    $v0, 10
    syscall
