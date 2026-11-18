# g2_B.asm — store a0 at 0x10010000, and also (unexpectedly) at 0x10010040.
.text
main:
    lui   $t0, 0x1001
    sw    $a0, 0($t0)
    sw    $a0, 64($t0)
    li    $v0, 10
    syscall
