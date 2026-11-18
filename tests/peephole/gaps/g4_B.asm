# g4_B.asm — the trapping add first, then the store (a store moved past a possible trap).
.text
main:
    lui   $t0, 0x1001
    add   $t9, $a0, $a1
    sw    $a0, 0($t0)
    li    $v0, 10
    syscall
