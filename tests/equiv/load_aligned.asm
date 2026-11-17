# load_aligned.asm — $t9 = the word at 0x10010000.
.text
main:
    lui   $t0, 0x1001
    lw    $t9, 0($t0)
    li    $v0, 10
    syscall
