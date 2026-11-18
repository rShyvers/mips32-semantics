# checksum.asm — $t9 = the xor-rotate checksum of the 8 words at 0x10010000 (constant trip count).
# equiv: --mem-in 0x10010000:8 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    lui   $t0, 0x1001
    li    $t1, 8
    move  $t9, $zero
loop:
    lw    $t2, 0($t0)
    sll   $t3, $t9, 1
    srl   $t9, $t9, 31
    or    $t9, $t9, $t3
    xor   $t9, $t9, $t2
    addiu $t0, $t0, 4
    addiu $t1, $t1, -1
    bne   $t1, $zero, loop
    nop
    li    $v0, 10
    syscall
