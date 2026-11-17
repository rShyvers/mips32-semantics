# memcpy4_offbyone.asm — the classic off-by-one: the loop copies only 3 of the 4 words (the counter
# starts at n - 1). NOT equivalent to memcpy4_loop.asm: the last destination word is not written.
.text
main:
    lui   $t0, 0x1001            # source
    addiu $t1, $t0, 32           # destination
    addiu $t3, $zero, 3          # words left: one too few
loop:
    beq   $t3, $zero, done
    sll   $zero, $zero, 0
    lw    $t2, 0($t0)
    sw    $t2, 0($t1)
    addiu $t0, $t0, 4
    addiu $t1, $t1, 4
    addiu $t3, $t3, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
