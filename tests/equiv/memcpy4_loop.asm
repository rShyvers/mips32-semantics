# memcpy4_loop.asm — copy the 4 words at 0x10010000 to 0x10010020, with a loop.
# Input: both regions. Output: the destination region (16 bytes).
.text
main:
    lui   $t0, 0x1001            # source
    addiu $t1, $t0, 32           # destination
    addiu $t3, $zero, 4          # words left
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
