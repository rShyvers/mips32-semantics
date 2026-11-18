# strength_pointer.asm — $t9 = the address of word $a1 of the array at $a0, by strength reduction:
# the pointer steps by 4, $a1 times ($a1 read as unsigned). Equivalent to strength_index.asm.
.text
main:
    addu  $t9, $a0, $zero        # p = a0
    addu  $t0, $a1, $zero        # n = a1, the counter
loop:
    beq   $t0, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $t9, 4            # p = p + 4
    addiu $t0, $t0, -1
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
