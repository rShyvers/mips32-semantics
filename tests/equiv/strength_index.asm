# strength_index.asm — $t9 = the address of word $a1 of the array at $a0, by stepping an index:
# i = 0, 1, …, $a1 ($a1 read as unsigned), p = $a0 + (i << 2). Equivalent to strength_pointer.asm.
.text
main:
    addu  $t0, $zero, $zero      # i = 0
    addu  $t9, $a0, $zero        # p = a0
loop:
    beq   $t0, $a1, done
    sll   $zero, $zero, 0
    addiu $t0, $t0, 1            # i = i + 1
    sll   $t1, $t0, 2            # t1 = i * 4
    addu  $t9, $a0, $t1          # p = a0 + i * 4
    beq   $zero, $zero, loop
    sll   $zero, $zero, 0
done:
    li    $v0, 10
    syscall
