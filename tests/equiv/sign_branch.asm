# sign_branch.asm — $t9 = sign($a0): -1, 0 or 1, with branches.
.text
main:
    addiu $t9, $zero, 0
    beq   $a0, $zero, done
    sll   $zero, $zero, 0
    addiu $t9, $zero, 1
    bgez  $a0, done
    sll   $zero, $zero, 0
    addiu $t9, $zero, -1
done:
    li    $v0, 10
    syscall
