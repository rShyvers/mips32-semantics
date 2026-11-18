# call_helper.asm — $t9 = 3 * $a0 + $a1, computing 3 * x in a helper called with JAL and returning
# with JR $ra (in Release 6, JALR with rd = 0). Equivalent to call_inlined.asm.
.text
main:
    j     start
    sll   $zero, $zero, 0
triple:                          # $v1 = 3 * $a0
    addu  $v1, $a0, $a0
    jr    $ra
    addu  $v1, $v1, $a0          # in the delay slot of the return
start:
    jal   triple
    sll   $zero, $zero, 0
    addu  $t9, $v1, $a1
    li    $v0, 10
    syscall
