# switch.asm — small switch: a0 = 0 -> a1+a2, 1 -> a1-a2, 2 -> a1&a2, else a1|a2; result in t9.
# equiv: --in a0:i32 --in a1:i32 --in a2:i32 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    beq   $a0, $zero, case0
    nop
    li    $t0, 1
    beq   $a0, $t0, case1
    nop
    li    $t0, 2
    beq   $a0, $t0, case2
    nop
    or    $t9, $a1, $a2
    b     done
    nop
case0:
    addu  $t9, $a1, $a2
    b     done
    nop
case1:
    subu  $t9, $a1, $a2
    b     done
    nop
case2:
    and   $t9, $a1, $a2
done:
    li    $v0, 10
    syscall
