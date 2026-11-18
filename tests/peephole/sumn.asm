# sumn.asm — $t9 = a0 * a1 by repeated addition (a1 in [0,1000]), delay-slot loop.
# equiv: --in a0:i32 --in a1:u32[0,1000] --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    move  $t9, $zero
    move  $t0, $a1
loop:
    beq   $t0, $zero, done
    nop
    addu  $t9, $t9, $a0
    addiu $t0, $t0, -1
    b     loop
    nop
done:
    li    $v0, 10
    syscall
