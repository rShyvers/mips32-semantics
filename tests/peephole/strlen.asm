# strlen.asm — $t9 = the length of the NUL-terminated string in the 16 bytes at 0x10010000
# (16 if no NUL), a loop whose trip count depends on memory contents.
# equiv: --mem-in 0x10010000:4 --out t9
# scratch: t0 t1 t2 t3 at
.text
main:
    lui   $t0, 0x1001
    move  $t9, $zero
    li    $t2, 16
loop:
    beq   $t9, $t2, done
    nop
    addu  $t1, $t0, $t9
    lbu   $t1, 0($t1)
    beq   $t1, $zero, done
    nop
    addiu $t9, $t9, 1
    b     loop
    nop
done:
    li    $v0, 10
    syscall
