# load_misaligned.asm — the same load from 0x10010002, a misaligned word address. Release 6 lets
# hardware support misalignment (MD00086 Vol II-A Rev 6.06, LW, p.235: "Release 6 allows hardware to
# provide address misalignment support in lieu of requiring natural alignment"); the model's profile
# raises Address Error (AdEL, ExcCode 4) instead. NOT equivalent to load_aligned.asm: one run exits,
# the other takes an exception.
.text
main:
    lui   $t0, 0x1001
    lw    $t9, 2($t0)
    li    $v0, 10
    syscall
