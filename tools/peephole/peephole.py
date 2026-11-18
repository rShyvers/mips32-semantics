#!/usr/bin/env python3
"""peephole.py -- a prototype MIPS32 Release 6 peephole optimizer (UNTRUSTED).

The optimizer is deliberately not trusted: every output is checked by translation validation
(`validate.py`, which drives `EquivCheck --prove`), and an output that does not reach a kernel-checked
proof is rejected and the original kept.

Input: one assembly function (one `.text`, labels, one exit `li $v0, 10; syscall` at the end) with an
interface header:
    # equiv: <EquivCheck flags: --in/--out/--mem-in/--mem-out>
    # scratch: <registers the caller allows to be clobbered>
Modes (what the optimizer believes it may change):
    strict (default): every register but the declared scratch is live at the exit;
                      temporaries come from the scratch list.
    lax:              only the declared --out registers are live at the exit (the reading of
                      "same outputs" that EquivCheck's default observation proves); temporaries are
                      any register the function does not mention (callee-saved $s* first).
Unsafe switches (to show the validator catches them): --unsafe-dce (deletes dead trapping
instructions and loads), --naive-forbidden (no nop in a compact branch's forbidden slot).

Usage: peephole.py IN.asm [-o OUT.asm] [--mode strict|lax] [--unsafe-dce] [--naive-forbidden]
       [--passes p1,p2,...] [--log]
"""
import argparse
import re
import sys

REGS = ["zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
        "t7", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp",
        "fp", "ra"]


def reg(tok):
    t = tok.strip().lstrip("$")
    if t.isdigit():
        return REGS[int(t)]
    return t


R3 = {"addu", "subu", "and", "or", "xor", "nor", "slt", "sltu", "mul", "muh", "mulu", "muhu", "div",
      "mod", "divu", "modu", "seleqz", "selnez", "add", "sub", "sllv", "srlv", "srav", "rotrv"}
R2I = {"sll", "srl", "sra", "rotr", "addiu", "slti", "sltiu", "andi", "ori", "xori", "aui", "addi"}
R2 = {"move", "seb", "seh", "clz", "clo", "bitswap", "wsbh", "negu", "not"}
TRAPPING = {"add", "sub", "addi"}
LOADS = {"lw", "lb", "lbu", "lh", "lhu"}
STORES = {"sw", "sb", "sh"}
DELAY_BR2 = {"beq", "bne"}
DELAY_BR1 = {"beqz", "bnez", "bgez", "bltz", "blez", "bgtz"}
DELAY_J = {"b", "j"}
COMPACT_COND = {"beqc", "bnec", "beqzc", "bnezc", "bgezc", "bltzc", "blezc", "bgtzc", "bltc", "bgec",
                "bltuc", "bgeuc", "bovc", "bnvc"}
COMPACT_UNCOND = {"bc", "jic", "jrc", "balc", "jialc"}
CTI = DELAY_BR2 | DELAY_BR1 | DELAY_J | COMPACT_COND | COMPACT_UNCOND | {"jr", "jal", "jalr", "bal"}


class Ins:
    def __init__(self, op, args, labels=None):
        self.op, self.args, self.labels = op, list(args), list(labels or [])

    def text(self):
        s = "".join(f"{l}:\n" for l in self.labels)
        if self.op is None:
            return s
        a = ", ".join(self.args)
        return s + f"    {self.op:<6}{(' ' + a) if a else ''}\n"

    def regs_of(self, idx):
        return [reg(self.args[i]) for i in idx]

    def mem_base(self, i):
        m = re.match(r".*\((.*)\)", self.args[i])
        return reg(m.group(1)) if m else None

    def defs(self):
        o = self.op
        if o in R3 or o in R2I or o in R2 or o in {"lui", "li", "lsa"} or o in LOADS:
            return {reg(self.args[0])} - {"zero"}
        if o in {"jal", "bal", "balc", "jialc"}:
            return {"ra"}
        return set()

    def uses(self):
        o = self.op
        if o in R3 or o == "lsa":
            return set(self.regs_of([1, 2]))
        if o in R2I or o in R2:
            return set(self.regs_of([1]))
        if o in LOADS:
            return {self.mem_base(1)}
        if o in STORES:
            return {reg(self.args[0]), self.mem_base(1)}
        if o in DELAY_BR2 or o in {"beqc", "bnec", "bltc", "bgec", "bltuc", "bgeuc", "bovc", "bnvc"}:
            return set(self.regs_of([0, 1]))
        if o in DELAY_BR1 or o in {"beqzc", "bnezc", "bgezc", "bltzc", "blezc", "bgtzc", "jr", "jrc"}:
            return set(self.regs_of([0]))
        if o == "syscall":
            return {"v0", "a0", "a1", "a2", "a3"}
        return set()

    def is_nop(self):
        return self.op == "nop" or (self.op == "sll" and [reg(a) for a in self.args[:2]] == ["zero", "zero"])

    def target(self):
        return self.args[-1] if self.op in CTI and self.op not in {"jr", "jrc"} else None


def parse(text):
    header, body, labels = [], [], []
    for line in text.splitlines():
        s = line.split("#", 1)[0].strip()
        if not body and not labels and (not s or line.lstrip().startswith("#")):
            header.append(line)
            continue
        while True:
            m = re.match(r"^([A-Za-z_][\w.]*):\s*(.*)$", s)
            if not m:
                break
            labels.append(m.group(1))
            s = m.group(2)
        if not s:
            continue
        if s.startswith("."):
            body.append(Ins("." + s[1:].split()[0], s.split()[1:], labels) if False else Ins(None, [], labels))
            body[-1].directive = s
            labels = []
            continue
        parts = s.split(None, 1)
        args = [a.strip() for a in parts[1].split(",")] if len(parts) > 1 else []
        body.append(Ins(parts[0], args, labels))
        labels = []
    if labels:
        body.append(Ins(None, [], labels))
    return header, body


def render(header, body):
    out = "\n".join(header) + "\n"
    for i in body:
        if getattr(i, "directive", None):
            out += "".join(f"{l}:\n" for l in i.labels) + i.directive + "\n"
        else:
            out += i.text()
    return out


class Opt:
    def __init__(self, header, body, mode, unsafe_dce, naive_forbidden, log):
        self.h, self.b, self.mode = header, body, mode
        self.unsafe_dce, self.naive_forbidden, self.log = unsafe_dce, naive_forbidden, log
        flags = " ".join(l.split("equiv:", 1)[1] for l in header if "equiv:" in l)
        self.outs = set(re.findall(r"--out\s+\$?(\w+)", flags))
        sc = " ".join(l.split("scratch:", 1)[1] for l in header if "scratch:" in l)
        self.scratch = [reg(r) for r in sc.split()]
        if mode == "strict":
            self.live_out = set(REGS[1:]) - set(self.scratch)
        else:
            self.live_out = set(self.outs) | {"v0"}
        self.applied = []

    def note(self, what):
        self.applied.append(what)

    def code(self):
        return [i for i in self.b if i.op is not None]

    def label_refs(self, lab):
        return sum(1 for i in self.b if i.op is not None and i.target() == lab)

    def read_anywhere(self, r):
        return any(r in i.uses() for i in self.b if i.op is not None)

    def dead_after(self, k, r):
        """`r` is dead after body[k] (conservative: at a label or a control transfer, `r` is live if it
        is live at the exit or read anywhere in the function)."""
        if r == "zero":
            return True
        for j in range(k + 1, len(self.b)):
            i = self.b[j]
            if i.labels or (i.op in CTI):
                if i.op in CTI and r in i.uses():
                    return False
                return not (r in self.live_out or self.read_anywhere(r))
            if i.op is None:
                continue
            if r in i.uses():
                return False
            if r in i.defs():
                return True
        return r not in self.live_out

    def next_code(self, k):
        for j in range(k + 1, len(self.b)):
            if self.b[j].op is not None:
                return j
        return None

    def in_slot(self, k):
        """body[k] is a delay slot or a forbidden slot (the previous instruction is a CTI with one)."""
        for j in range(k - 1, -1, -1):
            if self.b[j].op is not None:
                return self.b[j].op in (DELAY_BR2 | DELAY_BR1 | DELAY_J | COMPACT_COND | {"jr", "jal", "jalr", "bal"})
        return False

    def temps(self, avoid, n):
        if self.mode == "strict":
            pool = [r for r in self.scratch if r not in avoid]
        else:
            mentioned = {reg(a) for i in self.b if i.op for a in i.args if re.fullmatch(r"\$?\w+", a)}
            pool = [r for r in ["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t7", "t6"]
                    if r not in mentioned and r not in avoid and r not in self.outs]
        return pool[:n] if len(pool) >= n else None

    # ---------------- passes ----------------
    def p_strength(self):
        ch = False
        for k, i in enumerate(self.b):
            n = self.next_code(k)
            if i.op != "li" or n is None or self.b[n].labels:
                continue
            m = self.b[n]
            t = reg(i.args[0])
            try:
                c = int(i.args[1], 0)
            except ValueError:
                continue
            if m.op != "mul":
                continue
            d, a, b = m.regs_of([0, 1, 2])
            if a == t and b != t:
                a, b = b, a
            if b != t or a == t:
                continue
            if c > 0 and c & (c - 1) == 0 and c > 1:
                self.b[n] = Ins("sll", [f"${d}", f"${a}", str(c.bit_length() - 1)], m.labels)
            elif c in (3, 5, 9, 17):
                self.b[n] = Ins("lsa", [f"${d}", f"${a}", f"${a}", str((c - 1).bit_length() - 1)], m.labels)
            else:
                continue
            self.note(f"strength: mul by {c} -> {self.b[n].op}")
            ch = True
        return ch

    def p_shiftpair(self):
        """sll t,a,k ; addu d,t,b -> lsa d,a,b,k   and   sll t,a,24|16 ; sra d,t,24|16 -> seb/seh d,a."""
        ch = False
        for k, i in enumerate(self.b):
            n = self.next_code(k)
            if i.op != "sll" or i.is_nop() or n is None or self.b[n].labels:
                continue
            t, a = i.regs_of([0, 1])
            sh = int(i.args[2], 0)
            m = self.b[n]
            if t == a:
                continue
            new = None
            if m.op == "addu" and 1 <= sh <= 4:
                d, x, y = m.regs_of([0, 1, 2])
                other = y if x == t else x if y == t else None
                if other is not None and other != t and other != "zero":
                    new = Ins("lsa", [f"${d}", f"${a}", f"${other}", str(sh)], m.labels)
            if m.op == "sra" and reg(m.args[1]) == t and int(m.args[2], 0) == sh and sh in (16, 24):
                new = Ins("seb" if sh == 24 else "seh", [m.args[0], f"${a}"], m.labels)
            if new:
                self.b[n] = new
                self.note(f"shift pair -> {new.op}")
                ch = True
        return ch

    def p_consts(self):
        ch = False
        for k, i in enumerate(self.b):
            n = self.next_code(k)
            if n is None or self.b[n].labels or i.op is None:
                continue
            m = self.b[n]
            if i.op == "lui" and m.op == "ori" and reg(m.args[0]) == reg(m.args[1]) == reg(i.args[0]):
                hi, lo = int(i.args[1], 0), int(m.args[2], 0)
                if lo == 0:
                    self.b[n] = Ins(None, [], m.labels)
                    self.note("consts: drop ori 0")
                    ch = True
                elif hi == 0:
                    self.b[k] = Ins(None, [], i.labels)
                    self.b[n] = Ins("ori", [m.args[0], "$zero", m.args[2]], m.labels)
                    self.note("consts: lui 0 + ori -> ori")
                    ch = True
            elif i.op == "addiu" and m.op == "addiu" and reg(m.args[0]) == reg(m.args[1]) == reg(i.args[0]):
                v = int(i.args[2], 0) + int(m.args[2], 0)
                if -32768 <= v <= 32767:
                    self.b[k] = Ins(None, [], i.labels)
                    self.b[n] = Ins("addiu", [m.args[0], i.args[1], str(v)], m.labels)
                    self.note("consts: fold addiu")
                    ch = True
        return ch

    def p_cleanup(self):
        ch = False
        for k, i in enumerate(self.b):
            if i.op is None:
                continue
            self_move = (i.op == "move" and reg(i.args[0]) == reg(i.args[1])) or \
                (i.op in ("addu", "or") and reg(i.args[0]) == reg(i.args[1]) and reg(i.args[2]) == "zero")
            nop = i.is_nop() and not self.in_slot(k)
            if self_move or nop:
                self.b[k] = Ins(None, [], i.labels)
                self.note("cleanup: " + ("self move" if self_move else "nop"))
                ch = True
        return ch

    def p_dce(self):
        ch = False
        for k, i in enumerate(self.b):
            if i.op is None or i.op in CTI or i.op in STORES or i.op == "syscall" or self.in_slot(k):
                continue
            if (i.op in TRAPPING or i.op in LOADS) and not self.unsafe_dce:
                continue
            ds = i.defs()
            if len(ds) == 1 and self.dead_after(k, next(iter(ds))):
                self.b[k] = Ins(None, [], i.labels)
                self.note(f"dce: {i.op} {next(iter(ds))}")
                ch = True
        return ch

    def p_select(self):
        """move rd,X ; beq|bne c,$zero,L ; nop ; move rd,Y ; L:  ->  seleqz/selnez."""
        ch = False
        code = [k for k, i in enumerate(self.b) if i.op is not None]
        for idx in range(len(code) - 4):
            k0, k1, k2, k3, k4 = code[idx:idx + 5]
            i0, i1, i2, i3, i4 = (self.b[k] for k in (k0, k1, k2, k3, k4))
            if not (i0.op == "move" and i1.op in ("beq", "bne", "beqz", "bnez") and i2.is_nop()
                    and i3.op == "move" and not i1.labels and not i2.labels and not i3.labels):
                continue
            ops = i1.regs_of([0, 1]) if i1.op in ("beq", "bne") else [reg(i1.args[0]), "zero"]
            if "zero" not in ops or ops == ["zero", "zero"]:
                continue
            c = ops[0] if ops[1] == "zero" else ops[1]
            lab = i1.args[-1]
            if lab not in i4.labels and not any(lab in self.b[j].labels for j in range(k3 + 1, k4 + 1)):
                continue
            if self.label_refs(lab) != 1:
                continue
            rd, X = i0.regs_of([0, 1])
            rd2, Y = i3.regs_of([0, 1])
            if rd != rd2 or rd == c or X == rd:
                continue
            if i1.op in ("beq", "beqz"):     # rd = (c == 0) ? X : Y
                p_eq, p_ne = X, Y
            else:                            # rd = (c != 0) ? X : Y
                p_eq, p_ne = Y, X
            if p_ne == "zero":
                new = [Ins("seleqz", [f"${rd}", f"${p_eq}", f"${c}"])]
            elif p_eq == "zero":
                new = [Ins("selnez", [f"${rd}", f"${p_ne}", f"${c}"])]
            else:
                tm = self.temps({rd, c, X, Y}, 2)
                if tm is None:
                    continue
                s1, s2 = tm
                new = [Ins("seleqz", [f"${s1}", f"${p_eq}", f"${c}"]),
                       Ins("selnez", [f"${s2}", f"${p_ne}", f"${c}"]),
                       Ins("or", [f"${rd}", f"${s1}", f"${s2}"])]
            new[0].labels = i0.labels
            self.b[k0] = new[0]
            for k in (k1, k2, k3):
                self.b[k] = Ins(None, [], [])
            self.b[k1:k1] = new[1:]
            self.note(f"select -> {'/'.join(x.op for x in new)}")
            return True
        return ch

    def p_compact(self):
        for k, i in enumerate(self.b):
            if i.op not in (DELAY_BR2 | DELAY_BR1 | DELAY_J) and not (i.op == "jr"):
                continue
            n = self.next_code(k)
            if n is None:
                continue
            d = self.b[n]
            if d.labels or d.op in CTI:
                continue
            if not d.is_nop():
                if d.defs() & i.uses():
                    continue
            # the compact form
            o = i.op
            if o in ("b", "j"):
                c = Ins("bc", [i.args[-1]])
            elif o == "jr":
                c = Ins("jrc", [i.args[0]])
            elif o in ("beq", "bne", "beqz", "bnez"):
                rs, rt = (i.regs_of([0, 1]) if o in ("beq", "bne") else [reg(i.args[0]), "zero"])
                eq = o in ("beq", "beqz")
                if rs == rt:
                    c = Ins("bc", [i.args[-1]]) if eq else None
                elif "zero" in (rs, rt):
                    r = rs if rt == "zero" else rt
                    c = Ins("beqzc" if eq else "bnezc", [f"${r}", i.args[-1]])
                else:
                    c = Ins("beqc" if eq else "bnec", [f"${rs}", f"${rt}", i.args[-1]])
            else:
                r = reg(i.args[0])
                if r == "zero":
                    continue
                c = Ins(o + "c", [f"${r}", i.args[-1]])
            if c is not None:
                c.labels = i.labels
            hoisted = None if d.is_nop() else Ins(d.op, d.args, [])
            seq = ([hoisted] if hoisted else []) + ([c] if c else [])
            if hoisted and c:
                hoisted.labels, c.labels = c.labels, []
            if not seq:
                seq = [Ins(None, [], i.labels)]
            self.b[n] = Ins(None, [], [])
            self.b[k:k + 1] = seq
            if c is not None and c.op in COMPACT_COND and not self.naive_forbidden:
                nn = self.next_code(k + len(seq) - 1)
                if nn is not None and (self.b[nn].op in CTI):
                    self.b[k + len(seq):k + len(seq)] = [Ins("nop", [])]
            self.note(f"compact: {o} -> {c.op if c else 'deleted'}" + (" (slot hoisted)" if hoisted else ""))
            return True
        return False

    def run(self, passes):
        table = {"strength": self.p_strength, "shiftpair": self.p_shiftpair, "consts": self.p_consts,
                 "select": self.p_select, "dce": self.p_dce, "cleanup": self.p_cleanup,
                 "compact": self.p_compact}
        for _ in range(200):
            changed = False
            for p in passes:
                while table[p]():
                    changed = True
                    self.b = [i for i in self.b if i.op is not None or i.labels or getattr(i, "directive", None)]
            if not changed:
                break
        # merge label-only items into the next instruction
        out, pend = [], []
        for i in self.b:
            if i.op is None and not getattr(i, "directive", None):
                pend += i.labels
                continue
            i.labels = pend + i.labels
            pend = []
            out.append(i)
        if pend:
            out.append(Ins(None, [], pend))
        self.b = out


ALL = "strength,shiftpair,consts,select,dce,cleanup,compact"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("-o", "--out")
    ap.add_argument("--mode", default="strict", choices=["strict", "lax"])
    ap.add_argument("--unsafe-dce", action="store_true")
    ap.add_argument("--naive-forbidden", action="store_true")
    ap.add_argument("--passes", default=ALL)
    ap.add_argument("--log", action="store_true")
    a = ap.parse_args()
    h, b = parse(open(a.src).read())
    o = Opt(h, b, a.mode, a.unsafe_dce, a.naive_forbidden, a.log)
    o.run(a.passes.split(","))
    h2 = list(h) + [f"# optimized by tools/peephole/peephole.py --mode {a.mode}: " + "; ".join(o.applied)]
    txt = render(h2, o.b)
    if a.out:
        open(a.out, "w").write(txt)
    else:
        sys.stdout.write(txt)
    if a.log:
        print("\n".join(o.applied), file=sys.stderr)


if __name__ == "__main__":
    main()
