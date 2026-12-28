#!/usr/bin/env python3
"""The two nonlocal cases in NormalProgramme.Console.lower.

A tick changes the controller of a wire by actual local exchange. A
two-site fine measurement is a pair of local circuits with a predeployed
bank. It leaves the two data outputs at their own stations. Its four
pointer bits are read in the commuting terminal algebra. No crossed
quantum operation or joint access to a pair of private halves is used.

The formal parameters are the site in the formation block, the two
data cells of the fine call and the distinct descending bank address
in Console.private_banks. The independent diagonal bank weights are
Console.supply. Operate the internal Hermitian stages at their exact
nominal areas as in Console.local_action, with an error budget also
available for the decoded physical substitutions. Idle slots use
identity. Console.whole_history composes all nominal matrix entries.
"""
from collections import Counter
from dataclasses import replace
from itertools import product

if __package__:
    from . import check_normal_readout_execution as nf
else:
    import check_normal_readout_execution as nf

m, old, require, bits, Step = nf.m, nf.old, nf.require, nf.bits, nf.Step
FINAL = nf.ORDER + ("a", "a.flag")
RAILS = ("a", "b") + nf.BANK
RECORD = tuple(q+".seen" for q in nf.BANK)


def compile_steps(steps):
    rows, logical = [], []
    for s in steps:
        block = tuple(m.lower(s))
        logical.append(m.decode(s, block))
        rows.extend(block)
    return rows, logical


def final_check(steps):
    rows, word = compile_steps(steps)
    require(tuple(s.window for s in word) ==
            tuple("send."+q for q in FINAL for _ in range(3)), "incomplete calendar")
    used = set()
    for j, q in enumerate(FINAL):
        block = word[3*j:3*j+3]
        require(tuple(block) == tuple(m.load("send."+q, nf.IN[q], q)), "wrong owner")
        labels = {q, nf.IN[q]}
        require(not used.intersection(labels), "owner repeated")
        used |= labels
        nf.all_columns(q, block)
        require(all(r.rule == "spin" and not r.field and set(r.wires) <= labels
                    for r in rows[141*j:141*(j+1)]), "nonlocal transfer")
    slots = nf.dated(rows)
    require(nf.formation_rule(rows[:564], slots[:564]) == (423, 141), "bank rule")
    # The symbolic body at F can be omitted or instantiated in order
    # at every fresh index by NormalProgrammeWord.repeat_cell and whole.
    require(used <= set(nf.INITIAL["late"]) | set(FINAL), "unknown inlet")
    space = frozenset(nf.INITIAL["late"]) | set(FINAL)
    spaces = [space] * (len(rows)+1)
    t = m.Expressions()
    stages = m.emit(t, rows, slots, spaces)
    for k in range(len(FINAL)+1):
        receivers = FINAL[:k] + ("ref", "diary.ref")
        counts = nf.derive(t, stages, rows, slots, spaces, (141*k, receivers))
        require(counts == Counter(gate=141*k), "wrong stop")
    require(rows[:564] == nf.expand("late")[0], "late source drift")
    return len(rows)


def fine():
    yield from nf.deploy()
    for site in ("a", "b"):
        window = site+".fine"
        for s in tuple(m.wing(site))[:4]:
            yield replace(s, window=window)
        for q, r in zip(nf.BANK, RECORD):
            if q[0] == site:
                yield Step(window, "new", (r,))
                yield Step(window, "CX", (q, r))


def checked_fine():
    rows, word = compile_steps(fine())
    require(word[:4] == [Step("preflight", "new", (w,)) for w in nf.BANK], "bad bank")
    require(tuple(map(m.data_gate, word[4:8])) == old.PREPARE, "bad deployment")
    for j, site in enumerate(("a", "b")):
        wing = word[8+8*j:16+8*j]
        require(tuple(map(m.data_gate, wing[:4])) == old.wing(j), "bad local column")
        require(all(q[0] == site for s in wing for q in s.wires), "wrong station")
        require(wing[4:] == [s for q, r in zip(nf.BANK, RECORD) if q[0] == site
                             for s in (Step(site+".fine", "new", (r,)),
                                       Step(site+".fine", "CX", (q, r)))], "wrong Z")
    require(len(word) == 24 and len(rows) == 520 and
            Counter(s.op for s in word) == Counter(new=8, H=6, CX=10), "fine price")
    slots = nf.dated(rows)
    present = frozenset(("a", "b", "ref", "a.flag", "b.flag", "DF", "pool", "private"))
    spaces = [present]
    for r in rows:
        if r.rule == "blank":
            q, = r.wires
            require(q not in present, "reused bank")
            present |= {q}
        else:
            require(r.rule == "spin" and set(r.wires) <= present and
                    set(r.wires) <= set(RAILS+RECORD) and not r.field, "wrong operands")
        spaces.append(present)
    t = m.Expressions()
    stages = m.emit(t, rows, slots, spaces)
    bill = nf.derive(t, stages, rows, slots, spaces, (len(rows), RAILS[:2]+RECORD+("ref",)))
    require(bill == Counter(blank=8, gate=512), "wrong fine change")
    # The two flags do not participate. For a fixed bank column the
    # four Z copies are a permutation even on a wrong pointer pattern.
    for q in bits(4):
        outputs = {tuple(old.cx_column(x, y) for x, y in zip(q, b)) for b in bits(4)}
        require(outputs == set(bits(4)), "lost wrong patterns")
        require(tuple(old.cx_column(x, 0) for x in q) == q, "receipt")
    # All columns, including non-ready banks, in all 70 local orders.
    old.parity({r: old.handler(r) for r in bits(6)})
    # Entries are integers scaled by eight. The four-bit primitive
    # is exactly half the parity projector with no flag projector.
    columns = {ab: old.simulate(ab, old.ZERO, old.wing(0)+old.wing(1)) for ab in bits(2)}
    for xi, ab, cd in product(bits(4), bits(2), bits(2)):
        za, zb, xa, xb = xi
        good = ab[0] ^ ab[1] == za ^ zb == cd[0] ^ cd[1]
        entry = 2 * (-1)**((xa ^ xb) * (ab[0] ^ cd[0])) if good else 0
        require(columns[ab].get(cd+xi, 0) == entry, "fine support")
    # This leaves B live. Check the subsequent native H on its output
    # ket, before squaring, without conditioning on a parity.
    seen = 0
    for ab, col in columns.items():
        new = old.apply_gate(col, ("H", 1, None))
        seen += new != col
        for xi, cd in product(bits(4), bits(2)):
            want = sum((-1)**(cd[1]*b) * old.fine_entry(ab, (cd[0], b), xi+(0, 0), (0, 0))
                       for b in (0, 1))
            require(new.get(cd+xi, 0) == want, "native-after-fine")
    require(seen == 4, "inert post-data")
    return len(rows)


def check():
    steps = list(nf.releases(FINAL))
    full = final_check(steps)
    for j in (4, 5):
        nf.reject(lambda: final_check(steps[:3*j]+steps[3*j+3:]), "incomplete calendar")
    wrong = steps[:12] + list(m.load("send.a", "b.out", "a")) + steps[15:]
    nf.reject(lambda: final_check(wrong), "wrong owner")
    return {"one formation and five fixed releases": full, "one private fine": checked_fine()}


if __name__ == "__main__":
    print(check())
