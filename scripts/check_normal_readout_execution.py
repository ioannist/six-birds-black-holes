#!/usr/bin/env python3
"""Finite execution at the normal-flux cuts, in NormalProgramme.Chain.

Reuse the local occupied-cell compiler and the exact six-bit apparatus.
This carrier has internal SWAPs and a fixed serial DF acquisition. It
has no outgoing tagged radiation slots. 'field' in a producer designates
a comparison on a full normal state, with its remaining suffix in place.
Only those physical comparisons and the normal coefficient limits use
the field realization. No Green function is evaluated by this script.

Interpretation of the generated expressions in the finite calculation
--------------------------------------------------------------------
The orbitals -1,0,1 here are three finite local labels. The processor
may perform any isolated Hermitian operation on them (the compensated
mass calculation is Powered.internal). P*P/ζ internally can use ζ=1.
Use exactly the occupied compiler's finite matrices and signed angles,
including the three visits and the passive free phases on the other
labels. No matched geometry, passive radiation bank or pure output
cell is needed. A link is the physical P*X overlap on a newly prepared
diagonal target, followed by its local S. Set compensated twirls at
their exact nominal area. All other errors are independent within
the indicated guards. Use OccupiedWindows on proper windows inside
the actual deployment schedule. Every inactive programme block may
use the compensated identity.

At a finite reference cutoff, the address of a slot is its window and
index. Each chart is the named tensor product (with all unused factors
in private); a local frame packs these factors in reference/active order.
The compression of a physical suffix to that inlet is Restricted.finite.
As in m.emit, an active field call returns the indicated laboratory
product on the reached sector. Use Chain.field there with the actual
path on the pulled-back full observable and the gain of that path.
For a pair of selectors the path traverses both contacts. 'expand'
and 'associate' are equalities of matrix products, not new pulses.
Chain.vary then uses Issued.choose, Issued.receive or PassiveTours.passive.
The same slot appears in both expressions. In particular X L1 L0 is
compared at the original input of L0. The whole reached success sector
of receive has number zero or one; the failure arm passes through.
The two representatives for overflow in producer_columns encode the
equality partition of arbitrary high ket and bra numbers.

The normal limit in Sequence is taken on each fixed visible matrix
element with this same command list and these same guards. The output
of the source list is σ, its ideal comparator is the filtered Resource.
The Bell expression reads the actual σ. Its comparator acts on that
same σ. The two early traces read it too. For the late trace the inlet
is the actual guarded Y' in Guarded.joint, including the complete
DF block and its original reference. Guarded.whole compares Y' to
the PAP reference Y on the full joint algebra. This difference is
debited separately from the downstream handoff. guard_common and NormalProgrammeWord.interchange justify
putting preparations and the fixed DF block on the input side of
the disjoint commands. F labels an arbitrary formation site. No factor of the Bell diary is prepared
again. In ORDER the symbol F is an indexed block: expand send.F in
original order, once per site. The zero and successor cases are checked
by NormalProgrammeWord.on_subset, whole and repeat_cell (reverse the
ordered list for foldr). formation_rule checks the body in the free
names F,held.F with arbitrary extra tensor factors and continuation.
The resulting visible bank is exactly the function component of mark.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product

if __package__:
    from . import check_matched_readout_execution as m
else:
    import check_matched_readout_execution as m

old, Step, require, bits = m.old, m.Step, m.require, m.bits
PORT = ("ref", "a.out", "b.out", "a.spin", "b.spin")
ORDER = ("b", "b.flag", "F", "D")
# Initially faithful holders. Existing contents go into private waste.
IN = {"a": "a.out", "a.flag": "a.spin", "b": "b.out", "b.flag": "b.spin",
      "F": "held.F", "D": "held.D"}
BANK = m.RECEIVERS[:4]
INITIAL = {
    "source": ("ref", "a.held", "b.held", "private"),
    "bell": PORT + ("a", "b", "a.flag", "b.flag", "private"),
    "bare": PORT + ("b", "b.flag", "private"),
    "late": PORT + ("diary.ref", "held.F", "held.D", "private") + ORDER,
}


def produce():
    yield Step("joint", "field", ("a.held", "b.held"), "ordered state and acquisition")
    for site in ("a", "b"):
        # The filter's last action is an exact internal twirl. The B
        # fallback uses the actual flag as its control, before twirling.
        name, f, u = site+".producer", site+".spin", site+".out"
        yield Step(name, "new", (f,))
        yield Step(name, "new", (u,))
        yield Step(name, "select", (site+".held", f))
        yield Step(name, "receive", (site+".held", f, u))
        if site == "b":
            yield Step(name, "CX", (f, u))
        yield Step(name, "twirl", ("coin."+f, f))


def deploy():
    # The four spins are fresh independent diagonal cells, with the
    # actual b/4 error. Prepare both pairs in the common past, then
    # let their halves co-move freely with their owners.
    for q in BANK:
        yield Step("preflight", "new", (q,))
    for u, v in (BANK[:2], BANK[2:]):
        yield Step("preflight", "H", (u,))
        yield Step("preflight", "CX", (u, v))


def releases(order):
    for w in order:
        yield from m.load("send."+w, IN[w], w)


def measure():
    yield from deploy()
    # Canonical Kraus indices at the already dephased port. There
    # is no new coin or contact. This is SourceFlagBlocks.remember.
    for site in ("a", "b"):
        yield Step("stopped", "seal", (site+".spin", "history."+site))
    yield from releases(("b", "b.flag", "a", "a.flag"))
    wings = tuple(tuple(m.wing(site)) for site in ("a", "b"))
    for part in ("parity", "flight", "unload"):
        for stream in wings:
            for s in stream:
                if s.window.endswith("."+part):
                    yield s
    yield from m.handler()


def catalogue(arm):
    if arm == "source":
        yield from produce()
    elif arm == "bell":
        yield from measure()
    else:
        for i, w in enumerate(ORDER, 1):
            yield from releases((w,))
            if arm == "bare" or i == 4:
                yield Step("after."+w, "mark", ORDER[:i])
            if arm == "bare" and i == 2:
                break


def all_columns(w, subword):
    # The same identity on every matrix unit, with arbitrary old
    # target indices j,l, including all correlations with the rest.
    m.transfer(subword, IN[w], w)
    require(len(subword) == 3, w)
    for i, j, k, l in bits(4):
        x = {IN[w]: (i, k), w: (j, l)}
        for s in subword:
            c, t = s.wires
            x[t] = tuple(old.cx_column(a, b) for a, b in zip(x[c], x[t]))
        require(x[w] == (i, k) and x[IN[w]] == (j, l), "warm handoff")


def check_nominal(arm, program):
    windows, order = defaultdict(list), []
    for s in program:
        if s.op != "mark":
            windows[s.window].append(s)
            if not order or order[-1] != s.window:
                order.append(s.window)
    if arm == "source":
        require(order == ["joint", "a.producer", "b.producer"], "producer order")
        require(windows["joint"] == [Step("joint", "field", ("a.held", "b.held"),
                                           "ordered state and acquisition")], "source")
        for a in ("a", "b"):
            steps = windows[a+".producer"]
            f = a+".spin"
            # Inspect the twirled flag by its canonical Kraus split.
            require(steps[-1] == Step(a+".producer", "twirl", ("coin."+f, f)), f)
            seal = Step(a+".producer", "seal", ("coin."+f, f, "history."+a))
            m.producer_columns(steps+[seal], a)
        require(old.reached_prefixes() == 4096, "lost a source coefficient")
        return
    owners = ORDER[:2] if arm == "bare" else ORDER
    if arm == "bell":
        owners = ORDER[:2] + ("a", "a.flag")
    for w in owners:
        all_columns(w, windows["send."+w])
    sent = ["send."+w for w in owners]
    if arm != "bell":
        require(order == sent, "wrong chronological release")
        # No earlier owner is exposed for another pulse. Form the
        # partial trace immediately at the marked physical prefix.
        sequence = []
        for i, w in enumerate(owners, 1):
            sequence.extend(windows["send."+w])
            if arm == "bare" or i == 4:
                sequence.append(Step("after."+w, "mark", ORDER[:i]))
        require(program == sequence, "wrong mark")
        return
    req = ["preflight", "stopped"] + sent
    req += [a+"."+p for p in ("parity", "flight", "unload") for a in ("a", "b")]
    require(order == req+["handler"], "wing order")
    front = windows["preflight"]
    require(front[:4] == [Step("preflight", "new", (w,)) for w in BANK] and
            tuple(map(m.data_gate, front[4:])) == old.PREPARE, "uncoupled front")
    require(windows["stopped"] == [Step("stopped", "seal", (a+".spin", "history."+a))
                                    for a in ("a", "b")], "wrong original flag")
    for i, a in enumerate(("a", "b")):
        q = windows[a+".parity"]
        require(tuple(map(m.data_gate, q[:4])) == old.wing(i), a)
        m.pointer_chain(q[4:] + windows[a+".flight"] + windows[a+".unload"], a)
    require(m.run_handler(windows["handler"]) == 128, "wrong parity result")
    # Independent evaluation of the emitted handler, and all 70
    # interleavings against the actual 64 complete Kraus blocks.
    old.parity({r: old.handler(r) for r in bits(6)})


def expand(arm):
    rows, marks, program = [], [], []
    for s in catalogue(arm):
        if s.op == "mark":
            marks.append((len(rows), s.wires))
            program.append(s)
            continue
        block = tuple(m.lower(s))
        program.append(m.decode(s, block))
        if s.window.endswith(".flight"):
            # A common guided trajectory of a degenerate pointer.
            # Internal evolution in its material frame is the identity.
            require(s.op == "field" and s.parameter == "guarded trajectory", s)
            block = (m.spin(s, s.wires, "compensated identity", Q(0), "carried bit"),)
            require(m.orbital_lines(block) == [("compensated identity", *s.wires)], s)
        rows.extend(block)
    check_nominal(arm, program)
    if not marks:
        marks = [(len(rows), PORT if arm == "source" else "records")]
    return rows, marks


def shape(arm, rows):
    # The private factor denotes the whole unused reference, including
    # every old output state, spent mode, field and thermal purifier.
    space = frozenset(INITIAL[arm])
    charts, reached, locked = [space], {}, set()
    for i, r in enumerate(rows):
        w = r.wires
        require(len(w) == len(set(w)), "alias")
        if r.rule in ("blank", "move"):
            require(len(w) == 1 and w[0] not in space, ("not fresh", r))
            reached[w[0]] = "zero" if r.rule == "blank" else "fair"
            space |= set(w)
        elif r.rule == "history":
            f, h = w
            require(f in space and h == "history."+f[0] and h not in space, r)
            space |= {h}
        else:
            require(set(w) <= space and not set(w).intersection(m.SOURCE), ("wrong operand", r))
        if r.rule == "labs":
            require(reached[w[1]] in ("zero", "selected so far"), r)
        if r.rule == "choose":
            reached[w[1]] = "selected so far"
        if r.rule == "receive":
            require(reached[w[1]] == "selected so far" and
                    reached[w[2]] in ("zero", "received so far"), r)
            reached[w[2]] = "received so far"
        for a in locked.intersection(w):
            require(m.fixes_bit(r, a), ("rewrote arrival", r))
        if r.generator == "P*X":
            require(rows[i-1].rule == "blank" and rows[i-1].wires == (w[1],), r)
            if w[1] in m.ARRIVALS:
                locked.add(w[1])
        charts.append(space)
    require(locked == (set(m.ARRIVALS) if arm == "bell" else set()), "lost arrival")
    return charts


def terminal(t, visible, space):
    if visible != "records":
        require(set(visible) <= space and len(set(visible)) == len(visible), "unavailable cut")
        return t.node("partial trace", visible, space - set(visible))
    target = ("ref", "a", "b", "a.flag", "b.flag")
    record = m.SOURCE + m.ARRIVALS + ("read",)
    require(set(record+target) <= space, "lost record")
    hidden = space - set(record+target)
    # Both SourceFlagBlocks.remember instruments give exactly the old
    # dephased blocks in every pre-existing reference matrix element.
    for i, j in product(bits(2), repeat=2):
        twirl = sum(Q((-1)**sum(x*(a+b) for x, a, b in zip(c, i, j)), 4) for c in bits(2))
        split = {s: twirl*(s == i)*(s == j) for s in bits(2)}
        require(sum(split.values()) == twirl == int(i == j) and split[i] == twirl, "refinement")
    branches, groups = {}, defaultdict(list)
    for s, r, y in product(bits(2), bits(6), (0, 1)):
        f = old.register(r)
        k = t.node("project and trace", tuple(zip(record, s+r+(y,))), target, hidden)
        branches[s, f, y] = k
        # Executed.counted, with the original historical outcomes.
        out = int(y and s == (0, 0))
        groups[f, out].append(k)
        accepted = bool(old.handler(r) and out)
        require(accepted == bool(s == (0, 0) and old.handler(r) and y), "provenance")
        if s == r[4:] and y == old.handler(r):
            require(out == y, "changed nominal appended bit")
    require(len(branches) == 512 and len(groups) == 128 and
            sorted(v for block in groups.values() for v in block) == sorted(branches.values()),
            "incomplete terminal")
    z = old.register((0,)*6)
    require(branches[(1, 0), z, 1] in groups[z, 0] and
            branches[(0, 0), z, 1] in groups[z, 1], "confused a faulty copy")
    return t.node("instrument", tuple((z, t.node("sum", *block)) for z, block in groups.items()))


def derive(t, stages, rows, slots, spaces, stop, possible_skip=None):
    """Build M backwards and evaluate both boundaries of every hybrid.

    A term (M, x) means deliver M x. Every reduction in the finite
    part is Chain.move, .field, .gate, .vary or .blank.
    possible_skip deliberately breaks the actual channel for a test.
    """
    end, mark = stop
    reader = terminal(t, mark, spaces[end])
    suffix = [None]*(end+1)
    suffix[end] = reader
    for i in reversed(range(end)):
        r = rows[i]
        e = m.channel(t, i, r, slots[i], spaces)
        if e is not None and i != possible_skip:
            reader = t.node("via" if not r.field and r.rule == "spin" else "prepend", e, reader)
        suffix[i] = reader
    ideal = stages[0].src
    value = t.call(reader, ideal)
    bill = Counter()
    for step in stages:
        i = step.row
        if i >= end:
            break
        require(step.src == ideal and value == t.call(suffix[i], step.src),
                ("not the preceding output", i))
        g = suffix[i+1]
        if step.channel is None:
            require(suffix[i] == g, i)
        else:
            kind, e, tail = t.terms[suffix[i]]
            require(tail == g and e == step.channel, ("suffix mismatch", i))
            require((kind == "via") == (step.links[0].method == "gate"), i)
            # run_prepend or run_via, using this very E and suffix.
            value = t.call(g, t.act(e, step.src))
        for link in step.links:
            left, right = link.ends(t)
            if link.method == "field":
                require(link.price and step.channel == link.real, i)
                # One variation for the pair of selector contacts with
                # their common finite graph bound, or one for the exchange
                # or inlet. No free truncation of the physical part.
                require(rows[i].rule in ("field", "labs", "receive"), rows[i])
                bill["field"] += 1
            elif link.method == "expand":
                _, k, active, ps = t.terms[link.real]
                require(i == k and ps == slots[i], i)
                right = t.act(active, link.seed)
                # Factor the simultaneous laboratory reference in
                # reverse multiplication order from the dated rows.
                nxt = (2, 1) if rows[i].rule == "labs" else (1,)
                for j in nxt:
                    d = rows[i+j]
                    b = d.generator[1]
                    a = t.node("lab", ("passive", i, b), d, (ps[b if b < 2 else 0],))
                    right = t.act(a, right)
            elif link.method == "associate":
                _, (_, flip, lab), _, _ = t.terms[link.real]
                left = t.act(flip, t.act(lab, link.seed))
                bill["vary"] += 1
            elif link.method == "move":
                require(left == right, i)
            else:
                require(link.method in ("gate", "vary", "blank"), i)
                bill[link.method] += 1
            require(value == t.call(g, left), ("broken endpoint", i, link.method))
            value = t.call(g, right)
        ideal = step.dst
        require(value == t.call(g, ideal), ("changed prefix", i))
    require(value == t.call(suffix[end], ideal), "did not reach the cut")
    # Verify the price again against the actual row syntax.
    want = Counter()
    for r in rows[:end]:
        if r.rule in ("field", "labs", "receive"):
            want["field"] += 1
        if r.rule in ("free", "receive", "choose"):
            want["vary"] += 1
        if r.rule == "spin":
            want["gate"] += 1
        if r.rule == "blank":
            want["blank"] += 1
    require(bill == want, ("lost substitution", bill, want))
    return bill


def reject(test, reason):
    try:
        test()
    except ValueError as exc:
        require(exc.args[0] == reason, (exc, reason))
        return
    raise ValueError(("false target passed", reason))


def dated(rows):
    # History refinement has no elapsed time or new operation. Charge
    # every other row, preserving its original index for comparisons.
    from dataclasses import replace
    scheduled = iter(m.date([r for r in rows if r.rule != "history"]))
    out = []
    for i, r in enumerate(rows):
        if r.rule == "history":
            out.append(())
        elif r.rule in ("free", "receive", "labs", "choose"):
            out.append(next(scheduled))
        else:
            p, = next(scheduled)
            out.append((replace(p, nominal=(i, r.area)),))
    require(next(scheduled, None) is None, "undated instruction")
    return out


def guard_common(arms):
    # The addresses of all common calls are window/local-index. The
    # list offsets in Pulse.nominal are arm-local syntax positions.
    def shared(arm):
        rows, ps = arms[arm]
        ans = []
        for i, (r, pulses) in enumerate(zip(rows, ps)):
            if r.step.window in ("send.b", "send.b.flag"):
                p, = pulses
                require(p.nominal == (i, r.area), p)
                ans.append((r, p.window, p.index, p.guard, p.bound))
        return ans
    require(shared("bare") == shared("bell") == shared("late") and shared("bare"),
            "different B installations")
    # The independent front factor commutes through the acquisition.
    # B stages occur before the serial DF contacts. Rewrite only those
    # disjoint factors, including for correlated density matrix units.
    pre = {w for r in arms["bell"][0] if r.step.window == "preflight" for w in r.wires}
    fixed = {w for r in arms["source"][0] for w in r.wires}
    require(pre == set(BANK) and pre.isdisjoint(fixed), "shared front operand")
    first = {w for r, *_ in shared("bare") for w in r.wires}
    require(first == {"b.out", "b", "b.spin", "b.flag"} and
            first.isdisjoint({"held.F", "held.D", "F", "D", "diary.ref", "field", "PAP"}),
            "B wrote the fixed late source")


def formation_rule(rows, slots):
    # This entire subword is local. It changes neither the ambient
    # chart nor the terminal Kraus index. With an arbitrary incoming
    # density and arbitrary suffix, it is Prepends 141. Only the two
    # formal operands and the proper address of this block are renamed.
    blocks = defaultdict(list)
    for r, ps in zip(rows, slots):
        require(r.rule == "spin" and len(ps) == 1 and not r.field, "nonlocal handoff")
        blocks[r.step.window].append(r)
    for w in ORDER:
        block = blocks["send."+w]
        cells = (IN[w], w)
        require(len(block) == 141 and all(set(r.wires) <= set(cells) for r in block), w)
        for k, s in enumerate(m.load("send."+w, *cells)):
            require(tuple(block[47*k:47*(k+1)]) == tuple(m.lower(s)), w)
    require(set(blocks) == {"send."+w for w in ORDER}, "mixed cross-site stage")
    # Constant term and coefficient, including the empty bank.
    fixed = sum(len(blocks["send."+w]) for w in ("b", "b.flag", "D"))
    return fixed, len(blocks["send.F"])


def check():
    arms, details = {}, []
    for arm in ("source", "bell", "bare", "late"):
        rows, marks = expand(arm)
        slots, spaces = dated(rows), shape(arm, rows)
        arms[arm] = rows, slots
        t = m.Expressions()
        # The history entry of m.channel represents the Kraus split of
        # the previous private coin trace. Its wires here are the flag
        # and the new classical index. No new coin is introduced.
        stages = m.emit(t, rows, slots, spaces)
        for cut in marks:
            bill = derive(t, stages, rows, slots, spaces, cut)
            details.append((arm, sum(bill.values()), dict(bill)))
        i = next(i for i, r in enumerate(rows) if r.rule == "spin")
        reject(lambda: derive(t, stages, rows, slots, spaces, marks[-1], i),
               ("suffix mismatch", i))
        if arm == "source":
            require(Counter(r.rule for r in rows if r.field) ==
                    Counter(field=1, labs=6, receive=6), "wrong contacts")
        elif arm == "bell":
            reject(lambda: terminal(t, "records", spaces[-1] - {"history.a"}), "lost record")
            bad = [x for x in m.handler() if x.wires != ("t6", "result")]
            reject(lambda: m.run_handler(bad), ((0,)*6, 0, {(0, 0): 64}))
        elif arm == "late":
            reject(lambda: terminal(t, ORDER, spaces[-1] - {"D"}), "unavailable cut")
    guard_common(arms)
    require(formation_rule(*arms["late"]) == (423, 141), "bank template")
    # Exact indices in NormalProgrammeWord.executed. Reject a change
    # to the code-side length until the corresponding bound is proved.
    require([n for _, n, _ in details] == [196, 9069, 141, 282, 564], "changed cost")
    return details


if __name__ == "__main__":
    print(check())
