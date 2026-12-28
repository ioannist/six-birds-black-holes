#!/usr/bin/env python3
"""The charged experiment used by Executed.installed.

This is an exact circuit calculation. It emits the calls on the occupied
labels, checks their reached columns and composes their symbolic channel
expressions. Numerical values of perturbed matrices are never sampled.
Every such substitution is a universally proved Executed.Program rule.

A sign or selective acoustic word is one calibrated action per orbital.
Inside it the list is the finite word chosen by AcousticWord.finite, with
each primitive in its own positive subinterval in reversed product order.
Actual field transports are the normal-state inputs at the indicated
positions. This script makes no claim to evaluate a field Green function.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

if __package__:
    from . import check_occupied_bell_word as old
else:
    import check_occupied_bell_word as old

require = old.require
bits = old.bits
HALF = Q(1, 2)
QUARTER = Q(1, 4)
ARRIVALS = ("za", "zb", "xa", "xb", "fa", "fb")
RECEIVERS = ("az", "bz", "ax", "bx", "a.flag", "b.flag")
SCRATCH = ("t0", "t1", "t2", "t3")


@dataclass(frozen=True)
class Step:
    window: str
    op: str
    wires: tuple
    # Extra parameter for a selected edge, orbital or smooth field slot.
    parameter: object = None


@dataclass(frozen=True)
class Row:
    # Each row has an independent actual setting inside the named guard.
    # Angles are in physical exp(-i*pi*a*generator) units, so Issued.spin
    # uses signed t=-pi*a. At a central normalized contact multiply by
    # the indicated fixed overlap gains, as in OccupiedGateInputs.
    step: Step
    rule: str
    wires: tuple
    generator: object
    area: object
    sector: str
    field: tuple = ()


def spin(s, wires, generator, area, sector="all", field=()):
    return Row(s, "spin", wires, generator, area, sector, field)


def shift(s, wire, x):
    if x:
        yield spin(s, (wire,), ("I-W", x), HALF, "charge one")


def locally(s, op, w):
    # The routing generators and the active generator are on different
    # proper subintervals. Each central arm has the other orbitals idle.
    table = {
        "H": ("I-H", HALF), "X": ("I-X", HALF), "S": ("-P", HALF),
        "T": ("-P", QUARTER), "X+": ("X", QUARTER), "X-": ("X", -QUARTER)
    }
    for x in (-1, 0, 1):
        yield from shift(s, w, x)
        if op in ("JC", "sign"):
            v = tuple((HALF if m == s.parameter else Q(0)) if op == "JC"
                      else Q(m > s.parameter) for m in range(1, 17))
            yield Row(s, "sound", (w, "acoustic"), ("level-X", v),
                      "AcousticWord.finite", "vacuum and doublets 1..16",
                      ("compact held contact",))
        else:
            g, a = table[op]
            yield spin(s, (w,), ("central", g), a, "charge one")
        yield from shift(s, w, x)


def full_cz(s, c, t):
    for x, y in product((-1, 0, 1), repeat=2):
        yield from shift(s, c, x)
        yield from shift(s, t, y)
        yield spin(s, (c, t), ("P*P/ζ", c, t), ("ζ", Q(1)), "charge one pair")
        yield from shift(s, t, y)
        yield from shift(s, c, x)


def full_cx(s, c, t):
    yield from locally(s, "H", t)
    yield from full_cz(s, c, t)
    yield from locally(s, "H", t)


def lower(s):
    """Emit the real strokes in their physical order."""
    op, ws = s.op, s.wires
    if op == "field":
        yield Row(s, "field", ws, s.parameter, None, "full normal", (s.parameter,))
    elif op == "seal":
        # A Kraus refinement of the exact preceding dephasing after
        # restriction away from its private coin. No pulse or report.
        yield Row(s, "history", ws, "remember", None, "diagonal source flag")
    elif op == "new":
        yield Row(s, "blank", ws, "thermal", "b/4", "independent diagonal")
    elif op == "twirl":
        # Fresh private fair bit, zero splitting. The 33 pulses of a
        # full CZ are set at their compensated areas. Its input bit
        # remains in inert storage. No randomness is read by the user.
        yield Row(s, "move", (ws[0],), "uniform", None, "fresh")
        yield from full_cz(s, *ws)
    elif op == "CX":
        yield from full_cx(s, *ws)
    elif op in ("H", "X", "S", "T", "JC", "sign", "X-", "X+"):
        yield from locally(s, op, ws[0])
    elif op == "link":
        yield spin(s, ws, "P*X", HALF, "occupied diagonal target")
        yield from locally(s, "S", ws[0])
    elif op == "select":
        # The reference here is L1(t1)L0(t0) *before* X. At that
        # input first reprice the last X, then vary X L1 L0 to flags.
        # The latter substitution uses no additional physical time.
        for x in (-1, 0, 1):
            yield from shift(s, ws[1], x)
            yield Row(s, "labs", ws, ("H0", "H1"), ("s0", "s1"),
                      "central n<K on input, through K+10 in laboratory",
                      ("full selector 0", "full selector 1"))
            for j in (0, 1):
                yield Row(s, "free", ws, ("inactive", j), "s"+str(j),
                          "inactive n<K and flag", ())
            yield spin(s, (ws[1],), ("central", "I-X"), HALF, "flag spin")
            yield Row(s, "choose", ws, "flags", None, "central n<K on clean input")
            yield from shift(s, ws[1], x)
    elif op == "receive":
        for x in (-1, 0, 1):
            yield from shift(s, ws[2], x)
            yield Row(s, "receive", ws, "controlled exchange", "w",
                      "central vacuum and excitation 1 on success, failure idle", ("full receive",))
            yield Row(s, "free", ws, ("inactive", 2), "w",
                      "inactive or failed n<K and receiver")
            yield from shift(s, ws[2], x)
        yield from locally(s, "S", ws[2])
    elif op in ("write", "take"):
        yield spin(s, ws, "tagged exchange", HALF, "two tagged frames and complement",
                   ("calibrated row", "propagation and crossing"))
    elif op == "detach":
        yield spin(s, ws, "A1", HALF, "occupied fallback with idle tag and raw rest",
                   ("matched held input",))
    elif op == "handoff":
        yield spin(s, ws, "A4", HALF, "occupied flavor and vacant destination")
    elif op == "idle":
        # The inactive program block still has support, phase and field prices.
        yield spin(s, ws, "compensated identity", Q(0), "idle block", ("storage",))
    else:
        raise ValueError(s)


def reset(bank):
    name = "preflight"
    for j, w in enumerate(bank):
        for edge in old.edge_word(j):
            if edge % 2:
                yield Step(name, "JC", (w, "acoustic"), (edge+1)//2)
            else:
                for op in ("sign", "X-", "sign", "X+"):
                    wires = (w, "acoustic") if op == "sign" else (w,)
                    yield Step(name, op, wires, edge//2 if op == "sign" else None)


def bell_prep():
    bank = RECEIVERS[:4]
    yield from reset(bank)
    for i, j in ((0, 1), (2, 3)):
        yield Step("preflight", "H", (bank[i],))
        yield Step("preflight", "CX", (bank[i], bank[j]))
    yield Step("deployment", "field", bank, "bank transport and storage")


def producer(site):
    name = site + ".producer"
    mode, flag, out = site + ".held", site + ".spin", site + ".out"
    yield Step(name, "new", (flag,))
    yield Step(name, "new", (out,))
    yield Step(name, "select", (mode, flag))
    yield Step(name, "receive", (mode, flag, out))
    yield Step(name, "twirl", ("coin." + flag, flag))
    yield Step(name, "seal", ("coin." + flag, flag, "history." + site))
    # Exchange each acquired flavor with its warm occupied holder.
    # Both use full tours. Keep the two displaced warm factors.
    if site == "b":
        yield Step(name, "CX", (flag, out))
    else:
        yield from load("a.transfer", out, "a")
        yield from load("a.transfer", flag, "a.flag")


def load(name, a, b):
    for i, j in ((a, b), (b, a), (a, b)):
        yield Step(name, "CX", (i, j))


def wing(site):
    name = site + ".parity"
    yield Step(name, "CX", (site, site + "z"))
    yield Step(name, "H", (site,))
    yield Step(name, "CX", (site, site + "x"))
    yield Step(name, "H", (site,))
    # The final load of every wing precedes its guarded flight.
    wires = [(w, a) for w, a in zip(RECEIVERS, ARRIVALS) if w[0] == site]
    for w, arrival in wires:
        r, e, carrier = w + ".record", w + ".spent", w + ".wire"
        for a, b in ((w, r), (r, e)):
            yield Step(name, "new", (b,))
            yield Step(name, "CX", (a, b))
        yield Step(name, "twirl", ("coin." + w, r))
        yield Step(name, "new", (carrier,))
        yield Step(name, "link", (r, carrier))
        yield Step(name, "twirl", ("coin." + carrier, carrier))
    for w, arrival in wires:
        carrier = w + ".wire"
        yield Step(site + ".flight", "field", (carrier,), "guarded trajectory")
    for w, arrival in wires:
        carrier = w + ".wire"
        yield Step(site + ".unload", "new", (arrival,))
        yield Step(site + ".unload", "link", (carrier, arrival))
        yield Step(site + ".unload", "twirl", ("coin." + arrival, arrival))


def toffoli(c, d, t):
    v = (c, d, t) + SCRATCH
    groups = ((0, 1), (0, 2), (1, 2), (0, 1, 2))
    seq = tuple((v[i], SCRATCH[j]) for j, g in enumerate(groups) for i in g)
    yield Step("handler", "H", (t,))
    for w in seq:
        yield Step("handler", "CX", w)
    for w, n in zip(v, (1, 1, 1, 7, 7, 7, 1)):
        for _ in range(n):
            yield Step("handler", "T", (w,))
    for w in reversed(seq):
        yield Step("handler", "CX", w)
    yield Step("handler", "H", (t,))


def handler():
    inputs = tuple("work." + a for a in ARRIVALS)
    for a, w in zip(ARRIVALS, inputs):
        yield Step("handler", "new", (w,))
        yield Step("handler", "CX", (a, w))
    for w in ("t4", "t5", "t6", "result") + SCRATCH:
        yield Step("handler", "new", (w,))
    chain = ((inputs[1], inputs[3], "t4"), (inputs[4], inputs[5], "t5"),
             ("t4", "t5", "t6"))
    pairs = ((inputs[0], inputs[1]), (inputs[2], inputs[3]))
    for w in pairs:
        yield Step("handler", "CX", w)
    for i in (1, 3, 4, 5):
        yield Step("handler", "X", (inputs[i],))
    for triple in chain:
        yield from toffoli(*triple)
    yield Step("handler", "CX", ("t6", "result"))
    for triple in reversed(chain):
        yield from toffoli(*triple)
    for i in (1, 3, 4, 5):
        yield Step("handler", "X", (inputs[i],))
    for w in reversed(pairs):
        yield Step("handler", "CX", w)
    for c, t in (("result", "read"), ("read", "spent")):
        yield Step("handler", "new", (t,))
        yield Step("handler", "CX", (c, t))


def apparatus():
    yield Step("front", "field", ("warm", "acoustic"), "spent warm with Gibbs purifier")
    yield from bell_prep()
    yield Step("joint", "field", ("a.held", "b.held"), "ordered state and acquisition")
    for site in ("a", "b"):
        yield from producer(site)


def free_face(label, bank):
    for w in bank:
        yield Step(label + ".send", "write", (w, "raw." + w))
    yield Step(label, "mark", bank)
    for w in reversed(bank):
        yield Step(label + ".return", "take", (w, "raw." + w))


def agenda(bell):
    # SLOW_WIDE_EARLY_PAIRED_CATALOGUE (2): three clocks, 10 padded
    # positions each. SLOW_WIDE_PREFIX_RETIMED_PAGE_RECEIPT (1) adds
    # the distinct postdispatch closing pair on the same live factors.
    yield from apparatus()
    yield Step("0.open", "mark", ())
    for k in range(10):
        label = f"0.{k}"
        yield Step(label, "idle", ("b.out", "b.spin"))
        yield Step(label, "mark", ())
    bank = ()
    for j, a, b in ((1, "b.out", "b"), (2, "b.spin", "b.flag")):
        yield from load(f"{j}.admit", a, b)
        bank += (b,)
        yield from free_face(f"{j}.open", bank)
        for k in range(10):
            label = f"{j}.{k}"
            if bell and (j, k) == (2, 0):
                for site in ("a", "b"):
                    for s in wing(site):
                        if s.window.endswith(".parity"):
                            yield s
            else:
                yield Step(label, "idle", bank)
            yield from free_face(label, bank)
    if bell:
        for site in ("a", "b"):
            for s in wing(site):
                if not s.window.endswith(".parity"):
                    yield s
        yield from handler()
    else:
        yield Step("idle-record", "idle", ("a", "a.flag", "b", "b.flag"))
    # The outgoing face and central result are opposite arms of one
    # spacelike cut. In particular neither provides the other's input.
    yield from free_face("receipt", bank)
    if bell:
        return
    yield Step("late-join", "field", bank, "reciprocal return and guide")
    # LONG_FD_CHRONOLOGICAL_RADIATION_RETURN (1). The first D face
    # terminates this comparison. The vacant tag has no assigned qubit.
    for j, w in ((3, "F"), (4, "D")):
        yield Step(f"{j}.0", "field", ("m+." + w,), "precontact occupied quadratures")
        yield Step(f"{j}.0", "detach", ("m+."+w, "occupied."+w, "tag."+w))
        yield Step(f"{j}.0", "handoff", ("occupied."+w, w))
        bank += (w,)
        yield from free_face(f"{j}.1", bank)
        if j == 4:
            return
        for k in range(2, 11):
            label = f"{j}.{k}"
            yield Step(label, "idle", bank)
            yield from free_face(label, bank)
        for k in range(11, 16):
            yield Step(f"{j}.{k}", "idle", bank)


def orbital_lines(rows):
    """Evaluate every incoming occupied orbital through the real list.

    The token for an addressed oscillator is itself a matrix family. Thus
    equality checks its columns simultaneously. Off-arm phases are 1
    only after the PassiveTours replacements.
    """
    live = tuple(dict.fromkeys(r.wires[0] for r in rows if r.generator[0] == "I-W"))
    expected = None
    for inp in product((-1, 0, 1), repeat=len(live)):
        loc = dict(zip(live, inp))
        out = []
        for r in rows:
            g, w, a = r.generator, r.wires, r.area
            if r.rule == "free":
                require(g[0] == "inactive" and a == ("s0", "s1", "w")[g[1]], r)
                continue
            if r.rule == "sound":
                if loc[w[0]] == 0:
                    require(a == "AcousticWord.finite", r)
                    out.append(("sound", w, g[1]))
            elif r.rule in ("labs", "choose", "receive"):
                if loc[w[-1]] == 0:
                    out.append((r.rule, w, g, a))
            elif r.rule == "spin":
                if g[0] == "I-W":
                    require(a == HALF and g[1] in (-1, 1), r)
                    loc[w[0]] = old.site_swap(g[1], loc[w[0]])
                elif g[0] == "central":
                    if loc[w[0]] == 0:
                        out.append(({("I-H", HALF): "H", ("I-X", HALF): "X",
                                     ("-P", HALF): "S", ("-P", QUARTER): "T",
                                     ("X", QUARTER): "X+", ("X", -QUARTER): "X-"}[g[1], a], *w))
                elif g[0] == "P*P/ζ":
                    require(g[1:] == w and a == ("ζ", 1), r)
                    if loc[w[0]] == loc[w[1]] == 0:
                        out.append(("CZ", *w))
                else:
                    require(a == {"P*X": HALF, "compensated identity": 0,
                                  "tagged exchange": HALF, "A1": HALF, "A4": HALF}[g], r)
                    out.append((g, *w))
            else:
                require(r.rule in ("field", "blank", "move", "history"), r)
                out.append((g, *w))
        require(tuple(loc.values()) == inp, ("return orbital", inp))
        if expected is None:
            expected = out
        require(out == expected, ("orbital-dependent action", inp))
    return expected


@lru_cache(maxsize=1024)
def decode(s, rows):
    """Match the recovered logical operation and its operands."""
    ws = s.wires
    got = orbital_lines(rows)
    if s.op == "CX":
        c, t = ws
        want = [("H", t), ("CZ", c, t), ("H", t)]
        require(len(rows) == 47 and c != t, s)
    elif s.op == "twirl":
        coin, t = ws
        want = [("uniform", coin), ("CZ", coin, t)]
        require(len(rows) == 34 and coin != t, s)
        for i, j in bits(2):
            require(sum((-1)**(x*(i+j)) for x in (0, 1)) == 2*(i == j), s)
    elif s.op == "link":
        want = [("P*X", *ws), ("S", ws[0])]
    elif s.op == "select":
        want = [("labs", ws, ("H0", "H1"), ("s0", "s1")), ("X", ws[1]),
                ("choose", ws, "flags", None)]
    elif s.op == "receive":
        want = [("receive", ws, "controlled exchange", "w"), ("S", ws[-1])]
    elif s.op in ("JC", "sign"):
        i = s.parameter
        require(0 <= i < 16 if s.op == "sign" else 1 <= i <= 16, s)
        v = (0,)*i + (1,)*(16-i) if s.op == "sign" else (0,)*(i-1) + (HALF,) + (0,)*(16-i)
        want = [("sound", ws, v)]
    else:
        g = {"new": "thermal", "field": s.parameter, "idle": "compensated identity",
             "write": "tagged exchange", "take": "tagged exchange",
             "seal": "remember", "detach": "A1", "handoff": "A4"}.get(s.op, s.op)
        want = [(g, *ws)]
    require(got == want, (s, got, want))
    return s


def fixes_bit(row, wire):
    """Generator support test for PassiveTours.noRewrite."""
    if wire not in row.wires:
        return True
    g = row.generator
    if isinstance(g, tuple):
        return g[0] in ("I-W", "P*P/ζ") or g == ("central", "-P")
    return (g == "P*X" and row.wires[0] == wire) or g == "compensated identity"


def run_handler(program):
    # Exact coefficients of z^0..z^3 for z=exp(i*pi/4), z^4=-1.
    # Common denominator sqrt(2)^h, h the number of Hadamards.
    wires = ARRIVALS + tuple(s.wires[0] for s in program if s.op == "new")
    require(len(wires) == len(set(wires)) == 22, "handler blank use")
    idx = {w: 1 << i for i, w in enumerate(wires)}
    for initial, y in product(bits(6), (0, 1)):
        col = {(sum(idx[w]*v for w, v in zip(ARRIVALS, initial)) + idx["result"]*y, 0): 1}
        h = 0
        for s in program:
            if s.op == "new":
                continue
            a = idx[s.wires[0]]
            tmp = defaultdict(int)
            for (p, j), n in col.items():
                if s.op == "CX":
                    b = idx[s.wires[1]]
                    tmp[p ^ (b if p & a else 0), j] += n
                elif s.op == "X":
                    tmp[p ^ a, j] += n
                elif s.op == "T":
                    k = j + int(bool(p & a))
                    tmp[p, k % 4] += n * (-1 if k == 4 else 1)
                else:
                    require(s.op == "H", s)
                    tmp[p & ~a, j] += n
                    tmp[p | a, j] += n * (-1 if p & a else 1)
            h += int(s.op == "H")
            col = {k: v for k, v in tmp.items() if v}
        state = sum((idx[w]+idx["work."+w])*v for w, v in zip(ARRIVALS, initial))
        state += sum(idx[w] for w in ("result", "read", "spent"))*(y ^ old.handler(initial))
        require(h == 12 and col == {(state, 0): 2**6}, (initial, y, col))
    return 128


def reset_from(program):
    # Recover the zig-zag transition from the reached pulse profile.
    pos = 0
    for j, w in enumerate(RECEIVERS[:4]):
        edges = []
        while pos < len(program) and program[pos].wires[0] == w and program[pos].op in ("JC", "sign"):
            s = program[pos]
            if s.op == "JC":
                edges.append(2*s.parameter-1)
                pos += 1
            else:
                require(program[pos:pos+4] == (s, Step("preflight", "X-", (w,)), s,
                                               Step("preflight", "X+", (w,))), s)
                edges.append(2*s.parameter)
                pos += 4
        require(tuple(edges) == old.edge_word(j), ("wrong bank", w))
    return pos


def data_gate(s):
    wires = ("a", "b") + RECEIVERS[:4]
    require(s.op in ("H", "CX"), s)
    indices = tuple(wires.index(w) for w in s.wires)
    return (s.op, *indices) if len(indices) == 2 else ("H", *indices, None)


def transfer(subword, a, b):
    # All four columns, even when the occupied recipient was not blank.
    for i, j in bits(2):
        x = {a: i, b: j}
        for s in subword:
            c, t = s.wires
            require(s.op == "CX", s)
            x[t] = old.cx_column(x[c], x[t])
        require((x[a], x[b]) == (j, i), (a, b))


def producer_columns(steps, site):
    """The mode follows its original ket, the unobserved high number
    is stored, and the twirl indexes the two flag blocks. Symbols 2,3
    are distinct arbitrary high numbers, covering equality and inequality.
    """
    osc, flag, out = site+".held", site+".spin", site+".out"
    for n in range(4):
        spin, phase, stored = {}, 0, n
        for s in steps:
            if s.op == "new":
                spin[s.wires[0]] = 0
            elif s.op == "select":
                require(s.wires == (osc, flag) and spin[flag] == 0, s)
                # CoherentSelectorWord.flags after the X compensation.
                spin[flag] = int(n >= 2)
                phase += int(n < 2)
            elif s.op == "receive":
                require(s.wires == (osc, flag, out) and spin[out] == 0, s)
                if spin[flag] == 0:
                    require(stored in (0, 1), s)
                    spin[out], stored = stored, 0
                    phase += spin[out]     # resonant -i
                    phase -= spin[out]     # S on the acquired state
            elif s.op == "twirl":
                require(s.wires[1] == flag, s)
                diagonal = spin[flag]
            elif s.op == "seal":
                require(s.wires == ("coin."+flag, flag, "history."+site), s)
                seal = diagonal
            else:
                require(s.op == "CX", s)
                c, t = s.wires
                spin[t] = old.cx_column(spin[c], spin[t])
        require((spin[out], spin[flag]) == (n, 0) if n < 2 else
                (spin[out], spin[flag]) == (int(site == "b"), 1), site)
        require(((spin[out], seal), stored, phase % 4) == old.producer(int(site == "b"), n),
                (site, n))


def pointer_chain(program, site):
    """Retain every source pointer and every arrival. Execute both
    copies, twirl, load, flight, unload on the given wire names.
    """
    x = {}
    classical = set()
    for s in program:
        op = s.op
        if op == "new":
            (t,) = s.wires
            require(t not in x, s)
            x[t] = None
        elif op == "twirl":
            _, t = s.wires
            require(t in x, s)
            classical.add(t)
        elif op == "field":
            require(set(s.wires) <= classical and s.parameter == "guarded trajectory", s)
        else:
            c, t = s.wires
            require(op in ("CX", "link") and x[t] is None, s)
            if op == "link":
                require(c in classical, s)
            x[t] = x.get(c, c)
    for w, a in zip(RECEIVERS, ARRIVALS):
        if w[0] == site:
            view = (w+".record", w+".spent", w+".wire", a)
            require(all(x[k] == w for k in view) and a in classical, (w, a))


def admission(block, wire):
    """Both dates in (1328) on the occupied and the vacant cells.

    Use the two one-particle indices and a distinct arbitrary outside
    label on each side. OccupiedNativeInlet.both proves this partition
    at every cutoff, including equality of the retained number.
    """
    osc, cell, tag = "m+."+wire, "occupied."+wire, "tag."+wire
    require([(r.op, r.wires) for r in block] ==
            [("field", (osc,)), ("detach", (osc, cell, tag)), ("handoff", (cell, wire))],
            "missing occupied or vacant admission")
    for fallback, rem in bits(2):
        outputs = {}
        for raw in (0, 1, "other0", "other1"):
            state = {osc: raw, cell: fallback, tag: 0, wire: None}
            power = 0  # common phase in powers of -i
            for s in block[1:]:
                if s.op == "detach":
                    a, b, j = s.wires
                    if state[a] in (0, 1):
                        state[b], state[a], state[j] = state[a], rem, 1
                        power += 1
                else:
                    c, t = s.wires
                    require(state[t] is None and state[c] in (0, 1), "occupied source")
                    state[c], state[t] = state[t], state[c]
                    power += 1
            require(state[cell] is None, "source still occupied after native admission")
            if raw in (0, 1):
                require(state[wire] == raw and state[tag] == 1 and state[osc] == rem, "rail")
            else:
                require(state[wire] == fallback and state[tag] == 0 and state[osc] == raw,
                        "lost off-code rest")
            outputs[raw] = state[wire], (state[osc], state[cell], state[tag]), power
        for i, j in bits(2):
            a, r, p = outputs[i]
            b, t, q = outputs[j]
            require((a, b) == (i, j) and r == t and (p-q) % 4 == 0, "matrix unit changed")


def nominal(program, bell):
    """Compose the emitted columns with the checked complete instruments.
    All arrays below are extracted from the *same* program whose suffix
    is used in the error calculation. Check the partition exhaustively.
    """
    by_window = defaultdict(list)
    strata = []
    for s in program:
        by_window[s.window].append(s)
        if not strata or strata[-1] != s.window:
            strata.append(s.window)
    # The source release order is checked independently of the step
    # generator. Empty/paired marks must come after their own idles.
    expected = ["front", "preflight", "deployment", "joint", "a.producer",
                "a.transfer", "b.producer", "0.open"] + [f"0.{k}" for k in range(10)]
    for j in (1, 2):
        expected.append(f"{j}.admit")
        for k in ("open", *range(10)):
            label = f"{j}.{k}"
            if k != "open":
                if bell and (j, k) == (2, 0):
                    expected.extend(("a.parity", "b.parity"))
                else:
                    expected.append(label)
            expected.extend((label+".send", label, label+".return"))
    if bell:
        expected.extend(("a.flight", "a.unload", "b.flight", "b.unload", "handler"))
    else:
        expected.append("idle-record")
    expected.extend(("receipt.send", "receipt"))
    if not bell:
        expected.extend(("receipt.return", "late-join", "3.0"))
        for k in range(1, 11):
            label = f"3.{k}"
            if k > 1:
                expected.append(label)
            expected.extend((label+".send", label, label+".return"))
        expected.extend(f"3.{k}" for k in range(11, 16))
        expected.extend(("4.0", "4.1.send", "4.1"))
    require(expected == strata, "physical clock order")
    for j in range(3):
        for k in range(10):
            want = ("mark",) if bell and (j, k) == (2, 0) else ("idle", "mark")
            require(tuple(s.op for s in by_window[f"{j}.{k}"]) == want, (j, k))
    front = tuple(by_window["preflight"])
    off = reset_from(front)
    require(tuple(map(data_gate, front[off:])) == old.PREPARE, "bank coupling")
    for site in ("a", "b"):
        producer_columns(by_window[site+".producer"], site)
    transfer(by_window["a.transfer"][:3], "a.out", "a")
    transfer(by_window["a.transfer"][3:], "a.spin", "a.flag")
    transfer(by_window["1.admit"], "b.out", "b")
    transfer(by_window["2.admit"], "b.spin", "b.flag")
    # At every crossing carry both indices in the sign-free column
    # chart. Only the outgoing raw factors are visible at the mark.
    outside, detached, marks = [], [], []
    for s in program:
        op, w = s.op, s.wires
        if op == "write":
            require(w[0] not in outside and w[1] == "raw."+w[0], s)
            outside.append(w[0])
        elif op == "take":
            require(outside.pop() == w[0] and w[1] == "raw."+w[0], s)
        elif op == "mark":
            require(w == tuple(outside), ("unemitted cut", s))
            marks.append((s.window, w))
        elif op == "detach":
            require(w[0] == "m+."+w[1].split(".")[1] and not outside, s)
        elif op == "handoff":
            require(w == ("occupied."+w[1], w[1]) and not outside, s)
            admission(by_window[s.window], w[1])
            detached.append(w[1])
        else:
            require(not outside, ("wrote over a detached arm", s))
    req = []
    order = ("b", "b.flag", "F", "D")
    for j in range(3):
        for slot in ("open", *range(10)):
            req.append((f"{j}.{slot}", order[:j]))
    req.append(("receipt", order[:2]))
    if bell:
        require(not detached, "diary at handler")
        for i, a in enumerate(("a", "b")):
            q = by_window[a+".parity"]
            require(tuple(map(data_gate, q[:4])) == old.wing(i), a)
            pointer_chain(q[4:] + by_window[a+".flight"] + by_window[a+".unload"], a)
        require(run_handler(by_window["handler"]) == 128, "handler")
        # A registered YES validated additionally at both source flags
        # is a subevent of the local checked YES. Summing all other
        # fine outcomes preserves total mass. Neither flag is fed back.
        for r, t, f in product(bits(6), (0, 1), bits(2)):
            checked = bool(t and old.handler(r))
            reported = bool(t and not any(f))
            require(not (reported and old.handler(r)) or checked, "not a subevent")
            if r[4:] == f and t == old.handler(r):
                require(int(reported) == old.handler(r), "changed ideal result")
    else:
        require(detached == ["F", "D"] and not by_window["handler"], "late arm")
        req += [(f"3.{k}", order[:3]) for k in range(1, 11)] + [("4.1", order)]
    require(req == marks, "wrong list of released factors")
    return req


@dataclass(frozen=True)
class Pulse:
    # Inside a fixed named proper window. Bounds are either fractions
    # of THAT width or coefficients of pi/chi. No two actual deviations
    # are identified even when nominal durations coincide.
    window: str
    index: int
    nominal: object
    guard: str
    bound: tuple


def guard(row):
    if row.step.op == "twirl":
        return "zero error at compensated area"
    return {"field": "buffered support", "sound": "AcousticWord.finite",
            "spin": "open_area", "blank": "independent Gibbs",
            "move": "zero splitting"}[row.rule]


def flatten(bell):
    rows, program, stops = [], [], []
    for s in agenda(bell):
        if s.op == "mark":
            stops.append((len(rows), s))
            program.append(s)
            if (bell and s.window == "receipt") or s.window == "4.1":
                break
        else:
            block = tuple(lower(s))
            program.append(decode(s, block))
            rows.extend(block)
    marks = nominal(program, bell)
    require(marks == [(s.window, s.wires) for _, s in stops], "clock catalogue")
    return rows, stops


def date(rows):
    # Orders in each wing need only respect their own proper clock.
    # Visits to a full mode use OccupiedWindows.all_sites and the
    # other calls use width(W/3,n) in these same two windows.
    seq, extra, visit = defaultdict(list), Counter(), Counter()
    for r in rows:
        if r.rule not in ("labs", "receive", "free", "choose", "history"):
            extra[r.step.window] += 1
    slots = []
    for i, r in enumerate(rows):
        w = r.step.window
        j = len(seq[w])
        if r.rule in ("free", "choose", "history"):
            slots.append(())
            continue
        if r.rule in ("labs", "receive"):
            require(w in ("a.producer", "b.producer"), r)
            key = w, r.rule
            z = visit[key]
            visit[key] += 1
            base = 0 if w[0] == "a" else 2
            # s[visit,0..3], w[visit,0..1]. The inactive pulse uses
            # *this same* duration under a smaller open guard.
            if r.rule == "labs":
                ps = tuple(Pulse(w, j+k, ("selectTime", z, base+k),
                                 "selectWidth ∩ passive", (0, 2, 0)) for k in (0, 1))
            else:
                ps = (Pulse(w, j, ("length", z, base//2),
                            "swapWidth ∩ passive", (0, 0, 2000)),)
        else:
            d = Q(1, (12 if w.endswith(".producer") else 4)*(extra[w]+1))
            ps = (Pulse(w, j, (i, r.area), guard(r), (d, 0, 0)),)
        seq[w].extend(ps)
        slots.append(ps)
    for w, ps in seq.items():
        require([p.index for p in ps] == list(range(len(ps))), w)
        fraction, q, flat = (sum(x) for x in zip(*(p.bound for p in ps)))
        if w.endswith(".producer"):
            require(visit[w, "labs"] == visit[w, "receive"] == 3, w)
            require((q, flat) == (3*4, 3*2000), w)
            # q*pi*periods/chi + flat*pi/chi < W/2 by fast at W/3
            # on the smaller proper screen. placement supplies gaps.
            require(fraction + HALF < 1, w)
        else:
            require((q, flat) == (0, 0) and fraction < HALF, w)
    require(all(sum(p.bound) > 0 for l in slots for p in l), "nonpositive duration")
    for a in ("a", "b"):
        if seq[a+".parity"]:
            require(seq[a+".flight"] and seq[a+".unload"], "lost receipt")
            require(max(i for i, r in enumerate(rows) if r.step.window == a+".parity") <
                    min(i for i, r in enumerate(rows) if r.step.window == a+".flight") <=
                    max(i for i, r in enumerate(rows) if r.step.window == a+".flight") <
                    min(i for i, r in enumerate(rows) if r.step.window == a+".unload") <=
                    max(i for i, r in enumerate(rows) if r.step.window == a+".unload") <
                    min(i for i, r in enumerate(rows) if r.step.window == "handler"), a)
    return slots


class Expressions:
    """Free syntax for matrix products and instrument application.

    Values are integer references, equality is structural equality of
    all the operands, including the actual Pulse. No hash is used as
    evidence. The objects stand for arbitrary allowed settings.
    """
    def __init__(self):
        self.ids, self.terms = {}, []

    def node(self, *args):
        if args not in self.ids:
            self.ids[args] = len(self.terms)
            self.terms.append(args)
        return self.ids[args]

    def act(self, channel, state):
        return self.node("apply", channel, state)

    def call(self, operation, other):
        return self.node("deliver", operation, other)


@dataclass(frozen=True)
class Link:
    # One primitive constructor before prepend/via. For vary the input
    # action is already part of the preceding physical call.
    method: str
    real: object
    clean: object
    seed: int
    price: tuple = ()

    def ends(self, terms):
        def apply(c):
            return self.seed if c is None else terms.act(c, self.seed)
        return apply(self.real), apply(self.clean)


@dataclass(frozen=True)
class Stage:
    row: int
    src: int
    dst: int
    channel: object
    links: tuple


INITIAL_CHART = (
    "warm", "acoustic", "a.held", "b.held", "a", "b",
    "a.flag", "b.flag", "m+.F", "m+.D", "ref",
    "occupied.F", "tag.F", "F", "occupied.D", "tag.D", "D"
) + RECEIVERS[:4]


def initial():
    # m+ factors have one occupied excitation on the ideal reference.
    # The other unused bodies start warm. All rest labels including
    # the complete external reference always pass through the suffix.
    return frozenset(INITIAL_CHART)


def ordered_charts(rows):
    """Maintain the exact ordered tensor-factor chart at every row i and the
    explicit bijective reindexing permutation placing local operands on the right."""
    chart = INITIAL_CHART
    charts = [chart]
    perms = []
    for r in rows:
        s, w = r.step, r.wires
        if r.rule in ("blank", "move"):
            require(len(w) == 1 and w[0] not in chart, r)
            perm = tuple(range(len(chart)))
            chart = chart + w
        elif r.rule == "history":
            coin, flag, label = w
            require(coin in chart and flag in chart and label not in chart, r)
            # Reindex coin to the rightmost slot before partialTraceRightKraus + remember
            rest = tuple(x for x in chart if x != coin)
            perm = tuple(chart.index(x) for x in rest + (coin,))
            chart = rest + (label,)
        elif s.op == "write":
            x, y = w
            require(x in chart and y == "raw." + x, r)
            if y not in chart:
                rest = tuple(z for z in chart if z != x)
                perm = tuple(chart.index(z) for z in rest + (x,))
                chart = chart + (y,)
            else:
                rest = tuple(z for z in chart if z not in w)
                perm = tuple(chart.index(z) for z in rest + w)
        else:
            require(all(x in chart for x in w), ("missing ordered operand", r))
            rest = tuple(z for z in chart if z not in w)
            perm = tuple(chart.index(z) for z in rest + w)
        require(len(set(chart)) == len(chart), ("duplicate factor in chart", r))
        perms.append(perm)
        charts.append(chart)
    return charts, perms


@dataclass(frozen=True)
class TypedStepCert:
    """Typed replay derivation step matching ExecutedReplaySemantics.ReplayChain."""
    row_index: int
    link_index: int
    constructor_tag: str
    lean_rule: str
    in_chart: tuple
    out_chart: tuple
    reindex_perm: tuple
    active_sector: str
    inactive_sector: str
    failed_sector: str
    generator: object
    area: object
    gain: object
    pulses: tuple
    actual_channel: object
    calibrated_action: object
    clean_in: int
    clean_out: int
    cont_in: int
    cont_out: int
    hidden_index_delta: str
    finite_charge: int
    normal_price_tags: tuple
    seed: int
    meta: tuple = ()


EXPECTED_BARE_COUNTS = (
    tuple(3128 + j for j in range(11)) +
    tuple(3280 + 3 * j for j in range(11)) +
    tuple(3454 + 5 * j for j in range(11)) +
    (3509,) +
    tuple(3516 + 7 * j for j in range(10)) +
    (3593,)
)


def _rule_sectors(r):
    if r.rule == "labs":
        return ("central n<K on input", "inactive n<K and flag", "failed n>=K preserved in live space")
    if r.rule == "free":
        return ("addressed active block idle", r.sector, "failed modes retained")
    if r.rule == "choose":
        return (r.sector, "inactive orbitals identity", "failed n>=K retained")
    if r.rule == "receive":
        return ("central vacuum and excitation 1 on success", "inactive orbitals identity", "failed modes idle and retained")
    if r.step.op == "detach":
        return ("one-particle code sector", "off-code rest preserved", "fallback and idle tag preserved")
    if r.step.op == "handoff":
        return ("occupied flavor to vacant destination", "non-target factors identity", "vacant source preserved")
    return (r.sector, "disjoint factors identity", "all live sectors preserved")


def _rule_gain(r):
    g = r.generator
    if isinstance(g, tuple) and g[0] == "P*P/ζ":
        return "1/ζ"
    if r.rule == "sound":
        return "AcousticWord.finite"
    if r.rule in ("labs", "receive"):
        return "calibrated laboratory contact"
    return "unit"


MACRO_NORMAL_CATEGORIES = frozenset({
    "NormalCategory.selector0",
    "NormalCategory.selector1",
    "NormalCategory.receive",
    "NormalCategory.matchedHeld",
    "NormalCategory.heldContact",
})


def _normal_category(tag):
    """Exact mapping from physical normal-price tag strings to Lean's
    ExecutedReplayApplication.NormalCategory constructors."""
    return {
        "full selector 0": "NormalCategory.selector0",
        "full selector 1": "NormalCategory.selector1",
        "full receive": "NormalCategory.receive",
        "spent warm with Gibbs purifier": "NormalCategory.spentWarm",
        "ordered state and acquisition": "NormalCategory.jointPrep",
        "calibrated row": "NormalCategory.calibratedRow",
        "propagation and crossing": "NormalCategory.propCrossing",
        "compact held contact": "NormalCategory.heldContact",
        "matched held input": "NormalCategory.matchedHeld",
    }.get(tag, "NormalCategory.otherField")


def _expected_lean_rule(r, tag):
    """Exact 1-to-1 mapping from typed derivation steps to A3.4-RR Lean constructors
    in ExecutedReplayWord.WordStep and ExecutedReplayInstantiation."""
    if r.rule == "labs" or (r.rule == "free" and r.step.op == "select") or r.rule == "choose":
        if tag == "stepField":
            return "WordStep.selector[selectorBlock_deployed]"
        if tag == "stepExpand":
            return "WordStep.selector[expand]"
        if tag == "stepVary":
            return "WordStep.selector[passive]"
        if tag == "stepAssociate+stepVary":
            return "WordStep.selector[choose]"
    if r.step.op == "select" and r.generator == ("central", "I-X"):
        return "WordStep.selector[central-X]"
    if r.rule == "receive" or (r.rule == "free" and r.step.op == "receive"):
        return f"WordStep.receive[receiveBlock:{tag}]"
    if r.rule == "history":
        return "WordStep.legalMove[sealCoin]"
    if r.step.op == "twirl":
        if tag == "stepMove":
            return "WordStep.legalMove[fairCoin]"
        if tag == "stepDeployed":
            if isinstance(r.generator, tuple) and r.generator[0] == "I-W":
                return "WordStep.orbitalShift"
            return "WordStep.deployedGate"
        return f"WordStep.physCZ[physFullCZBlock:{tag}]"
    if r.step.op == "CX":
        return f"WordStep.physCX[physFullCXBlock:{tag}]"
    if r.step.op in ("detach", "handoff"):
        return f"WordStep.physDetachHandoff[physDetachHandoffBlock:{tag}]"
    if r.rule == "sound":
        return f"WordStep.acousticReset[issued_centralAcoustic:{tag}]"
    if tag == "stepBlank":
        return "WordStep.blank[thermalBlankBlock]"
    if tag == "stepMove":
        return "WordStep.legalMove[fairCoin]"
    if r.step.op in ("write", "take"):
        return "WordStep.taggedContact[field]" if tag == "stepField" else "WordStep.taggedContact[vary]"
    if r.step.op == "idle":
        return "WordStep.idleContact[field]" if tag == "stepField" else "WordStep.idleContact[vary]"
    if tag == "stepField":
        return "WordStep.field"
    if tag == "stepDeployed":
        if isinstance(r.generator, tuple) and r.generator[0] == "I-W":
            return "WordStep.orbitalShift"
        return "WordStep.deployedGate"
    raise ValueError(("unexpected constructor tag", r.rule, r.step.op, tag))


def _phase_amp(phase_steps):
    """Exact Gaussian-rational value of (-i)^phase_steps."""
    return (
        (Q(1), Q(0)),
        (Q(0), Q(-1)),
        (Q(-1), Q(0)),
        (Q(0), Q(1)),
    )[phase_steps % 4]


def _cert_prefix_signature(c):
    """Canonical full semantic prefix signature of a TypedStepCert (including clean-state
    expressions, actual-channel expression, calibrated action, and seed on a shared
    Expressions DAG), matching ExecutedReplayCorrelated.SharedCorrelatedAnchor."""
    return (
        c.row_index, c.link_index, c.constructor_tag, c.lean_rule,
        c.in_chart, c.out_chart, c.reindex_perm,
        c.active_sector, c.inactive_sector, c.failed_sector,
        c.generator, c.area, c.gain, c.pulses,
        c.actual_channel, c.calibrated_action, c.clean_in, c.clean_out, c.seed,
        c.hidden_index_delta, c.finite_charge, c.normal_price_tags,
    )


EXPECTED_BARE_ROW_ENDS = (
    3141, 3142, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150, 3151,
    3293, 3296, 3299, 3302, 3305, 3308, 3311, 3314, 3317, 3320, 3323,
    3467,
    3472, 3477, 3482, 3487, 3492, 3497, 3502, 3507, 3512, 3517, 3522,
    3531, 3538, 3545, 3552, 3559, 3566, 3573, 3580, 3587, 3594,
    3609,
)


@dataclass(frozen=True)
class WordInterval:
    """One disjoint consecutive row interval [lo, hi) mapped 1-to-1 to a Lean
    ExecutedReplayWord.WordStep constructor with nonidentity ideal flag,
    occurrence-bound normal prices, and forward clean/actual expressions."""
    lo: int
    hi: int
    lean_ctor: str
    charge: int
    ideal_is_identity: bool
    normal_entries: tuple
    clean_src: int
    clean_dst: int
    actual_channels: tuple


def _interval_stages(stages_by_row, lo, hi):
    seg = tuple(stages_by_row[k] for k in range(lo, hi) if k in stages_by_row)
    require(len(seg) >= 1, ("no emitted stage in word interval", lo, hi))
    return seg[0].src, seg[-1].dst, tuple(st.links for st in seg)


def partition_word_intervals(stages, rows, end):
    """Partition rows[0:end] into disjoint consecutive WordInterval steps consuming every
    physical row exactly once (matching ExecutedReplayWord.Word p 0 end)."""
    stages_by_row = {st.row: st for st in stages if st.row < end}
    ivs = []
    i = 0
    while i < end:
        r = rows[i]
        if r.rule == "labs" and r.step.op == "select":
            require(i + 5 <= end, ("truncated selector interval", i))
            r1, r2, r3, r4 = rows[i + 1], rows[i + 2], rows[i + 3], rows[i + 4]
            require(r1.rule == "free" and r1.generator == ("inactive", 0), ("bad selector free 0", i))
            require(r2.rule == "free" and r2.generator == ("inactive", 1), ("bad selector free 1", i))
            require(r3.rule == "spin" and r3.generator == ("central", "I-X"), ("bad selector X", i))
            require(r4.rule == "choose" and r4.generator == "flags", ("bad selector choose", i))
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 5)
            ivs.append(WordInterval(
                lo=i, hi=i + 5, lean_ctor="WordStep.selector", charge=4,
                ideal_is_identity=False, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 5
        elif r.rule == "receive" and r.step.op == "receive":
            require(i + 2 <= end, ("truncated receive interval", i))
            r1 = rows[i + 1]
            require(r1.rule == "free" and r1.generator == ("inactive", 2), ("bad receive free", i))
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 2)
            ivs.append(WordInterval(
                lo=i, hi=i + 2, lean_ctor="WordStep.receive", charge=2,
                ideal_is_identity=False, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 2
        elif r.step.op == "detach":
            require(i + 2 <= end and rows[i + 1].step.op == "handoff", ("unpaired detach", i))
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 2)
            ivs.append(WordInterval(
                lo=i, hi=i + 2, lean_ctor="WordStep.physDetachHandoff", charge=2,
                ideal_is_identity=False, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 2
        elif r.rule == "spin":
            if isinstance(r.generator, tuple) and r.generator[0] == "I-W":
                ctor, is_id = "WordStep.orbitalShift", False
            elif r.step.op in ("write", "take"):
                ctor, is_id = "WordStep.taggedContact", False
            elif r.step.op == "idle":
                ctor, is_id = "WordStep.idleContact", True
            else:
                ctor, is_id = "WordStep.deployedGate", False
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor=ctor, charge=1,
                ideal_is_identity=is_id, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        elif r.rule == "sound":
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor="WordStep.acousticReset", charge=1,
                ideal_is_identity=False, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        elif r.rule == "blank":
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor="WordStep.blank", charge=1,
                ideal_is_identity=False, normal_entries=(),
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        elif r.rule == "field":
            ents = tuple((i, _normal_category(tag), tag) for tag in r.field)
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor="WordStep.field", charge=0,
                ideal_is_identity=True, normal_entries=ents,
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        elif r.rule == "move" and r.generator == "uniform":
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor="WordStep.legalMove[fairCoin]", charge=0,
                ideal_is_identity=False, normal_entries=(),
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        elif r.rule == "history" and r.generator == "remember":
            csrc, cdst, chans = _interval_stages(stages_by_row, i, i + 1)
            ivs.append(WordInterval(
                lo=i, hi=i + 1, lean_ctor="WordStep.legalMove[sealCoin]", charge=0,
                ideal_is_identity=False, normal_entries=(),
                clean_src=csrc, clean_dst=cdst, actual_channels=chans,
            ))
            i += 1
        else:
            raise ValueError(("unmapped physical row in word partition", i, r))
    return tuple(ivs)


def verify_word_partition(intervals, stages, rows, charts, end):
    """Authoritatively verify a disjoint consecutive WordInterval partition against rows[0:end],
    stages, and live carrier charts[0:end+1]:
    1. Exact disjoint coverage [0, end) with zero gaps and zero overlaps.
    2. Strict 1-to-1 source row rule/op/generator, carrier transition, and normal-entry signature
       binding for EVERY constructor (rejecting forged WordStep.deployedGate on acoustic/blank/tagged).
    3. Forward clean-state continuity and actual-channel agreement.
    4. Strict occurrence binding (iv.lo <= row_idx < iv.hi) matching rows[row_idx].field."""
    require(len(intervals) > 0, "empty word partition")
    stages_by_row = {st.row: st for st in stages if st.row < end}
    prev_hi = 0
    prev_clean = stages[0].src
    total_charge = 0
    for iv in intervals:
        if iv.lo < prev_hi:
            raise ValueError(("overlapping word intervals", prev_hi, iv.lo, iv.lean_ctor))
        if iv.lo > prev_hi:
            raise ValueError(("gap in word interval partition", prev_hi, iv.lo, iv.lean_ctor))
        require(iv.lo < iv.hi and iv.hi <= end, ("invalid word interval bounds", iv.lo, iv.hi, end))
        csrc, cdst, chans = _interval_stages(stages_by_row, iv.lo, iv.hi)
        require(iv.clean_src == prev_clean and iv.clean_src == csrc,
                ("broken word clean chain", iv.lo, iv.lean_ctor))
        require(iv.clean_dst == cdst, ("bad word clean dst", iv.lo, iv.lean_ctor))
        require(iv.actual_channels == chans,
                ("word actual channel mismatch", iv.lo, iv.lean_ctor))
        r0 = rows[iv.lo]
        in_chart, out_chart = charts[iv.lo], charts[iv.hi]
        if iv.lean_ctor == "WordStep.orbitalShift":
            require(iv.hi == iv.lo + 1 and iv.charge == 1 and r0.rule == "spin",
                    ("bad orbitalShift span/charge/rule", iv.lo, r0.rule))
            if not (isinstance(r0.generator, tuple) and r0.generator[0] == "I-W"):
                raise ValueError(("non-shift in orbitalShift", iv.lo, r0.generator))
            if iv.ideal_is_identity or iv.clean_dst == iv.clean_src:
                raise ValueError(("nonidentity orbital shift given identity ideal", iv.lo, r0.generator))
            require(in_chart == out_chart and not iv.normal_entries and not r0.field,
                    ("bad orbitalShift carrier/entries", iv.lo))
            arm = r0.generator[1]
            require(arm in (-1, 1) and arm != 0, ("trivial orbital arm", iv.lo, arm))
        elif iv.lean_ctor == "WordStep.taggedContact":
            require(iv.hi == iv.lo + 1 and iv.charge == 1 and r0.rule == "spin",
                    ("bad taggedContact span/charge/rule", iv.lo, r0.rule))
            if not (r0.step.op in ("write", "take") and r0.generator == "tagged exchange"):
                raise ValueError(("non-tagged in taggedContact", iv.lo, r0.step.op, r0.generator))
            if iv.ideal_is_identity or iv.clean_dst == iv.clean_src:
                raise ValueError(("nonidentity tagged exchange given identity ideal", iv.lo, r0.step.op))
            require(tuple(e[1] for e in iv.normal_entries) ==
                    ("NormalCategory.calibratedRow", "NormalCategory.propCrossing"),
                    ("bad taggedContact categories", iv.lo))
            if r0.step.op == "write":
                raw_name = "raw." + r0.wires[0]
                exp_out = in_chart + (raw_name,) if raw_name not in in_chart else in_chart
                require(out_chart == exp_out, ("bad write carrier transition", iv.lo))
            else:
                require(out_chart == in_chart, ("bad take carrier transition", iv.lo))
        elif iv.lean_ctor == "WordStep.deployedGate":
            if iv.hi != iv.lo + 1 or iv.charge != 1:
                raise ValueError(("bad deployedGate span/charge", iv.lo, iv.hi, iv.charge))
            if r0.rule != "spin":
                raise ValueError(("non-spin row assigned to deployedGate", iv.lo, r0.rule, r0.step.op))
            if r0.step.op in ("write", "take", "idle", "detach", "handoff"):
                raise ValueError(("incompatible op assigned to deployedGate", iv.lo, r0.step.op))
            if isinstance(r0.generator, tuple) and r0.generator[0] == "I-W":
                raise ValueError(("orbital shift assigned to deployedGate", iv.lo, r0.generator))
            if r0.step.op == "select" and r0.generator == ("central", "I-X"):
                raise ValueError(("selector-X counted standalone outside WordStep.selector", iv.lo))
            if r0.generator == "compensated identity" or iv.ideal_is_identity or iv.clean_dst == iv.clean_src:
                raise ValueError(("nonidentity deployed gate given identity ideal", iv.lo, r0.generator))
            if in_chart != out_chart:
                raise ValueError(("carrier-changing row assigned to deployedGate", iv.lo, in_chart, out_chart))
            if iv.normal_entries or r0.field:
                raise ValueError(("non-empty normal entries assigned to deployedGate", iv.lo, iv.normal_entries, r0.field))
        elif iv.lean_ctor == "WordStep.idleContact":
            if not (iv.hi == iv.lo + 1 and iv.charge == 1 and r0.rule == "spin"
                    and r0.step.op == "idle" and r0.generator == "compensated identity"):
                raise ValueError(("bad idleContact", iv.lo, r0.rule, r0.step.op, r0.generator))
            require(iv.ideal_is_identity and in_chart == out_chart,
                    ("idleContact must have identity ideal and fixed carrier", iv.lo))
            require(tuple(e[1] for e in iv.normal_entries) == ("NormalCategory.otherField",),
                    ("bad idleContact normal entries", iv.lo))
        elif iv.lean_ctor == "WordStep.selector":
            require(iv.hi == iv.lo + 5 and iv.charge == 4 and not iv.ideal_is_identity,
                    ("bad selector interval", iv.lo))
            require(r0.rule == "labs" and rows[iv.lo + 1].rule == "free"
                    and rows[iv.lo + 2].rule == "free"
                    and rows[iv.lo + 3].generator == ("central", "I-X")
                    and rows[iv.lo + 4].rule == "choose" and in_chart == out_chart,
                    ("bad selector rows/carrier", iv.lo))
            require(tuple(e[1] for e in iv.normal_entries) ==
                    ("NormalCategory.selector0", "NormalCategory.selector1"),
                    ("bad selector normal entries", iv.lo))
        elif iv.lean_ctor == "WordStep.receive":
            require(iv.hi == iv.lo + 2 and iv.charge == 2 and not iv.ideal_is_identity
                    and r0.rule == "receive" and rows[iv.lo + 1].rule == "free"
                    and in_chart == out_chart,
                    ("bad receive interval", iv.lo))
            require(tuple(e[1] for e in iv.normal_entries) == ("NormalCategory.receive",),
                    ("bad receive normal entries", iv.lo))
        elif iv.lean_ctor == "WordStep.physDetachHandoff":
            require(iv.hi == iv.lo + 2 and iv.charge == 2 and not iv.ideal_is_identity
                    and r0.step.op == "detach" and rows[iv.lo + 1].step.op == "handoff"
                    and in_chart == out_chart,
                    ("bad detachHandoff interval", iv.lo))
            require(tuple(e[1] for e in iv.normal_entries) == ("NormalCategory.matchedHeld",),
                    ("bad detachHandoff normal entries", iv.lo))
        elif iv.lean_ctor == "WordStep.acousticReset":
            require(iv.hi == iv.lo + 1 and iv.charge == 1 and r0.rule == "sound"
                    and r0.step.op in ("JC", "sign") and not iv.ideal_is_identity
                    and iv.clean_dst != iv.clean_src and in_chart == out_chart,
                    ("bad acousticReset", iv.lo))
            require(tuple(e[1] for e in iv.normal_entries) == ("NormalCategory.heldContact",),
                    ("bad acousticReset normal entries", iv.lo))
        elif iv.lean_ctor == "WordStep.blank":
            require(iv.hi == iv.lo + 1 and iv.charge == 1 and r0.rule == "blank"
                    and r0.step.op == "new" and not iv.ideal_is_identity
                    and out_chart == in_chart + r0.wires
                    and not iv.normal_entries and not r0.field,
                    ("bad blank", iv.lo))
        elif iv.lean_ctor == "WordStep.field":
            require(iv.hi == iv.lo + 1 and iv.charge == 0 and r0.rule == "field"
                    and iv.ideal_is_identity and in_chart == out_chart,
                    ("bad field", iv.lo))
            for _, cat, _ in iv.normal_entries:
                require(cat not in MACRO_NORMAL_CATEGORIES, ("macro category on primitive field", iv.lo, cat))
        elif iv.lean_ctor == "WordStep.legalMove[fairCoin]":
            require(iv.hi == iv.lo + 1 and iv.charge == 0
                    and r0.rule == "move" and r0.generator == "uniform"
                    and not iv.ideal_is_identity
                    and out_chart == in_chart + r0.wires and not iv.normal_entries
                    and iv.clean_dst != iv.clean_src,
                    ("bad legalMove[fairCoin]", iv.lo))
        elif iv.lean_ctor == "WordStep.legalMove[sealCoin]":
            require(iv.hi == iv.lo + 1 and iv.charge == 0
                    and r0.rule == "history" and r0.generator == "remember"
                    and not iv.ideal_is_identity and len(r0.wires) == 3
                    and r0.wires[0].startswith("coin.") and r0.wires[2].startswith("history.")
                    and out_chart == tuple(x for x in in_chart if x != r0.wires[0]) + (r0.wires[2],)
                    and not iv.normal_entries and iv.clean_dst != iv.clean_src,
                    ("bad legalMove[sealCoin]", iv.lo))
        else:
            raise ValueError(("unknown WordStep constructor", iv.lo, iv.lean_ctor))
        # Occurrence-bound normal price verification
        for row_idx, cat, tag in iv.normal_entries:
            if not (iv.lo <= row_idx < iv.hi):
                raise ValueError(("normal price occurrence outside step span", row_idx, iv.lo, iv.hi, tag))
            if tag not in rows[row_idx].field:
                raise ValueError(("reassigned word normal price occurrence", row_idx, tag, rows[row_idx].field))
            require(cat == _normal_category(tag), ("bad word normal category", row_idx, cat, tag))
        expected_tags = tuple(tag for k in range(iv.lo, iv.hi) for tag in rows[k].field)
        require(tuple(e[2] for e in iv.normal_entries) == expected_tags,
                ("word normal entries mismatch row fields", iv.lo, iv.hi))
        total_charge += iv.charge
        prev_hi = iv.hi
        prev_clean = iv.clean_dst
    require(prev_hi == end, ("word partition stopped early", prev_hi, end))
    expected_charge = sum(r.rule not in ("field", "move", "history", "labs") for r in rows[:end])
    require(total_charge == expected_charge, ("word partition charge mismatch", total_charge, expected_charge))
    return total_charge


def verify_acoustic_tours(intervals, rows, charts, end):
    """Verify every JC / sign acoustic tour in rows[:end] is an exact 7-interval central-controlled
    tour [shift(-1), sound(0), shift(-1), sound(0), shift(+1), sound(0), shift(+1)] with charge 7,
    3 heldContact occurrences at [lo+1, lo+3, lo+5], and carrier preservation (B-1RR)."""
    iv_by_lo = {iv.lo: iv for iv in intervals}
    tour_count = 0
    i = 0
    while i < end:
        s = rows[i].step
        if s.op in ("JC", "sign"):
            j = i
            while j < end and rows[j].step is s:
                j += 1
            require(j - i == 7, ("truncated acoustic tour", i, j - i, s.op))
            expected_ctors = (
                "WordStep.orbitalShift", "WordStep.acousticReset",
                "WordStep.orbitalShift", "WordStep.acousticReset",
                "WordStep.orbitalShift", "WordStep.acousticReset",
                "WordStep.orbitalShift",
            )
            expected_arms = (-1, None, -1, None, 1, None, 1)
            tour_ivs = [iv_by_lo[i + k] for k in range(7)]
            require(tuple(iv.lean_ctor for iv in tour_ivs) == expected_ctors,
                    ("bad acoustic tour constructors", i))
            for k, arm in enumerate(expected_arms):
                r = rows[i + k]
                iv = tour_ivs[k]
                require(iv.lo == i + k and iv.hi == i + k + 1 and iv.charge == 1,
                        ("bad acoustic tour step span/charge", i + k))
                if arm is not None:
                    require(r.generator == ("I-W", arm) and not iv.normal_entries,
                            ("bad acoustic tour shift", i + k, r.generator))
                else:
                    require(r.rule == "sound" and iv.normal_entries == ((i + k, "NormalCategory.heldContact", "compact held contact"),),
                            ("bad acoustic tour central contact", i + k, iv.normal_entries))
            require(charts[i] == charts[i + 7], ("acoustic tour changed carrier", i))
            tour_count += 1
            i = j
        else:
            i += 1
    require(tour_count > 0, "no acoustic tours verified")
    return tour_count


def simulate_jc_tour(central_controlled=True):
    """Exact Gaussian-rational (Q[i] pair (re, im)) simulation of one 7-row JC tour on
    3 orbitals x {vac, d0, d1} (matching ExecutedReplayAcoustic.lean, zero floating-point).
    Returns:
    - after_row1_ket: state after [shift(-1), sound] on |d1, orb=0>
    - coh_entry: density-matrix off-diagonal entry <|d0, orb=0| rho |vac, orb=0|>
      for initial superposition (|vac, 0> + |d1, 0>)/sqrt(2) after all 7 rows."""
    def _add_g(a, b):
        return (a[0] + b[0], a[1] + b[1])
    def _mul_neg_i(a):
        return (a[1], -a[0])
    def _mul_conj(a, b):
        return (a[0] * b[0] + a[1] * b[1], a[1] * b[0] - a[0] * b[1])

    def shift_vec(vec, arm_orb):
        out = {}
        for (st, o), amp in vec.items():
            o2 = arm_orb if o == 0 else (0 if o == arm_orb else o)
            out[(st, o2)] = _add_g(out.get((st, o2), (Q(0), Q(0))), amp)
        return {k: v for k, v in out.items() if v != (Q(0), Q(0))}

    def sound_vec(vec):
        out = {}
        for (st, o), amp in vec.items():
            if (not central_controlled) or o == 0:
                if st == "vac":
                    tgt, namp = ("vac", o), amp
                elif st == "d0":
                    tgt, namp = ("d1", o), _mul_neg_i(amp)
                else:
                    tgt, namp = ("d0", o), _mul_neg_i(amp)
            else:
                tgt, namp = (st, o), amp
            out[tgt] = _add_g(out.get(tgt, (Q(0), Q(0))), namp)
        return {k: v for k, v in out.items() if v != (Q(0), Q(0))}

    # Inactive-orbital test: start at |d1, orb=0>, apply shift(-1) then sound
    v0 = {("d1", 0): (Q(1), Q(0))}
    v1 = sound_vec(shift_vec(v0, 1))
    # Vacuum/doublet coherence test: start at (|vac, 0> + |d1, 0>) / sqrt(2), run full 7-row tour
    psi = {("vac", 0): (Q(1), Q(0)), ("d1", 0): (Q(1), Q(0))}
    for step_kind in ("s1", "snd", "s1", "snd", "s2", "snd", "s2"):
        if step_kind == "s1":
            psi = shift_vec(psi, 1)
        elif step_kind == "s2":
            psi = shift_vec(psi, 2)
        else:
            psi = sound_vec(psi)
    num = _mul_conj(psi.get(("d0", 0), (Q(0), Q(0))), psi.get(("vac", 0), (Q(0), Q(0))))
    coh_entry = (num[0] / 2, num[1] / 2)
    return v1, coh_entry


def verify_cx_refinement(intervals, rows, charts, end):
    """Verify every 47-row CX macro step inside rows[:end] refines cleanly into its 47 primitive
    WordIntervals (H[7] + full_cz[33] + H[7]), checking H shift arms (-1,-1,1,1), H central
    generator ('central','I-H') at area HALF, all 33 middle CZ shift/contact intervals directly,
    chronological order, charge 47, empty normal entries, and carrier preservation (B-2RR)."""
    iv_by_lo = {iv.lo: iv for iv in intervals}
    cx_count = 0
    i = 0
    while i < end:
        s = rows[i].step
        if s.op == "CX":
            j = i
            while j < end and rows[j].step is s:
                j += 1
            require(j - i == 47, ("truncated CX block", i, j - i))
            cx_ivs = [iv_by_lo[i + k] for k in range(47)]
            require(all(iv.lo == i + k and iv.hi == i + k + 1 and iv.charge == 1
                        and not iv.normal_entries and iv.lean_ctor in ("WordStep.orbitalShift", "WordStep.deployedGate")
                        for k, iv in enumerate(cx_ivs)),
                    ("bad CX primitive refinement", i))
            # Leading and trailing 7-row H tours on target wire
            c_wire, t_wire = s.wires
            expected_h_arms = (-1, None, -1, None, 1, None, 1)
            for h_off in (0, 40):
                for k, arm in enumerate(expected_h_arms):
                    r_h = rows[i + h_off + k]
                    iv_h = cx_ivs[h_off + k]
                    require(r_h.wires == (t_wire,), ("bad CX H target wire", i + h_off + k))
                    if arm is not None:
                        require(iv_h.lean_ctor == "WordStep.orbitalShift" and r_h.generator == ("I-W", arm),
                                ("bad CX H shift arm", i + h_off + k, r_h.generator))
                    else:
                        require(iv_h.lean_ctor == "WordStep.deployedGate"
                                and r_h.generator == ("central", "I-H") and r_h.area == HALF,
                                ("bad CX H central contact", i + h_off + k, r_h.generator, r_h.area))
            # Middle 33-row full CZ tour directly checked on cx_ivs[7:40]
            cz_deployed = [k for k in range(7, 40) if cx_ivs[k].lean_ctor == "WordStep.deployedGate"]
            cz_shifts = [k for k in range(7, 40) if cx_ivs[k].lean_ctor == "WordStep.orbitalShift"]
            require(len(cz_deployed) == 9 and len(cz_shifts) == 24,
                    ("bad CX middle CZ contact/shift counts", i, len(cz_deployed), len(cz_shifts)))
            for k in cz_deployed:
                r_cz = rows[i + k]
                require(r_cz.wires == (c_wire, t_wire) and r_cz.generator == ("P*P/ζ", c_wire, t_wire)
                        and r_cz.area == ("ζ", Q(1)),
                        ("bad CX middle CZ contact", i + k, r_cz.wires, r_cz.generator, r_cz.area))
            for k in cz_shifts:
                r_sh = rows[i + k]
                require(len(r_sh.wires) == 1 and r_sh.wires[0] in (c_wire, t_wire)
                        and isinstance(r_sh.generator, tuple) and r_sh.generator[0] == "I-W",
                        ("bad CX middle CZ shift", i + k, r_sh.wires, r_sh.generator))
            require(charts[i] == charts[i + 47], ("CX changed carrier", i))
            cx_count += 1
            i = j
        else:
            i += 1
    require(cx_count > 0, "no CX refinements verified")
    return cx_count


def compute_two_open_joint_laws(bare_rows, bare_stages):
    """Derive BOTH exact correlated joint laws at bare cut 22 (2.open, row 3467) directly from
    the ACTUAL extracted b.producer -> 2.admit -> 2.open.send steps of bare_rows[:3467]:
    - joint_hist_flag: (history.b, raw.b.flag) = {(0,0): 80/81, (0,1): 0, (1,0): 0, (1,1): 1/81}
    - joint_rawb_hist: (raw.b, history.b) = {(0,0): 72/81, (0,1): 0, (1,0): 8/81, (1,1): 1/81}
      with UNEQUAL marginals (8/9, 1/9) on raw.b vs (80/81, 1/81) on history.b!
    Also verifies correlated continuation through 2.open.return (bare_rows[3467:3469])."""
    prefix_steps = []
    seen = set()
    for r in bare_rows[:3467]:
        if id(r.step) not in seen:
            seen.add(id(r.step))
            prefix_steps.append(r.step)
    b_prod_steps = [s for s in prefix_steps if s.window == "b.producer"]
    admit1_steps = [s for s in prefix_steps if s.window == "1.admit"]
    admit2_steps = [s for s in prefix_steps if s.window == "2.admit"]
    send2_steps = [s for s in prefix_steps if s.window == "2.open.send"]
    require(tuple((s.op, s.wires) for s in b_prod_steps) == (
        ("new", ("b.spin",)),
        ("new", ("b.out",)),
        ("select", ("b.held", "b.spin")),
        ("receive", ("b.held", "b.spin", "b.out")),
        ("twirl", ("coin.b.spin", "b.spin")),
        ("seal", ("coin.b.spin", "b.spin", "history.b")),
        ("CX", ("b.spin", "b.out")),
    ), ("unexpected b.producer steps", b_prod_steps))
    require(tuple((s.op, s.wires) for s in admit1_steps) == (
        ("CX", ("b.out", "b")),
        ("CX", ("b", "b.out")),
        ("CX", ("b.out", "b")),
    ), ("unexpected 1.admit steps", admit1_steps))
    require(tuple((s.op, s.wires) for s in admit2_steps) == (
        ("CX", ("b.spin", "b.flag")),
        ("CX", ("b.flag", "b.spin")),
        ("CX", ("b.spin", "b.flag")),
    ), ("unexpected 2.admit steps", admit2_steps))
    require(tuple((s.op, s.wires) for s in send2_steps) == (
        ("write", ("b", "raw.b")),
        ("write", ("b.flag", "raw.b.flag")),
    ), ("unexpected 2.open.send steps", send2_steps))
    ret_steps = []
    seen_ret = set()
    for r in bare_rows[3467:3469]:
        if id(r.step) not in seen_ret:
            seen_ret.add(id(r.step))
            ret_steps.append(r.step)
    require(tuple((s.op, s.wires) for s in ret_steps) == (
        ("take", ("b.flag", "raw.b.flag")),
        ("take", ("b", "raw.b")),
    ), ("unexpected 2.open.return steps", ret_steps))
    st_by_row = {st.row: st for st in bare_stages}
    require(st_by_row[3466].dst == st_by_row[3467].src,
            "2.open.return does not resume from exact reached correlated state at row 3467")

    weights = ((0, Q(8, 9)), (1, Q(8, 81)), (2, Q(1, 81)))
    joint_hist_flag = {(0, 0): Q(0), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(0)}
    joint_rawb_hist = {(0, 0): Q(0), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(0)}
    for n, w in weights:
        regs = {"b.held": n, "b": 0, "b.flag": 0}
        for s in b_prod_steps:
            if s.op == "new":
                regs[s.wires[0]] = 0
            elif s.op == "select":
                regs[s.wires[1]] = 1 if regs[s.wires[0]] >= 2 else 0
            elif s.op == "receive":
                regs[s.wires[2]] = regs[s.wires[0]] if regs[s.wires[1]] == 0 else 0
            elif s.op == "twirl":
                pass
            elif s.op == "seal":
                regs[s.wires[2]] = regs[s.wires[1]]
            elif s.op == "CX":
                regs[s.wires[1]] ^= regs[s.wires[0]]
        for s in admit1_steps + admit2_steps:
            c, tgt = s.wires
            regs[tgt] ^= regs[c]
        for s in send2_steps:
            src_w, dst_w = s.wires
            regs[dst_w] = regs[src_w]
        (old_out, old_seal), _, _ = old.producer(1, n)
        require(regs["history.b"] == old_seal and regs["raw.b"] == old_out,
                ("producer eval mismatch", n, regs, old_out, old_seal))
        joint_hist_flag[(regs["history.b"], regs["raw.b.flag"])] += w
        joint_rawb_hist[(regs["raw.b"], regs["history.b"])] += w
    return joint_hist_flag, joint_rawb_hist


def verify_unequal_marginal_two_open(joint_rawb_hist, trace_right=True):
    """Verify the UNEQUAL-marginal correlated (raw.b, history.b) state at 2.open
    (matching ExecutedReplayTransfer.correlatedTwoOpenAsymState):
    - raw.b marginal (tracing history.b, right) = (8/9, 1/9)
    - history.b marginal (tracing raw.b, left) = (80/81, 1/81)
    - Rejects wrong-factor tracing (trace_right=False) and product factorization."""
    require(sum(joint_rawb_hist.values()) == Q(1), "asym 2.open not normalized")
    require(joint_rawb_hist == {
        (0, 0): Q(72, 81), (0, 1): Q(0), (1, 0): Q(8, 81), (1, 1): Q(1, 81),
    }, ("wrong asym 2.open joint law", joint_rawb_hist))
    if trace_right:
        delivered = (joint_rawb_hist[(0, 0)] + joint_rawb_hist[(0, 1)],
                     joint_rawb_hist[(1, 0)] + joint_rawb_hist[(1, 1)])
    else:
        delivered = (joint_rawb_hist[(0, 0)] + joint_rawb_hist[(1, 0)],
                     joint_rawb_hist[(0, 1)] + joint_rawb_hist[(1, 1)])
    if delivered != (Q(8, 9), Q(1, 9)):
        raise ValueError(("wrong-factor trace on unequal-marginal 2.open state", delivered))
    return delivered


def verify_interpreted_word_observations(bell_ivs, bell_rows, bell_charts,
                                         bare_cut_ivs, bare_rows, bare_charts, bare_cut_ends,
                                         *, mutate=None):
    """End-to-end exact cyclotomic (Z[zeta_8]) interpreter driven directly by the verified
    WordInterval lists (bare_cut_ivs, bell_ivs) from row 0 onward (ZERO calls to old.producer,
    old.reached_prefixes, or old.process_results during forward simulation):
    1. Executes the shared prefix [0, 3469) ONCE from row 0 on all 64 basis inputs
       (a_in, b_in, f_in, d_in) with NONZERO warm qubits (a=b=a.flag=b.flag=1), snapshotting
       every cut j < 23 and the exact fork state at row 3469.
    2. Continues the bare branch [3469, 3609) from that EXACT fork state, snapshotting every
       cut j >= 23, and ACTUALLY COMPUTES the partial trace over Rest_j via the explicit
       coordinate bijection e_coord_j : chart_j <-> Marked_j x Rest_j across all 45 cuts x
       4,096 input matrix units (plus unequal-marginal (raw.b, history.b) at 2.open).
    3. Continues the Bell branch [3469, 11931) from that EXACT SAME fork state through
       a.parity, b.parity, a.flight, a.unload, b.flight, b.unload, all 307 steps of handler
       (exact Z[zeta_8]), receipt.send, and BOTH exterior TaggedRadiationContact pullbacks,
       verifying all 16 physical producer inputs AND all 4,096 Kraus entries + 256 YES entries."""
    # Exact Z[zeta_8] arithmetic: (c0, c1, c2, c3) = c0 + c1*w + c2*w^2 + c3*w^3, w^4 = -1
    def _add_z(x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])
    def _sub_z(x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])
    def _mul_w(z):
        return (-z[3], z[0], z[1], z[2])
    def _mul_neg_i(z):
        return (z[2], z[3], -z[0], -z[1])
    def _mul_pos_i(z):
        return (-z[2], -z[3], z[0], z[1])
    def _conj_z(z):
        return (z[0], -z[3], -z[2], -z[1])
    def _mul_z(x, y):
        return (
            x[0] * y[0] - x[1] * y[3] - x[2] * y[2] - x[3] * y[1],
            x[0] * y[1] + x[1] * y[0] - x[2] * y[3] - x[3] * y[2],
            x[0] * y[2] + x[1] * y[1] + x[2] * y[0] - x[3] * y[3],
            x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0],
        )
    ZERO_Z = (0, 0, 0, 0)
    ONE_Z = (1, 0, 0, 0)

    def _group_steps(intervals, rows):
        groups = []
        idx = 0
        n_iv = len(intervals)
        while idx < n_iv:
            iv = intervals[idx]
            if iv.lean_ctor == "WordStep.physDetachHandoff":
                require(iv.hi == iv.lo + 2, ("bad detach/handoff interval", iv))
                groups.append((rows[iv.lo].step, [iv], iv.lo + 1))
                groups.append((rows[iv.lo + 1].step, [iv], iv.hi))
                idx += 1
                continue
            st = rows[iv.lo].step
            step_ivs = [iv]
            j = idx + 1
            while j < n_iv and intervals[j].lean_ctor != "WordStep.physDetachHandoff" and rows[intervals[j].lo].step is st:
                step_ivs.append(intervals[j])
                j += 1
            groups.append((st, step_ivs, step_ivs[-1].hi))
            idx = j
        return groups

    def _run_steps(groups, wires, kets, h_count, *, stop_rows=None, skip_handler=False,
                   leak_a_held=False):
        wires = list(wires)
        widx = {w: k for k, w in enumerate(wires)}
        kets = {key: dict(vec) for key, vec in kets.items()}
        snaps = {}
        handler_steps = []
        for s, step_ivs, end_row in groups:
            op = s.op
            ws = s.wires
            if skip_handler and s.window == "handler":
                handler_steps.append((op, ws))
                if stop_rows and end_row in stop_rows:
                    snaps[end_row] = (tuple(wires), {k: dict(v) for k, v in kets.items()}, h_count)
                continue
            if op == "field":
                require(step_ivs[0].lean_ctor == "WordStep.field" and all(w in widx for w in ws),
                        ("bad interpreted field step", s))
            elif op == "idle":
                require(step_ivs[0].lean_ctor.startswith("WordStep.idleContact"),
                        ("bad interpreted idle step", s))
            elif op in ("JC", "sign", "X-", "X+"):
                require(len(step_ivs) == 7 and ws[0] in ("az", "bz", "ax", "bx"),
                        ("bad interpreted preflight acoustic step", s, len(step_ivs)))
            elif op == "new":
                require(len(step_ivs) == 1 and step_ivs[0].lean_ctor == "WordStep.blank",
                        ("bad interpreted blank step", s))
                w = ws[0]
                require(w not in widx, ("duplicate blank wire", w))
                widx[w] = len(wires)
                wires.append(w)
                kets = {k: {b + (0,): amp for b, amp in vec.items()} for k, vec in kets.items()}
            elif op == "select":
                sel_cnt = sum(iv.lean_ctor == "WordStep.selector" for iv in step_ivs)
                require(sel_cnt == 3, ("bad selector iteration count", s, sel_cnt))
                hi_i, sp_i = widx[ws[0]], widx[ws[1]]
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        n_occ, sp = b[hi_i], b[sp_i]
                        for j_lvl in (0, 1):
                            if n_occ == j_lvl:
                                sp ^= 1
                                amp = _mul_neg_i(amp)
                        sp ^= 1
                        b2 = b[:sp_i] + (sp,) + b[sp_i + 1:]
                        nxt[b2] = _add_z(nxt.get(b2, ZERO_Z), amp)
                    new_kets[k] = {b: a for b, a in nxt.items() if a != ZERO_Z}
                kets = new_kets
            elif op == "receive":
                rec_cnt = sum(iv.lean_ctor == "WordStep.receive" for iv in step_ivs)
                require(rec_cnt == 3, ("bad receive count", s, rec_cnt))
                hi_i, sp_i, out_i = widx[ws[0]], widx[ws[1]], widx[ws[2]]
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        n_occ, sp, out_v = b[hi_i], b[sp_i], b[out_i]
                        if sp == 0:
                            if n_occ == 1 and out_v == 0:
                                if leak_a_held and s.window == "a.producer":
                                    out_v = 1  # Attack A: fail to clear a.held (which-path leak!)
                                else:
                                    n_occ, out_v = 0, 1
                                amp = _mul_neg_i(amp)
                            elif n_occ == 0 and out_v == 1:
                                n_occ, out_v = 1, 0
                                amp = _mul_neg_i(amp)
                        if out_v == 1:
                            amp = _mul_pos_i(amp)  # S phase
                        bl = list(b)
                        bl[hi_i], bl[out_i] = n_occ, out_v
                        b2 = tuple(bl)
                        nxt[b2] = _add_z(nxt.get(b2, ZERO_Z), amp)
                    new_kets[k] = {b: a for b, a in nxt.items() if a != ZERO_Z}
                kets = new_kets
            elif op == "twirl":
                require(step_ivs[0].lean_ctor == "WordStep.legalMove[fairCoin]",
                        ("bad twirl start", s))
                coin_w, tgt_w = ws
                t_i = widx[tgt_w]
                widx[coin_w] = len(wires)
                wires.append(coin_w)
                kets = {k: {b + (b[t_i],): amp for b, amp in vec.items()} for k, vec in kets.items()}
            elif op == "seal":
                require(len(step_ivs) == 1 and step_ivs[0].lean_ctor == "WordStep.legalMove[sealCoin]",
                        ("bad seal step", s))
                coin_w, tgt_w, hist_w = ws
                c_i, t_i = widx[coin_w], widx[tgt_w]
                wires = [w for w in wires if w != coin_w] + [hist_w]
                widx = {w: i for i, w in enumerate(wires)}
                kets = {
                    k: {b[:c_i] + b[c_i + 1:] + (b[t_i],): amp for b, amp in vec.items()}
                    for k, vec in kets.items()
                }
            elif op == "CX":
                require(len(step_ivs) == 47, ("bad CX step length", s, len(step_ivs)))
                c_i, t_i = widx[ws[0]], widx[ws[1]]
                kets = {
                    k: {(b[:t_i] + (b[t_i] ^ b[c_i],) + b[t_i + 1:] if b[c_i] else b): amp
                        for b, amp in vec.items()}
                    for k, vec in kets.items()
                }
            elif op == "H":
                require(len(step_ivs) == 7, ("bad H step length", s, len(step_ivs)))
                t_i = widx[ws[0]]
                h_count += 1
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        b0 = b[:t_i] + (0,) + b[t_i + 1:]
                        b1 = b[:t_i] + (1,) + b[t_i + 1:]
                        nxt[b0] = _add_z(nxt.get(b0, ZERO_Z), amp)
                        nxt[b1] = (_sub_z if b[t_i] else _add_z)(nxt.get(b1, ZERO_Z), amp)
                    new_kets[k] = {b: a for b, a in nxt.items() if a != ZERO_Z}
                kets = new_kets
            elif op == "X":
                t_i = widx[ws[0]]
                kets = {
                    k: {b[:t_i] + (1 - b[t_i],) + b[t_i + 1:]: amp for b, amp in vec.items()}
                    for k, vec in kets.items()
                }
            elif op == "T":
                t_i = widx[ws[0]]
                kets = {
                    k: {b: (_mul_w(amp) if b[t_i] else amp) for b, amp in vec.items()}
                    for k, vec in kets.items()
                }
            elif op == "link":
                src_i, dst_i = widx[ws[0]], widx[ws[1]]
                kets = {
                    k: {(b[:dst_i] + (b[dst_i] ^ b[src_i],) + b[dst_i + 1:] if b[src_i] else b): amp
                        for b, amp in vec.items()}
                    for k, vec in kets.items()
                }
            elif op in ("write", "take"):
                require(len(step_ivs) == 1 and step_ivs[0].lean_ctor.startswith("WordStep.taggedContact"),
                        ("bad tagged write/take", s))
                src_w, dst_w = ws
                if dst_w not in widx:
                    widx[dst_w] = len(wires)
                    wires.append(dst_w)
                    kets = {k: {b + (0,): amp for b, amp in vec.items()} for k, vec in kets.items()}
                s_i, d_i = widx[src_w], widx[dst_w]
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        bl = list(b)
                        bl[s_i], bl[d_i] = bl[d_i], bl[s_i]
                        nxt[tuple(bl)] = amp
                    new_kets[k] = nxt
                kets = new_kets
            elif op == "detach":
                mp_i, occ_i, tag_i = widx[ws[0]], widx[ws[1]], widx[ws[2]]
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        bl = list(b)
                        bl[occ_i] = bl[mp_i]
                        bl[tag_i] = 1
                        bl[mp_i] = 0
                        nxt[tuple(bl)] = amp
                    new_kets[k] = nxt
                kets = new_kets
            elif op == "handoff":
                occ_i, dst_i = widx[ws[0]], widx[ws[1]]
                new_kets = {}
                for k, vec in kets.items():
                    nxt = {}
                    for b, amp in vec.items():
                        bl = list(b)
                        bl[dst_i] = bl[occ_i]
                        bl[occ_i] = 0
                        nxt[tuple(bl)] = amp
                    new_kets[k] = nxt
                kets = new_kets
            else:
                raise ValueError(("unexpected physical step op", op, s))
            if stop_rows and end_row in stop_rows:
                snaps[end_row] = (tuple(wires), {k: dict(v) for k, v in kets.items()}, h_count)
        return tuple(wires), kets, h_count, snaps, handler_steps

    # (1) Post-fork and full bare structural chain across all 45 cuts
    bare_full_ivs = bare_cut_ivs[-1]
    for j, cut_ivs in enumerate(bare_cut_ivs):
        require(bare_full_ivs[:len(cut_ivs)] == cut_ivs,
                ("bare cut is not a structural prefix of full bare word", j))
        if j > 0:
            require(len(bare_cut_ivs[j - 1]) < len(cut_ivs),
                    ("non-increasing bare cut word length", j))

    # Build grouped chronological steps for shared prefix [0, 3469), bare suffix, Bell suffix
    prefix_n = next(idx for idx, iv in enumerate(bare_full_ivs) if iv.hi == 3469) + 1
    prefix_ivs = bare_full_ivs[:prefix_n]
    bare_suf_ivs = bare_full_ivs[prefix_n:]
    bell_suf_ivs = bell_ivs[prefix_n:]
    require(bell_ivs[:prefix_n] == prefix_ivs, "Bell/bare shared prefix interval mismatch")

    prefix_groups = _group_steps(prefix_ivs, bare_rows)
    bare_suf_groups = _group_steps(bare_suf_ivs, bare_rows)
    bell_suf_groups = _group_steps(bell_suf_ivs, bell_rows)

    # Apply optional mutation for negative controls (Controls 39-43)
    if mutate == "bell_cx_flip":
        # Replace one CX in a.parity (preserving H-count = 6!) so Kraus simulation detects it
        bell_suf_groups = [
            (replace(s, wires=(s.wires[1], s.wires[0])) if (s.window == "a.parity" and s.op == "CX" and s.wires == ("a", "az")) else s, ivs, er)
            for s, ivs, er in bell_suf_groups
        ]
    elif mutate == "swap_a_unload":
        # Swap az.wire <-> ax.wire sources in a.unload links (both wires live before a.unload)
        def _swap_unload(s):
            if s.window == "a.unload" and s.op == "link":
                if s.wires == ("az.wire", "za"):
                    return replace(s, wires=("ax.wire", "za"))
                if s.wires == ("ax.wire", "xa"):
                    return replace(s, wires=("az.wire", "xa"))
            return s
        bell_suf_groups = [(_swap_unload(s), ivs, er) for s, ivs, er in bell_suf_groups]
    elif mutate == "drop_handler_t":
        dropped = False
        new_bg = []
        for s, ivs, er in bell_suf_groups:
            if (not dropped) and s.window == "handler" and s.op == "T":
                dropped = True
                continue
            new_bg.append((s, ivs, er))
        bell_suf_groups = new_bg
    elif mutate == "break_1_admit":
        # Replace 3-CX swap in 1.admit with a single CX (corrupted by warm b=1!)
        kept = 0
        new_pg = []
        for s, ivs, er in prefix_groups:
            if s.window == "1.admit" and s.op == "CX":
                kept += 1
                if kept > 1:
                    continue
            new_pg.append((s, ivs, er))
        prefix_groups = new_pg
    elif mutate == "corrupt_3_0_handoff":
        bare_suf_groups = [
            (replace(s, wires=("occupied.F", "D")) if (s.window == "3.0" and s.op == "handoff") else s, ivs, er)
            for s, ivs, er in bare_suf_groups
        ]
    elif mutate == "delete_2_open_send":
        prefix_groups = [
            (s, ivs, er) for s, ivs, er in prefix_groups
            if not (s.window == "2.open.send" and s.op == "write" and s.wires == ("b", "raw.b"))
        ]
    elif mutate == "bell_hidden_leak":
        # Attack B (prop:priorread): insert CX('a', 'az.spent') right after a.parity
        new_bg = []
        inserted = False
        cx_sample_ivs = next(ivs for s, ivs, _ in bell_suf_groups if s.op == "CX")
        for s, ivs, er in bell_suf_groups:
            new_bg.append((s, ivs, er))
            if (not inserted) and s.window == "a.parity" and s.op == "CX" and s.wires == ("az.record", "az.spent"):
                new_bg.append((replace(s, wires=("a", "az.spent")), cx_sample_ivs, er))
                inserted = True
        bell_suf_groups = new_bg
    elif mutate == "drop_bell_twirl":
        # Attack C: delete a twirl step in a.parity
        dropped = False
        new_bg = []
        for s, ivs, er in bell_suf_groups:
            if (not dropped) and s.window == "a.parity" and s.op == "twirl":
                dropped = True
                continue
            new_bg.append((s, ivs, er))
        bell_suf_groups = new_bg

    # Verify arbitrary-reference invariance (ref never touched) and warm-register acoustic reset
    # on all 16 warm inputs bits(4) (connecting to ExecutedReplaySourceBridge.tensorLeftIdKraus
    # and warm_reset_density_eq).
    require(all("ref" not in r.wires for r in bell_rows)
            and all("ref" not in r.wires for r in bare_rows),
            "ref wire touched by schedule")
    preflight_ac_steps = sum(
        1 for s, _, _ in prefix_groups
        if s.window == "preflight" and s.op in ("JC", "sign", "X-", "X+")
    )
    require(preflight_ac_steps == 365 and old.banks() == 155,
            ("preflight warm-reset acoustic bank mismatch", preflight_ac_steps))

    # Initialize all 64 basis kets (a_in, b_in, f_in, d_in) with NONZERO warm qubits a=b=a.flag=b.flag=1!
    init_wires = list(bare_charts[0])
    init_idx = {w: k for k, w in enumerate(init_wires)}
    init_kets = {}
    for a_in, b_in in product(range(4), repeat=2):
        for f_in, d_in in old.bits(2):
            vec = [0] * len(init_wires)
            vec[init_idx["a"]] = 1
            vec[init_idx["b"]] = 1
            vec[init_idx["a.flag"]] = 1
            vec[init_idx["b.flag"]] = 1
            vec[init_idx["a.held"]] = a_in
            vec[init_idx["b.held"]] = b_in
            vec[init_idx["m+.F"]] = f_in
            vec[init_idx["m+.D"]] = d_in
            vec[init_idx["ref"]] = d_in
            init_kets[(a_in, b_in, f_in, d_in)] = {tuple(vec): ONE_Z}

    # Execute shared prefix [0, 3469) ONCE and snapshot all pre-fork cuts + exact fork state
    pre_stops = {bare_cut_ends[j] for j in range(23)} | {3469}
    fork_wires, fork_kets, fork_h, pre_snaps, _ = _run_steps(
        prefix_groups, init_wires, init_kets, 0, stop_rows=pre_stops,
        leak_a_held=(mutate == "a_producer_no_clear"),
    )
    require(3469 in pre_snaps and fork_h == 2, ("bad shared prefix fork state", fork_h))

    # Continue bare branch [3469, 3609) from the EXACT reached fork state
    post_stops = {bare_cut_ends[j] for j in range(23, 45)}
    _, _, _, post_snaps, _ = _run_steps(
        bare_suf_groups, fork_wires, fork_kets, fork_h, stop_rows=post_stops
    )
    all_bare_snaps = {**pre_snaps, **post_snaps}

    # Helper for target bare reduced density matrix on Marked_j
    def _ideal_port(n, site):
        return (n, 0) if n < 2 else (site, 1)
    def _nom(x, y):
        return (x < 2 and y < 2) or (x == y >= 2)

    # Verify ALL 45 bare cuts by ACTUAL partial trace over Rest_j via explicit e_coord_j!
    for j in range(45):
        end = bare_cut_ends[j]
        snap_wires, snap_kets, snap_h = all_bare_snaps[end]
        chart = bare_charts[end]
        require(snap_wires == chart, ("bare cut wire chart mismatch", j, end))
        if j < 11:
            marked = ()
        elif j < 22:
            marked = ("raw.b",)
        elif j < 34:
            marked = ("raw.b", "raw.b.flag")
        elif j < 44:
            marked = ("raw.b", "raw.b.flag", "raw.F")
        else:
            marked = ("raw.b", "raw.b.flag", "raw.F", "raw.D")
        if not all(w in snap_wires for w in marked):
            raise ValueError(("interpreted bare partial-trace mismatch: missing marked wire", j, marked))
        rest = tuple(w for w in snap_wires if w not in marked)
        require(len(marked) + len(rest) == len(snap_wires)
                and set(marked) | set(rest) == set(snap_wires)
                and set(marked).isdisjoint(rest)
                and "ref" in rest and "history.a" in rest and "history.b" in rest,
                ("invalid Marked x Rest coordinate identification", j, marked))
        s_idx = {w: k for k, w in enumerate(snap_wires)}
        m_pos = tuple(s_idx[w] for w in marked)
        r_pos = tuple(s_idx[w] for w in rest)
        denom = 2 ** snap_h
        # Index each ket's terms by exact Rest_j tuple for exact partial trace
        by_rest = {}
        for key, vec in snap_kets.items():
            tbl = defaultdict(list)
            for b, amp in vec.items():
                rv = tuple(b[p] for p in r_pos)
                mv = tuple(b[p] for p in m_pos)
                tbl[rv].append((mv, amp))
            by_rest[key] = tbl
        # Check ALL 64 x 64 = 4,096 input matrix units via actual partial trace over Rest_j!
        keys = list(snap_kets.keys())
        for k1 in keys:
            t1 = by_rest[k1]
            a1, b1, f1, d1 = k1
            ib1, fb1 = _ideal_port(b1, 1)
            for k2 in keys:
                t2 = by_rest[k2]
                a2, b2, f2, d2 = k2
                ib2, fb2 = _ideal_port(b2, 1)
                traced = {}
                for rv, entries1 in t1.items():
                    entries2 = t2.get(rv)
                    if not entries2:
                        continue
                    for mv1, amp1 in entries1:
                        for mv2, amp2 in entries2:
                            prod = _mul_z(amp1, _conj_z(amp2))
                            traced[(mv1, mv2)] = _add_z(traced.get((mv1, mv2), ZERO_Z), prod)
                traced = {mm: val for mm, val in traced.items() if val != ZERO_Z}
                # Expected partial-trace output on Marked_j
                if j < 11:
                    expected = {((), ()): (denom, 0, 0, 0)} if k1 == k2 else {}
                elif j < 22:
                    ok = (a1 == a2 and _nom(b1, b2) and f1 == f2 and d1 == d2)
                    expected = {((ib1,), (ib2,)): (denom, 0, 0, 0)} if ok else {}
                elif j < 34:
                    ok = (a1 == a2 and _nom(b1, b2) and f1 == f2 and d1 == d2)
                    expected = {((ib1, fb1), (ib2, fb2)): (denom, 0, 0, 0)} if ok else {}
                elif j < 44:
                    ok = (a1 == a2 and _nom(b1, b2) and d1 == d2)
                    expected = {((ib1, fb1, f1), (ib2, fb2, f2)): (denom, 0, 0, 0)} if ok else {}
                else:
                    ok = (a1 == a2 and _nom(b1, b2) and d1 == d2)
                    expected = {((ib1, fb1, f1, d1), (ib2, fb2, f2, d2)): (denom, 0, 0, 0)} if ok else {}
                if traced != expected:
                    raise ValueError(("interpreted bare partial-trace mismatch", j, k1, k2, traced, expected))

    # Also verify unequal-marginal (raw.b, history.b) at cut 22 (2.open) directly by tracing reached[22]
    w22, k22, h22 = all_bare_snaps[bare_cut_ends[22]]
    i22 = {w: k for k, w in enumerate(w22)}
    rb_i, hb_i = i22["raw.b"], i22["history.b"]
    asym_sim = {(0, 0): Q(0), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(0)}
    for b_in, wt in ((0, Q(8, 9)), (1, Q(8, 81)), (2, Q(1, 81))):
        vec = k22[(0, b_in, 0, 0)]
        for b, amp in vec.items():
            p_term = _mul_z(amp, _conj_z(amp))[0]
            asym_sim[(b[rb_i], b[hb_i])] += wt * Q(p_term, 2 ** h22)
    verify_unequal_marginal_two_open(asym_sim, trace_right=True)

    # (2) Continue Bell branch [3469, 11931) from the EXACT SAME fork state!
    bell_init_kets = {(a_in, b_in): dict(fork_kets[(a_in, b_in, 0, 0)])
                      for a_in, b_in in product(range(4), repeat=2)}
    bell_end_wires, bell_end_kets, bell_h, _, handler_steps = _run_steps(
        bell_suf_groups, fork_wires, bell_init_kets, fork_h, skip_handler=True
    )
    require(bell_h == 6, ("interpreted Bell circuit H-count mismatch", bell_h))

    # Directly simulate the extracted handler circuit from bell_ivs in exact Z[zeta_8]
    h_wires = ["za", "zb", "xa", "xb", "fa", "fb"]
    for op, ws in handler_steps:
        if op == "new":
            h_wires.append(ws[0])
    h_idx = {w: k for k, w in enumerate(h_wires)}
    if not ("result" in h_idx and "read" in h_idx and "spent" in h_idx):
        raise ValueError(("unexpected extracted handler structure", len(handler_steps)))
    handler_result = {}
    for rec in old.bits(6):
        st = {rec + (0,) * (len(h_wires) - 6): ONE_Z}
        for op, ws in handler_steps:
            if op == "new":
                continue
            elif op == "X":
                k = h_idx[ws[0]]
                st = {b[:k] + (1 - b[k],) + b[k + 1:]: v for b, v in st.items()}
            elif op == "CX":
                c, tg = h_idx[ws[0]], h_idx[ws[1]]
                st = {(b[:tg] + (b[tg] ^ b[c],) + b[tg + 1:] if b[c] else b): v for b, v in st.items()}
            elif op == "T":
                k = h_idx[ws[0]]
                st = {b: (_mul_w(v) if b[k] else v) for b, v in st.items()}
            elif op == "H":
                k = h_idx[ws[0]]
                nxt = {}
                for b, v in st.items():
                    b0 = b[:k] + (0,) + b[k + 1:]
                    b1 = b[:k] + (1,) + b[k + 1:]
                    nxt[b0] = _add_z(nxt.get(b0, ZERO_Z), v)
                    nxt[b1] = (_sub_z if b[k] else _add_z)(nxt.get(b1, ZERO_Z), v)
                st = {b: v for b, v in nxt.items() if v != ZERO_Z}
            else:
                raise ValueError(("unexpected handler op", op))
        if len(st) != 1:
            raise ValueError(("handler simulation mismatch: superposition remained", rec))
        ((final_b, amp),) = st.items()
        if amp != (64, 0, 0, 0) or final_b[:6] != rec:
            raise ValueError(("handler simulation mismatch: wrong amplitude or disturbed input", rec, amp))
        for scratch in ("t0", "t1", "t2", "t3", "t4", "t5", "t6"):
            if final_b[h_idx[scratch]] != 0:
                raise ValueError(("handler simulation mismatch: dirty scratch", rec, scratch))
        res_bit = final_b[h_idx["result"]]
        if not (res_bit == final_b[h_idx["read"]] == final_b[h_idx["spent"]] == old.handler(rec)):
            raise ValueError(("handler simulation mismatch: wrong output", rec, res_bit))
        handler_result[rec] = res_bit

    # Verify exact Bell terminal wire chart (blocks deleting any Bell twirl or blank allocation!)
    handler_alloc = set(h_wires[6:])
    expected_bell_wires = tuple(w for w in bell_charts[-1] if w not in handler_alloc)
    if bell_end_wires != expected_bell_wires:
        raise ValueError(("interpreted Bell wire chart mismatch", bell_end_wires, expected_bell_wires))

    # Apply BOTH exterior TaggedRadiationContact pullbacks (raw.b <-> b, raw.b.flag <-> b.flag)
    # and compute the COMPLETE 512->128 counted-grouped delivered matrices on FULL Port R =
    # R x ((A, B) x (f_A, f_B)) via EXACT partial trace over bell_hid ONLY!
    # Retain ref, a, raw.b, a.flag, raw.b.flag, history.a, history.b, and all 6 arrival records
    # in bell_vis so NONE of them are ever traced out in bell_hid (closing B-3RRR-4).
    b_idx = {w: k for k, w in enumerate(bell_end_wires)}
    ref_i = b_idx["ref"]
    a_i, b_i, rb_i = b_idx["a"], b_idx["b"], b_idx["raw.b"]
    af_i, bf_i, rbf_i = b_idx["a.flag"], b_idx["b.flag"], b_idx["raw.b.flag"]
    ha_i, hb_i = b_idx["history.a"], b_idx["history.b"]
    rec_pos = tuple(b_idx[w] for w in ("za", "zb", "xa", "xb", "fa", "fb"))
    bell_vis = ("ref", "a", "raw.b", "a.flag", "raw.b.flag",
                "history.a", "history.b", "za", "zb", "xa", "xb", "fa", "fb")
    require(set(bell_vis).issubset(set(bell_end_wires)), ("missing Bell visible/record wires", bell_vis))
    bell_hid = tuple(w for w in bell_end_wires if w not in bell_vis)
    hid_pos = tuple(b_idx[w] for w in bell_hid)

    # Terminal-interface adversarial probes (Controls 48-54; inactive when mutate is None).
    # Each perturbation is tested strictly through reached-state support and raw 512-record /
    # grouped 128-outcome Hidden-traced matrix-unit verification below!
    def _apply_terminal_probe(kets, mode):
        if mode == "flip_history_a":
            return {k: {b[:ha_i] + (1 - b[ha_i],) + b[ha_i + 1:]: v for b, v in vec.items()}
                    for k, vec in kets.items()}
        if mode == "flip_history_b":
            return {k: {b[:hb_i] + (1 - b[hb_i],) + b[hb_i + 1:]: v for b, v in vec.items()}
                    for k, vec in kets.items()}
        if mode == "flip_a_flag":
            return {k: {b[:af_i] + (1 - b[af_i],) + b[af_i + 1:]: v for b, v in vec.items()}
                    for k, vec in kets.items()}
        if mode == "flip_raw_b_flag":
            return {k: {b[:rbf_i] + (1 - b[rbf_i],) + b[rbf_i + 1:]: v for b, v in vec.items()}
                    for k, vec in kets.items()}
        if mode == "flip_bell_offdiag_phase":
            # Diagonal Z_a phase: preserves EVERY outcome probability and EVERY diagonal entry,
            # flipping ONLY off-diagonal output-port entries with a1 != a2!
            return {k: {b: (tuple(-c for c in v) if b[a_i] == 1 else v) for b, v in vec.items()}
                    for k, vec in kets.items()}
        if mode == "swap_history_ab":
            # Reversible (0,0)-fixing permutation exchanging history.a <-> history.b
            def _swap_h(b):
                bl = list(b)
                bl[ha_i], bl[hb_i] = bl[hb_i], bl[ha_i]
                return tuple(bl)
            return {k: {_swap_h(b): v for b, v in vec.items()} for k, vec in kets.items()}
        if mode == "cnot_history_a_by_b":
            # Reversible (0,0)-fixing CNOT: history.a ^= history.b
            def _cnot_h(b):
                bl = list(b)
                bl[ha_i] = bl[ha_i] ^ bl[hb_i]
                return tuple(bl)
            return {k: {_cnot_h(b): v for b, v in vec.items()} for k, vec in kets.items()}
        return kets

    if mutate in ("flip_history_a", "flip_history_b", "flip_a_flag", "flip_raw_b_flag", "flip_bell_offdiag_phase"):
        bell_end_kets = _apply_terminal_probe(bell_end_kets, mutate)
    elif mutate == "swap_history_ab_phys":
        bell_end_kets = _apply_terminal_probe(bell_end_kets, "swap_history_ab")
    elif mutate == "cnot_history_a_by_b_phys":
        bell_end_kets = _apply_terminal_probe(bell_end_kets, "cnot_history_a_by_b")

    # Loop 1: ALL 16 x 16 = 256 physical producer matrix units (a1, b1) x (a2, b2) from row 0!
    # Verifies:
    # (1) Reached-state raw support on every nonzero ket term (s_hist == src_fl == rec[4:],
    #     out_flags == rec[4:], y_val == old.handler(rec));
    # (2) Raw 512-record bellRawInstrument blocks (hsupport + hblock per ExecutedReplayCuts.lean:144-157)
    #     strictly via pure Tr_{bell_hid};
    # (3) Grouped 128-outcome counted(s_hist, rec, y_val) delivered matrices on FULL Port R =
    #     R x ((A, B) x (f_A, f_B)) (incl. |flags(c)><flags(c)|).
    phys_by_s_rec_hid = {}
    for a_in, b_in in product(range(4), repeat=2):
        src_fl = (0 if a_in < 2 else 1, 0 if b_in < 2 else 1)
        tbl = defaultdict(list)
        for b, amp in bell_end_kets[(a_in, b_in)].items():
            if amp == ZERO_Z:
                continue
            # Verify post-receipt.send cleared memory slots b and b.flag so TaggedRadiationContact.fire
            # swaps (raw.b, b) and (raw.b.flag, b.flag) with common phase (-i)(-i) = -1.
            require(b[b_i] == 0 and b[bf_i] == 0,
                    ("interpreted Bell receipt.send cleared-slot mismatch", a_in, b_in, b[b_i], b[bf_i]))
            s_hist = (b[ha_i], b[hb_i])
            rec = tuple(b[p] for p in rec_pos)
            out_flags = (b[af_i], b[rbf_i])
            y_val = handler_result[rec]
            if not (s_hist == src_fl and s_hist == rec[4:] and out_flags == rec[4:]
                    and y_val == old.handler(rec)):
                raise ValueError(("interpreted Bell reached-state support mismatch",
                                  (a_in, b_in), src_fl, s_hist, rec, out_flags, y_val))
            port = (b[ref_i], (b[a_i], b[rb_i]), out_flags)
            hid = tuple(b[p] for p in hid_pos)
            tbl[(s_hist, rec, hid)].append((port, amp))
        phys_by_s_rec_hid[(a_in, b_in)] = tbl

    for a1, b1 in product(range(4), repeat=2):
        p1 = (a1 if a1 < 2 else 0, b1 if b1 < 2 else 1)
        fl1 = (0 if a1 < 2 else 1, 0 if b1 < 2 else 1)
        t1 = phys_by_s_rec_hid[(a1, b1)]
        for a2, b2 in product(range(4), repeat=2):
            p2 = (a2 if a2 < 2 else 0, b2 if b2 < 2 else 1)
            fl2 = (0 if a2 < 2 else 1, 0 if b2 < 2 else 1)
            t2 = phys_by_s_rec_hid[(a2, b2)]
            # Step 1: Raw 512-record bellRawInstrument blocks via pure Tr_{bell_hid}
            raw_by_full = defaultdict(dict)
            for (s_hist, rec, hid), e1 in t1.items():
                e2 = t2.get((s_hist, rec, hid))
                if not e2:
                    continue
                y_val = handler_result[rec]
                d_raw = raw_by_full[(s_hist, rec, y_val)]
                for port1, amp1 in e1:
                    for port2, amp2 in e2:
                        d_raw[(port1, port2)] = _add_z(
                            d_raw.get((port1, port2), ZERO_Z), _mul_z(amp1, _conj_z(amp2))
                        )
            survives = _nom(a1, a2) and _nom(b1, b2)
            # Verify hsupport and hblock on all 512 raw FullRecord slots (ExecutedReplayCuts.lean:144-157)
            exp_by_rec = {}
            for rec in old.bits(6):
                rec_fl = rec[4:]
                if survives:
                    exp_r = {}
                    for cd1 in old.bits(2):
                        e1v = old.fine_entry(p1, cd1, rec, fl1)
                        if not e1v:
                            continue
                        port1 = (0, cd1, rec_fl)
                        for cd2 in old.bits(2):
                            e2v = old.fine_entry(p2, cd2, rec, fl2)
                            if e2v:
                                exp_r[(port1, (0, cd2, rec_fl))] = (e1v * e2v, 0, 0, 0)
                else:
                    exp_r = {}
                exp_by_rec[rec] = exp_r
                h_rec = old.handler(rec)
                for s_hist in old.bits(2):
                    for y_val in (0, 1):
                        raw_got = {pair: val for pair, val in raw_by_full.get((s_hist, rec, y_val), {}).items()
                                   if val != ZERO_Z}
                        raw_exp = exp_r if (s_hist == rec_fl and y_val == h_rec) else {}
                        if raw_got != raw_exp:
                            raise ValueError(("interpreted Bell raw 512-record Hidden-traced mismatch",
                                              (a1, b1), (a2, b2), (s_hist, rec, y_val), raw_got, raw_exp))
            # Step 2: Group raw 512-record blocks by literal counted(s_hist, rec, y_val) -> 128 outcomes
            delivered_by_out = defaultdict(dict)
            for (s_hist, rec, y_val), blk in raw_by_full.items():
                y_del = 1 if (y_val == 1 and s_hist == (0, 0)) else 0
                d_out = delivered_by_out[(rec, y_del)]
                for pair, val in blk.items():
                    if val != ZERO_Z:
                        d_out[pair] = _add_z(d_out.get(pair, ZERO_Z), val)
            for rec in old.bits(6):
                h_rec = old.handler(rec)
                for y_del in (0, 1):
                    got = {pair: val for pair, val in delivered_by_out.get((rec, y_del), {}).items()
                           if val != ZERO_Z}
                    exp = exp_by_rec[rec] if (y_del == h_rec) else {}
                    if got != exp:
                        raise ValueError(("interpreted Bell Hidden-traced matrix-unit mismatch",
                                          (a1, b1), (a2, b2), (rec, y_del), got, exp))

    # Loop 2: ALL 16 x 16 = 256 logical (ab, flags) port matrix units through Bell suffix [3469, 11931),
    # verifying reached-state support, ALL 512 raw FullRecord blocks (hsupport + hblock), ALL 128 delivered
    # full-Port R blocks, ALL 4,096 fine Kraus slots, AND ALL 256 YES-effect entries strictly via PURE
    # Tr_{bell_hid} and literal counted(s_hist, rec, y) (ZERO amplitude-summing across hidden labels!).
    fw_idx = {w: k for k, w in enumerate(fork_wires)}
    port_kets = {}
    base_vec = fork_kets[(0, 0, 0, 0)]
    for ab in old.bits(2):
        for flags in old.bits(2):
            pk = {}
            for b, amp in base_vec.items():
                bl = list(b)
                bl[fw_idx["a"]] = ab[0]
                bl[fw_idx["b"]] = ab[1]
                bl[fw_idx["a.flag"]] = flags[0]
                bl[fw_idx["b.flag"]] = flags[1]
                bl[fw_idx["history.a"]] = flags[0]
                bl[fw_idx["history.b"]] = flags[1]
                pk[tuple(bl)] = tuple(-c for c in amp)  # remove common ready-sector (-1) phase
            port_kets[(ab, flags)] = pk
    _, port_end_kets, port_h, _, _ = _run_steps(
        bell_suf_groups, fork_wires, port_kets, fork_h, skip_handler=True
    )
    require(port_h == 6, ("port Bell suffix H-count mismatch", port_h))
    if mutate == "swap_history_ab_port":
        port_end_kets = _apply_terminal_probe(port_end_kets, "swap_history_ab")
    elif mutate == "cnot_history_a_by_b_port":
        port_end_kets = _apply_terminal_probe(port_end_kets, "cnot_history_a_by_b")
    port_by_s_rec_hid = {}
    for ab in old.bits(2):
        for flags in old.bits(2):
            tbl = defaultdict(list)
            for b, amp in port_end_kets[(ab, flags)].items():
                if amp == ZERO_Z:
                    continue
                require(b[b_i] == 0 and b[bf_i] == 0,
                        ("port Bell suffix cleared-slot mismatch", ab, flags))
                s_hist = (b[ha_i], b[hb_i])
                rec = tuple(b[p] for p in rec_pos)
                out_flags = (b[af_i], b[rbf_i])
                y_val = handler_result[rec]
                if not (s_hist == flags and s_hist == rec[4:] and out_flags == rec[4:]
                        and y_val == old.handler(rec)):
                    raise ValueError(("interpreted Bell port reached-state support mismatch",
                                      (ab, flags), s_hist, rec, out_flags, y_val))
                port = (b[ref_i], (b[a_i], b[rb_i]), out_flags)
                hid = tuple(b[p] for p in hid_pos)
                tbl[(s_hist, rec, hid)].append((port, amp))
            port_by_s_rec_hid[(ab, flags)] = tbl

    # Verify ALL 256 logical (ab, flags) matrix units across ALL 512 raw FullRecord blocks,
    # ALL 128 delivered full-Port R blocks, and ALL 256 YES-effect entries via PURE Tr_{bell_hid} + counted!
    good = {((0, 0), (0, 0)), ((1, 1), (0, 0))}
    checked_fine_slots = set()
    for k1 in product(old.bits(2), old.bits(2)):
        ab1, fl1 = k1
        t1 = port_by_s_rec_hid[k1]
        for k2 in product(old.bits(2), old.bits(2)):
            ab2, fl2 = k2
            t2 = port_by_s_rec_hid[k2]
            raw_port = defaultdict(dict)
            for (s_hist, rec, hid), e1 in t1.items():
                e2 = t2.get((s_hist, rec, hid))
                if not e2:
                    continue
                y_val = handler_result[rec]
                d_raw = raw_port[(s_hist, rec, y_val)]
                for port1, amp1 in e1:
                    for port2, amp2 in e2:
                        d_raw[(port1, port2)] = _add_z(
                            d_raw.get((port1, port2), ZERO_Z), _mul_z(amp1, _conj_z(amp2))
                        )
            exp_by_rec = {}
            for rec in old.bits(6):
                rec_fl = rec[4:]
                exp_r = {}
                for cd1 in old.bits(2):
                    e1v = old.fine_entry(ab1, cd1, rec, fl1)
                    if k1 == k2:
                        checked_fine_slots.add((rec, ab1, cd1, fl1))
                    if not e1v:
                        continue
                    port1 = (0, cd1, rec_fl)
                    for cd2 in old.bits(2):
                        e2v = old.fine_entry(ab2, cd2, rec, fl2)
                        if e2v:
                            exp_r[(port1, (0, cd2, rec_fl))] = (e1v * e2v, 0, 0, 0)
                exp_by_rec[rec] = exp_r
                h_rec = old.handler(rec)
                for s_hist in old.bits(2):
                    for y_val in (0, 1):
                        raw_got = {pair: val for pair, val in raw_port.get((s_hist, rec, y_val), {}).items()
                                   if val != ZERO_Z}
                        raw_exp = exp_r if (s_hist == rec_fl and y_val == h_rec) else {}
                        if raw_got != raw_exp:
                            raise ValueError(("interpreted Bell port raw 512-record Hidden-traced mismatch",
                                              k1, k2, (s_hist, rec, y_val), raw_got, raw_exp))
            delivered_port = defaultdict(dict)
            for (s_hist, rec, y_val), blk in raw_port.items():
                y_del = 1 if (y_val == 1 and s_hist == (0, 0)) else 0
                d_out = delivered_port[(rec, y_del)]
                for pair, val in blk.items():
                    if val != ZERO_Z:
                        d_out[pair] = _add_z(d_out.get(pair, ZERO_Z), val)
            yes_z = ZERO_Z
            for rec in old.bits(6):
                h_rec = old.handler(rec)
                for y_del in (0, 1):
                    got = {pair: val for pair, val in delivered_port.get((rec, y_del), {}).items()
                           if val != ZERO_Z}
                    exp = exp_by_rec[rec] if (y_del == h_rec) else {}
                    if got != exp:
                        raise ValueError(("interpreted Bell port Tr_Hidden matrix-unit mismatch",
                                          k1, k2, (rec, y_del), got, exp))
                    if y_del == 1:
                        for (port1, port2), val in got.items():
                            if port1 == port2:
                                yes_z = _add_z(yes_z, val)
            expected_yes = (32 if (k1 in good and k2 in good) else 0, 0, 0, 0)
            if yes_z != expected_yes:
                raise ValueError(("interpreted Bell Hidden-traced YES mismatch", k1, k2, yes_z, expected_yes))
    checked_entries = len(checked_fine_slots)
    require(checked_entries == 4096, ("incomplete Bell Kraus verification", checked_entries))
    return checked_entries


def verify_correlated_two_open_state(joint):
    """Verify the exact correlated (history.b, raw.b.flag) law at bare cut 22 (2.open):
    Pr(0,0)=80/81, Pr(0,1)=0, Pr(1,0)=0, Pr(1,1)=1/81, matching ExecutedReplayCorrelated.
    Rejects any product-of-marginals approximation (which assigns 80/6561 > 0 to (0,1))."""
    require(sum(joint.values()) == Q(1), ("2.open joint law not normalized", joint))
    marg_hist = (joint[(0, 0)] + joint[(0, 1)], joint[(1, 0)] + joint[(1, 1)])
    marg_flag = (joint[(0, 0)] + joint[(1, 0)], joint[(0, 1)] + joint[(1, 1)])
    require(marg_hist == (Q(80, 81), Q(1, 81)) and marg_flag == (Q(80, 81), Q(1, 81)),
            ("wrong 2.open marginals", marg_hist, marg_flag))
    if joint[(0, 1)] != Q(0) or joint[(1, 0)] != Q(0):
        raise ValueError(("product factorization destroys 2.open correlation", joint[(0, 1)], joint[(1, 0)]))
    require(joint[(0, 0)] == Q(80, 81) and joint[(1, 1)] == Q(1, 81),
            ("wrong 2.open correlated diagonal", joint))
    return marg_flag


def verify_structural_word_splits(bell_ivs, bare_cut_ivs, bare_cut_ends, prefix_row_end=3469):
    """Verify exact structural word splitting across the 3,469-row (3,456-charge) common prefix:
    - All 45 bare cut row endpoints match ExecutedReplayCorrelated.bareCutRowEnd.
    - bell_prefix == bare_prefix identically (including full clean_src, clean_dst, actual_channels).
    - Every cut j < 23 is a literal structural prefix cut_ivs == prefix[:k] with remainder rem = prefix[k:]
      resuming at cut_ivs[-1].clean_dst (rejecting U / U^{-1} insertions around the mark!).
    - Bell and every cut j >= 23 literally begin with prefix."""
    require(tuple(bare_cut_ends) == EXPECTED_BARE_ROW_ENDS,
            ("bare cut row endpoints mismatch", bare_cut_ends))
    bell_prefix = tuple(iv for iv in bell_ivs if iv.hi <= prefix_row_end)
    bare_full = bare_cut_ivs[-1]
    bare_prefix = tuple(iv for iv in bare_full if iv.hi <= prefix_row_end)
    require(bell_prefix and bell_prefix[-1].hi == prefix_row_end,
            ("common prefix does not end at interval boundary", prefix_row_end))
    require(bell_prefix == bare_prefix, "structural prefix word mismatch across Bell and bare")
    require(sum(iv.charge for iv in bell_prefix) == 3456, "structural prefix word charge mismatch")
    for j, (cut_end, cut_ivs) in enumerate(zip(bare_cut_ends, bare_cut_ivs)):
        if j < 23:
            require(cut_end < prefix_row_end, ("prefix cut past boundary", j, cut_end))
            k = len(cut_ivs)
            if k >= len(bell_prefix) or cut_ivs != bell_prefix[:k]:
                raise ValueError(("structural prefix split mismatch", j, cut_end))
            rem = bell_prefix[k:]
            require(rem and rem[0].lo == cut_end and rem[0].clean_src == cut_ivs[-1].clean_dst,
                    ("prefix remainder does not resume from exact reached correlated state", j, cut_end))
            require(cut_ivs + rem == bell_prefix, ("prefix split reconstruction mismatch", j))
        else:
            require(cut_end > prefix_row_end, ("post-branch cut before boundary", j, cut_end))
            if cut_ivs[:len(bell_prefix)] != bell_prefix:
                raise ValueError(("structural post-branch extension mismatch", j, cut_end))
    if bell_ivs[:len(bell_prefix)] != bell_prefix:
        raise ValueError(("structural Bell extension mismatch",))
    return bell_prefix


def _expected_hidden_delta(r, tag):
    """Canonical hidden-index transformation tag matching ExecutedReplaySemantics.Block."""
    if tag == "stepField":
        return "prepend(Kraus)"
    if tag == "stepExpand":
        return "id(associativity)"
    if tag == "stepAssociate+stepVary":
        return "id(Issued.choose)"
    if tag == "stepHistory":
        return "partialTraceRightKraus+remember"
    if tag == "stepMove":
        return "prepend(fairBitKraus)"
    if tag == "stepBlank":
        return "prepend(prepare)"
    if tag == "stepDeployed":
        return "via(execute)"
    if tag == "stepVary":
        return "id(Issued)"
    raise ValueError(("unexpected constructor tag", r.rule, tag))


EXPECTED_CZ_PAIR_ORDER = (
    (-1, -1), (-1, 0), (-1, 1),
    (0, -1), (0, 0), (0, 1),
    (1, -1), (1, 0), (1, 1),
)
EXPECTED_CZ_PAIR_CHARGES = (5, 3, 5, 3, 1, 3, 5, 3, 5)


def verify_cz_tours(t, certs, rows, end):
    """Verify every full_cz tour inside rows[:end] visits the 9 orbital pairs in exact
    chronological order EXPECTED_CZ_PAIR_ORDER with exact per-visit charges
    EXPECTED_CZ_PAIR_CHARGES (sum 33), matching ExecutedReplayInstantiation.physFullCZBlock."""
    by_row = defaultdict(list)
    for c in certs:
        by_row[c.row_index].append(c)
    tour_count = 0
    i = 0
    while i < end:
        s = rows[i].step
        if s.op in ("twirl", "CX"):
            j = i
            while j < end and rows[j].step is s:
                j += 1
            if s.op == "twirl":
                require(j - i == 34 and rows[i].rule == "move", ("truncated twirl", i, j - i))
                cz_start = i + 1
            else:
                require(j - i == 47, ("truncated CX", i, j - i))
                cz_start = i + 7
            c_wire, t_wire = s.wires
            p = cz_start
            cz_end = cz_start + 33
            visited_pairs = []
            visit_charges = []
            for _ in range(9):
                v_start = p
                require(p < cz_end, ("truncated cz tour", cz_start))
                x = 0
                if rows[p].wires == (c_wire,) and isinstance(rows[p].generator, tuple) and rows[p].generator[0] == "I-W":
                    x = rows[p].generator[1]
                    p += 1
                y = 0
                if p < cz_end and rows[p].wires == (t_wire,) and isinstance(rows[p].generator, tuple) and rows[p].generator[0] == "I-W":
                    y = rows[p].generator[1]
                    p += 1
                require(p < cz_end and rows[p].wires == (c_wire, t_wire)
                        and rows[p].generator == ("P*P/ζ", c_wire, t_wire),
                        ("missing central cz in visit", cz_start, p))
                p += 1
                if y != 0:
                    require(p < cz_end and rows[p].wires == (t_wire,)
                            and rows[p].generator == ("I-W", y),
                            ("missing return wire2 shift", cz_start, p))
                    p += 1
                if x != 0:
                    require(p < cz_end and rows[p].wires == (c_wire,)
                            and rows[p].generator == ("I-W", x),
                            ("missing return wire1 shift", cz_start, p))
                    p += 1
                v_chg = 0
                for r_idx in range(v_start, p):
                    rc = by_row[r_idx]
                    require(len(rc) == 1 and rc[0].constructor_tag == "stepDeployed",
                            ("bad cz pulse cert", r_idx))
                    require(rc[0].actual_channel is not None
                            and t.terms[rc[0].actual_channel][0] == "execute",
                            ("non-padded cz pulse", r_idx))
                    v_chg += rc[0].finite_charge
                visited_pairs.append((x, y))
                visit_charges.append(v_chg)
            require(p == cz_end, ("extra rows in cz tour", cz_start, p, cz_end))
            require(tuple(visited_pairs) == EXPECTED_CZ_PAIR_ORDER,
                    ("reordered cz tour", cz_start, tuple(visited_pairs)))
            require(tuple(visit_charges) == EXPECTED_CZ_PAIR_CHARGES,
                    ("wrong cz pair charge", cz_start, tuple(visit_charges)))
            require(sum(visit_charges) == 33, ("wrong cz total charge", cz_start, sum(visit_charges)))
            tour_count += 1
            i = j
        else:
            i += 1
    require(tour_count > 0, "no cz tours verified")
    return tour_count


def verify_bell_exterior_pullbacks(t, term_cert, end_space):
    """Verify the Bell terminal wraps the 128-group 512-history instrument in the exact two
    exterior TaggedRadiationContact.fire pullbacks in order b outside b.flag, matching
    ExecutedReplayInstantiation.bellTerminalWithTwoExteriorPullbacks."""
    outer = t.terms[term_cert.actual_channel]
    require(outer[0] == "via", ("omitted exterior pullback", outer[0]))
    d_outer = t.terms[outer[1]]
    require(d_outer[0] == "TaggedRadiationContact.fire",
            ("omitted exterior pullback", d_outer[0]))
    if d_outer[1] != ("b", "raw.b"):
        raise ValueError(("swapped exterior pullback", d_outer[1]))
    require(d_outer[2] == HALF and d_outer[3] == end_space,
            ("bad outer exterior pullback", d_outer))
    mid = t.terms[outer[2]]
    require(mid[0] == "via", ("omitted exterior pullback", mid[0]))
    d_inner = t.terms[mid[1]]
    require(d_inner[0] == "TaggedRadiationContact.fire",
            ("omitted exterior pullback", d_inner[0]))
    if d_inner[1] != ("b.flag", "raw.b.flag"):
        raise ValueError(("swapped exterior pullback", d_inner[1]))
    require(d_inner[2] == HALF and d_inner[3] == end_space,
            ("bad inner exterior pullback", d_inner))
    inst = t.terms[mid[2]]
    require(inst[0] == "instrument" and len(inst[1]) == 128,
            ("bad inner bell instrument", inst[0]))


def _cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _cconj(a):
    return (a[0], -a[1])


def verify_padded_extension_semantics(diag_u):
    """Exact Gaussian-rational check (matching ExecutedReplayInstantiation.pad_fullSpace_extension_discriminates)
    that a full-space 3x3 diagonal unitary agreeing with identity on the 2D clean frame span{|0>,|1>}
    must also act as identity on the complement |2> (padded ExecutedSector.execute); otherwise it
    changes off-frame matrix units |0><2| while leaving every clean-frame matrix unit unchanged."""
    require(len(diag_u) == 3, "expected 3D full-space unitary")
    # Check clean-frame 2x2 agreement (both diagonal and off-diagonal on {0,1})
    for a in (0, 1):
        for b in (0, 1):
            val = _cmul(diag_u[a], _cconj(diag_u[b]))
            require(val == (Q(1), Q(0)), ("clean-frame mismatch", a, b, val))
    # Now check full-space off-frame matrix unit |0><2| against padded identity extension (1,1,1)
    off = _cmul(diag_u[0], _cconj(diag_u[2]))
    if off != (Q(1), Q(0)):
        raise ValueError(("changed fullspace extension off clean frame", off))
    return True


def verify_ideal_matrix_unit_coherence(col_phases):
    """Exact Gaussian-rational matrix-unit coherence check for the two-column transport
    (TaggedRadiationContact.fire double turn and detach+handoff: (-i)(-i) = -1 on both columns).
    Verifies both diagonal |0><0|, |1><1| AND off-diagonal |0><1|, |1><0| matrix units."""
    require(len(col_phases) == 2, "expected 2 logical columns")
    for a in (0, 1):
        diag_val = _cmul(col_phases[a], _cconj(col_phases[a]))
        require(diag_val == (Q(1), Q(0)), ("ideal diagonal mismatch", a, diag_val))
    for a, b in ((0, 1), (1, 0)):
        off_val = _cmul(col_phases[a], _cconj(col_phases[b]))
        if off_val != (Q(1), Q(0)):
            raise ValueError(("ideal off-diagonal coherence mismatch", a, b, off_val))
    return True


def verify_strict_calendar_indices(cut_ends, cut_windows):
    """Verify strict chronological ordering of all 45 bare cuts (preOpen 0..10, earlyB 11..21,
    pairedBFlag 22..32, receipt 33, fBearing 34..43, finalFD 44), matching
    ExecutedReplayApplication.StrictBareCalendar."""
    require(len(cut_ends) == 45 and len(cut_windows) == 45,
            ("wrong bare calendar length", len(cut_ends)))
    for idx in range(44):
        if cut_ends[idx] >= cut_ends[idx + 1]:
            raise ValueError(("repeated bare cut index", idx, cut_ends[idx], cut_ends[idx + 1]))
    # Verify exact window-kind partition
    require(cut_windows[0] == "0.open" and cut_windows[11] == "1.open"
            and cut_windows[22] == "2.open" and cut_windows[33] == "receipt"
            and cut_windows[44] == "4.1",
            ("bad bare landmark windows",
             cut_windows[0], cut_windows[11], cut_windows[22], cut_windows[33], cut_windows[44]))
    return True


def build_typed_derivation(t, stages, rows, slots, charts, perms, spaces, stop, bell):
    """Build explicit typed ReplayChain derivation certificates for one cut."""
    end, mark = stop
    m_term = terminal(t, rows, end, mark, spaces[end], bell)
    suffix = [None] * (end + 1)
    suffix[end] = m_term
    for i in reversed(range(end)):
        r = rows[i]
        e = channel(t, i, r, slots[i], spaces)
        if e is not None:
            m_term = t.node("via" if not r.field and r.rule == "spin" else "prepend", e, m_term)
        suffix[i] = m_term
    certs = []
    last_clean = stages[0].src
    for step in stages:
        i = step.row
        if i >= end:
            break
        last_clean = step.dst
        r = rows[i]
        in_c, out_c, perm = charts[i], charts[i + 1], perms[i]
        act_s, inact_s, fail_s = _rule_sectors(r)
        gain = _rule_gain(r)
        for li, link in enumerate(step.links):
            left, right = link.ends(t)
            meta = ()
            if link.method == "field":
                tag, chg, hdelta = "stepField", 0, "prepend(Kraus)"
                cal = link.clean
                norm = link.price
                ps = slots[i]
            elif link.method == "expand":
                tag, chg, hdelta = "stepExpand", 0, "id(associativity)"
                _, k, active, ps = t.terms[link.real]
                cal = link.real
                norm = ()
                right = t.act(active, link.seed)
                nxt = (2, 1) if r.rule == "labs" else (1,)
                for j in nxt:
                    d = rows[i + j]
                    b = d.generator[1]
                    a = t.node("lab", ("passive", i, b), d, (ps[b if b < 2 else 0],))
                    right = t.act(a, right)
                meta = (k, active, ps)
            elif link.method == "associate":
                tag, chg, hdelta = "stepAssociate+stepVary", 1, "id(Issued.choose)"
                _, (_, flip, lab), _, ps = t.terms[link.real]
                left = t.act(flip, t.act(lab, link.seed))
                cal = link.real
                norm = ()
                meta = (flip, lab, i - 4)
            elif link.method == "move":
                if r.rule == "history":
                    tag, hdelta = "stepHistory", "partialTraceRightKraus+remember"
                else:
                    tag, hdelta = "stepMove", "prepend(fairBitKraus)"
                chg, cal, norm, ps = 0, link.clean, (), slots[i]
            elif link.method == "blank":
                tag, chg, hdelta = "stepBlank", 1, "prepend(prepare)"
                cal, norm, ps = link.clean, (), slots[i]
            elif link.method == "gate":
                tag, chg, hdelta = "stepDeployed", 1, "via(execute)"
                cal, norm, ps = link.clean, (), slots[i]
            elif link.method == "vary":
                tag = "stepVary"
                chg, hdelta, cal, norm = 1, "id(Issued)", link.real, ()
                if r.rule == "free":
                    k = i - 1 - r.generator[1]
                    ps = (slots[k][r.generator[1]],)
                    meta = (k, r.generator[1])
                elif r.rule == "receive":
                    ps = slots[i]
                    meta = (i, "receive")
                else:
                    ps = slots[i]
            else:
                raise ValueError(("unknown link method", i, link.method))
            lrule = _expected_lean_rule(r, tag)
            # Physical channel is peeled off on link 0 when step.channel is not None;
            # subsequent algebraic/repricing links preserve the continuation suffix identically.
            act_ch = step.channel if (li == 0 and step.channel is not None) else None
            c_in = suffix[i] if act_ch is not None else suffix[i + 1]
            c_out = suffix[i + 1]
            certs.append(TypedStepCert(
                row_index=i, link_index=li, constructor_tag=tag, lean_rule=lrule,
                in_chart=in_c, out_chart=out_c, reindex_perm=perm,
                active_sector=act_s, inactive_sector=inact_s, failed_sector=fail_s,
                generator=r.generator, area=r.area, gain=gain, pulses=ps,
                actual_channel=act_ch, calibrated_action=cal,
                clean_in=left, clean_out=right, cont_in=c_in, cont_out=c_out,
                hidden_index_delta=hdelta, finite_charge=chg, normal_price_tags=norm,
                seed=link.seed, meta=meta
            ))
    raw_order = ("b", "b.flag", "F", "D")
    expected_wires = ("b", "b.flag") if bell else raw_order[:len(mark.wires)]
    term_cert = TypedStepCert(
        row_index=end, link_index=0, constructor_tag="read",
        lean_rule="ExecutedReplay.bellTerminalWithTwoExteriorPullbacks" if bell else "ExecutedReplay.rawPartialTraceInstrument",
        in_chart=charts[end], out_chart=charts[end],
        reindex_perm=tuple(range(len(charts[end]))),
        active_sector="512->128 counted Bell histories" if bell else "raw partial trace (no decoder)",
        inactive_sector="hidden traced out", failed_sector="failed flags counted in group",
        generator=("terminal", "bell" if bell else "bare"), area=None, gain="exact",
        pulses=(), actual_channel=suffix[end], calibrated_action=mark.wires,
        clean_in=last_clean,
        clean_out=last_clean,
        cont_in=suffix[end], cont_out=suffix[end],
        hidden_index_delta="FullRecord x Hidden" if bell else "Rest",
        finite_charge=0, normal_price_tags=(), seed=0,
        meta=(mark.window, expected_wires)
    )
    return certs, term_cert


def _check_reindex_placement(r, c):
    """Verify c.reindex_perm is a bijection placing r's local operands in the rightmost slots."""
    require(len(c.reindex_perm) == len(c.in_chart)
            and sorted(c.reindex_perm) == list(range(len(c.in_chart))),
            ("non-bijective reindex", c.row_index))
    reindexed = tuple(c.in_chart[k] for k in c.reindex_perm)
    w = r.wires
    if r.rule in ("blank", "move"):
        require(c.reindex_perm == tuple(range(len(c.in_chart)))
                and c.out_chart == c.in_chart + w,
                ("bad append reindex", c.row_index))
    elif r.rule == "history":
        coin, flag, label = w
        require(reindexed[-1] == coin and flag in c.in_chart
                and c.out_chart == reindexed[:-1] + (label,),
                ("bad history reindex", c.row_index))
    elif r.step.op == "write":
        x, y = w
        if y not in c.in_chart:
            require(reindexed[-1] == x and c.out_chart == c.in_chart + (y,),
                    ("bad write-new reindex", c.row_index))
        else:
            require(reindexed[-len(w):] == w and c.out_chart == c.in_chart,
                    ("bad write-existing reindex", c.row_index))
    else:
        require(reindexed[-len(w):] == w and c.out_chart == c.in_chart,
                ("bad operand reindex", c.row_index, w))


def verify_typed_derivation(t, certs, term_cert, rows, slots, charts, spaces, stop, bell, init_clean=None):
    """Strictly verify every typed ReplayChain certificate rule from its operands:
    clean-state chaining, continuation-suffix chaining, actual channel bindings,
    ordered-chart operand placement via reindex_perm, sector/generator/area/gain/lean_rule
    consistency, all 6 selector-associativity bullets, receive duration identity,
    terminal instrument, finite charges, and normal-price tags."""
    end, mark = stop
    require(term_cert.constructor_tag == "read" and term_cert.row_index == end, "bad terminal cert")
    require(term_cert.finite_charge == 0 and not term_cert.normal_price_tags, "charged terminal")
    expected_rule = "ExecutedReplay.bellTerminalWithTwoExteriorPullbacks" if bell else "ExecutedReplay.rawPartialTraceInstrument"
    require(term_cert.lean_rule == expected_rule, "wrong terminal instrument")
    expected_term_hdelta = "FullRecord x Hidden" if bell else "Rest"
    require(term_cert.hidden_index_delta == expected_term_hdelta,
            ("bad terminal hidden_index_delta", term_cert.hidden_index_delta))
    require(term_cert.reindex_perm == tuple(range(len(term_cert.in_chart))),
            ("bad terminal reindex_perm", term_cert.reindex_perm))
    if bell:
        verify_bell_exterior_pullbacks(t, term_cert, spaces[end])
    expected_term = terminal(t, rows, end, mark, spaces[end], bell)
    require(term_cert.actual_channel == expected_term
            and term_cert.cont_in == expected_term
            and term_cert.cont_out == expected_term, "terminal continuation mismatch")
    require(term_cert.clean_in == term_cert.clean_out, "terminal clean mismatch")
    require("ref" in term_cert.in_chart and term_cert.in_chart == charts[end]
            and term_cert.out_chart == charts[end], "terminal chart/ref mismatch")
    raw_order = ("b", "b.flag", "F", "D")
    if bell:
        require(mark.window == "receipt" and term_cert.calibrated_action == ("b", "b.flag"),
                "bad Bell mark")
        require(set(SOURCE) <= set(term_cert.in_chart), "missing source history in chart")
    else:
        require(term_cert.calibrated_action == raw_order[:len(mark.wires)],
                ("swapped raw-factor order", term_cert.calibrated_action))
        raw_names = tuple("raw." + w for w in term_cert.calibrated_action)
        require(all(w in term_cert.in_chart for w in raw_names), "missing raw factor")
        positions = [term_cert.in_chart.index(w) for w in raw_names]
        require(positions == sorted(positions), ("disordered raw chart", raw_names))

    by_row = defaultdict(list)
    for c in certs:
        require(0 <= c.row_index < end, ("out-of-range cert row", c.row_index, end))
        by_row[c.row_index].append(c)

    running_clean = init_clean if init_clean is not None else t.node("initial", spaces[0])
    prev_cont_out = None
    total_charge = 0
    normal_counts = Counter()
    labs_records = {}  # row_index -> (seed, ps, active_node)
    spin_records = {}  # row_index -> ideal central flip node
    for i in range(end):
        r = rows[i]
        rcerts = by_row[i]
        row_entry_clean = running_clean
        expected_act, expected_inact, expected_fail = _rule_sectors(r)
        expected_gain = _rule_gain(r)
        expected_ch = channel(t, i, r, slots[i], spaces)
        for li, c in enumerate(rcerts):
            require(c.link_index == li, ("bad link index", i, li))
            require(c.in_chart == charts[i] and c.out_chart == charts[i + 1], ("chart mismatch", i))
            require("ref" in c.in_chart and "ref" in c.out_chart, ("dropped reference", i))
            _check_reindex_placement(r, c)
            require(c.lean_rule == _expected_lean_rule(r, c.constructor_tag),
                    ("bad lean_rule", i, c.lean_rule))
            require(c.hidden_index_delta == _expected_hidden_delta(r, c.constructor_tag),
                    ("bad hidden_index_delta", i, li, c.hidden_index_delta))
            require(c.generator == r.generator and c.area == r.area and c.gain == expected_gain,
                    ("bad generator/area/gain", i))
            require((c.active_sector, c.inactive_sector, c.failed_sector)
                    == (expected_act, expected_inact, expected_fail),
                    ("bad sector metadata", i))
            if c.constructor_tag == "stepField":
                require(c.normal_price_tags == r.field,
                        ("reassigned normal price occurrence", i, c.normal_price_tags, r.field))
                if c.lean_rule in ("WordStep.field", "WordStep.taggedContact[field]", "WordStep.idleContact[field]"):
                    for ntag in c.normal_price_tags:
                        require(_normal_category(ntag) not in MACRO_NORMAL_CATEGORIES,
                                ("forged macro normal category on primitive step", i, ntag))
            else:
                require(not c.normal_price_tags, ("spurious normal price on non-field", i, li))
            if c.constructor_tag == "stepDeployed":
                require(c.actual_channel is not None and t.terms[c.actual_channel][0] == "execute",
                        ("non-padded fullspace extension", i, c.actual_channel))
            if r.rule not in ("free", "choose", "labs", "receive"):
                require(c.pulses == slots[i], ("mismatched row pulses", i, li))
            # Verify continuation-suffix chaining and actual physical channel binding
            if prev_cont_out is not None:
                require(c.cont_in == prev_cont_out, ("broken continuation chain", i, li))
            if li == 0 and expected_ch is not None:
                require(c.actual_channel == expected_ch, ("wrong actual channel", i))
                wrap = "via" if (not r.field and r.rule == "spin") else "prepend"
                require(c.cont_in == t.node(wrap, c.actual_channel, c.cont_out),
                        ("bad continuation step", i))
                require(c.clean_in == t.act(c.actual_channel, running_clean),
                        ("broken physical clean_in", i, li))
            else:
                require(c.actual_channel is None, ("spurious actual channel", i, li))
                require(c.cont_in == c.cont_out, ("mutated continuation on pure rewrite", i, li))
                require(c.clean_in == running_clean, ("broken clean chain", i, li))
            prev_cont_out = c.cont_out
            running_clean = c.clean_out
            total_charge += c.finite_charge
            normal_counts.update(c.normal_price_tags)

        if r.rule == "labs":
            require(len(rcerts) == 2 and rcerts[0].constructor_tag == "stepField"
                    and rcerts[1].constructor_tag == "stepExpand", ("bad labs block", i))
            require(rcerts[0].finite_charge == 0 and rcerts[1].finite_charge == 0, ("charged labs/expand", i))
            require(rcerts[0].normal_price_tags == ("full selector 0", "full selector 1"),
                    ("altered labs normal price", i))
            ps = rcerts[0].pulses
            require(len(ps) == 2 and rcerts[1].pulses == ps, ("missing labs pulses", i))
            n0, n1 = ps[0].nominal, ps[1].nominal
            require(n0[0] == "selectTime" and n1[0] == "selectTime"
                    and n0[1] == n1[1] and n1[2] == n0[2] + 1
                    and ps[0].index + 1 == ps[1].index,
                    ("exchanged selector slots", i, ps))
            require(ps == slots[i], ("altered labs pulses", i))
            require(rcerts[0].seed == row_entry_clean and rcerts[1].seed == row_entry_clean,
                    ("forged labs pre-drive seed", i, rcerts[0].seed, row_entry_clean))
            labs_active = t.node("L1 L0", i, r, ps)
            prod = t.node("drive product", i, labs_active, ps)
            require(rcerts[1].meta == (i, labs_active, ps), ("bad labs expand meta", i))
            require(rcerts[0].calibrated_action == prod and rcerts[1].calibrated_action == prod,
                    ("bad labs calibrated_action", i))
            require(rcerts[0].clean_out == t.act(prod, row_entry_clean),
                    ("bad labs field output", i))
            f1 = t.node("lab", ("passive", i, 1), rows[i + 2], (ps[1],))
            f0 = t.node("lab", ("passive", i, 0), rows[i + 1], (ps[0],))
            exp_out = t.act(f0, t.act(f1, t.act(labs_active, row_entry_clean)))
            require(rcerts[1].clean_out == exp_out, ("bad labs expand output", i))
            labs_records[i] = (row_entry_clean, ps, labs_active)
        elif r.rule == "free":
            if r.step.op == "receive":
                require(len(rcerts) == 0, ("double-charged receive free", i))
            else:
                require(len(rcerts) == 1 and rcerts[0].constructor_tag == "stepVary"
                        and rcerts[0].finite_charge == 1, ("bad selector free", i))
                j = r.generator[1]
                k = i - 1 - j
                require(k in labs_records, ("orphan selector free", i))
                _, labs_ps, _ = labs_records[k]
                require(rcerts[0].pulses == (labs_ps[j],),
                        ("refreshed passive duration", i, rcerts[0].pulses, labs_ps[j]))
                expected_passive = t.node("lab", ("passive", k, j), r, (labs_ps[j],))
                require(rcerts[0].calibrated_action == expected_passive,
                        ("bad selector free action", i))
                require(rcerts[0].clean_in == t.act(expected_passive, rcerts[0].seed),
                        ("bad selector free input", i))
                require(rcerts[0].clean_out == rcerts[0].seed, ("bad passive free output", i))
        elif r.rule == "choose":
            require(len(rcerts) == 1 and rcerts[0].constructor_tag == "stepAssociate+stepVary"
                    and rcerts[0].finite_charge == 1, ("bad choose cert", i))
            k = i - 4
            require(k in labs_records and (i - 1) in spin_records, ("orphan choose", i))
            labs_seed, labs_ps, labs_active = labs_records[k]
            expected_flip = spin_records[i - 1]
            require(rcerts[0].pulses == labs_ps, ("mismatched choose pulses", i))
            require(rcerts[0].seed == labs_seed, ("wrong pre-drive seed", i, rcerts[0].seed, labs_seed))
            flip, lab_node, lab_row = rcerts[0].meta
            require(lab_row == k and lab_node == labs_active, ("wrong lab action in associate", i))
            require(flip == expected_flip, ("wrong central flip in choose", i, flip, expected_flip))
            expected_cal = t.node("lab", ("X L1 L0", flip, labs_active), r, labs_ps)
            expected_aim = t.node("aim", ("X L1 L0", flip, labs_active), r, labs_ps)
            require(rcerts[0].calibrated_action == expected_cal,
                    ("wrong choose calibrated_action", i))
            require(rcerts[0].clean_in == t.act(flip, t.act(labs_active, labs_seed)),
                    ("wrong choose associate input", i))
            require(rcerts[0].clean_out == t.act(expected_aim, labs_seed),
                    ("wrong choose ideal output", i))
            blk_charge = sum(c.finite_charge for row_idx in range(k, i + 1) for c in by_row[row_idx])
            require(blk_charge == 4, ("wrong selector block charge", k, blk_charge))
        elif r.rule == "receive":
            require(len(rcerts) == 4
                    and [c.constructor_tag for c in rcerts] == ["stepField", "stepExpand", "stepVary", "stepVary"],
                    ("bad receive block", i))
            require([c.finite_charge for c in rcerts] == [0, 0, 1, 1], ("wrong receive charge", i))
            require(rcerts[0].normal_price_tags == ("full receive",), ("altered receive normal price", i))
            ps = rcerts[0].pulses
            require(len(ps) == 1 and ps[0].nominal[0] == "length", ("bad receive pulse", i))
            require(all(c.pulses == ps for c in rcerts), ("refreshed receive duration", i))
            require(ps == slots[i], ("altered receive pulses", i))
            f_lab = t.node("lab", ("passive", i, 2), rows[i + 1], ps)
            a_lab = t.node("lab", i, r, ps)
            a_aim = t.node("aim", i, r, ps)
            prod = t.node("drive product", i, a_lab, ps)
            require(rcerts[0].seed == row_entry_clean and rcerts[1].seed == row_entry_clean
                    and rcerts[3].seed == row_entry_clean, ("forged receive seed", i))
            require(rcerts[0].calibrated_action == prod and rcerts[1].calibrated_action == prod
                    and rcerts[2].calibrated_action == f_lab and rcerts[3].calibrated_action == a_lab,
                    ("bad receive calibrated_action", i))
            require(rcerts[0].clean_out == t.act(prod, row_entry_clean), ("bad receive field output", i))
            a_out = t.act(a_lab, row_entry_clean)
            f_out = t.act(f_lab, a_out)
            require(rcerts[1].clean_out == f_out, ("bad receive expand output", i))
            require(rcerts[2].seed == a_out and rcerts[2].clean_in == f_out
                    and rcerts[2].clean_out == a_out, ("bad receive free output", i))
            require(rcerts[3].clean_in == a_out and rcerts[3].clean_out == t.act(a_aim, row_entry_clean),
                    ("bad receive vary output", i))
        elif r.rule == "field":
            # WordStep.field has zero finite charge and CleanStep.id clean-map semantics on the
            # fixed finite carrier (charts[i] == charts[i + 1]); v attaches the symbolic normal-reference
            # comparison tag carrying r.field.
            require(charts[i] == charts[i + 1], ("field row changed carrier", i))
            require(len(rcerts) == 1 and rcerts[0].constructor_tag == "stepField"
                    and rcerts[0].finite_charge == 0 and rcerts[0].normal_price_tags == r.field,
                    ("bad field cert", i))
            v = t.node("normal reference", i, r)
            require(rcerts[0].seed == row_entry_clean and rcerts[0].calibrated_action == v
                    and rcerts[0].clean_out == t.act(v, row_entry_clean),
                    ("bad field rule conclusion", i))
        elif r.rule in ("move", "history"):
            expected_tag = "stepHistory" if r.rule == "history" else "stepMove"
            require(len(rcerts) == 1 and rcerts[0].constructor_tag == expected_tag
                    and rcerts[0].finite_charge == 0, ("bad move/history cert", i))
            require(rcerts[0].seed == row_entry_clean and rcerts[0].calibrated_action == expected_ch
                    and rcerts[0].clean_out == rcerts[0].clean_in,
                    ("bad move/history rule conclusion", i))
        elif r.rule == "blank":
            require(len(rcerts) == 1 and rcerts[0].constructor_tag == "stepBlank"
                    and rcerts[0].finite_charge == 1, ("bad blank cert", i))
            v = t.node("basis zero", r.wires)
            require(rcerts[0].seed == row_entry_clean and rcerts[0].calibrated_action == v
                    and rcerts[0].clean_out == t.act(v, row_entry_clean),
                    ("bad blank rule conclusion", i))
        else:
            require(r.rule in ("spin", "sound"), ("unexpected rule", i, r.rule))
            a_lab = t.node("lab", i, r, slots[i])
            a_aim = t.node("aim", i, r, slots[i])
            if r.field:
                require(len(rcerts) == 2
                        and [c.constructor_tag for c in rcerts] == ["stepField", "stepVary"]
                        and [c.finite_charge for c in rcerts] == [0, 1]
                        and rcerts[0].normal_price_tags == r.field,
                        ("bad contact cert", i))
                require(rcerts[0].seed == row_entry_clean and rcerts[0].calibrated_action == a_lab
                        and rcerts[0].clean_out == t.act(a_lab, row_entry_clean),
                        ("bad contact field conclusion", i))
                require(rcerts[1].seed == row_entry_clean and rcerts[1].calibrated_action == a_lab
                        and rcerts[1].clean_in == t.act(a_lab, row_entry_clean)
                        and rcerts[1].clean_out == t.act(a_aim, row_entry_clean),
                        ("bad contact vary conclusion", i))
            else:
                require(len(rcerts) == 1 and rcerts[0].constructor_tag == "stepDeployed"
                        and rcerts[0].finite_charge == 1 and not rcerts[0].normal_price_tags,
                        ("bad gate cert", i))
                require(rcerts[0].seed == row_entry_clean and rcerts[0].calibrated_action == a_aim
                        and rcerts[0].clean_out == t.act(a_aim, row_entry_clean),
                        ("bad gate rule conclusion", i))
                if r.rule == "spin":
                    spin_records[i] = rcerts[0].calibrated_action

    require(prev_cont_out == term_cert.cont_in, "final continuation mismatch")
    require(running_clean == term_cert.clean_in, "final clean mismatch")
    # Verify Lean LinkedNormalLedger category counts through _normal_category
    cat_counts = Counter(_normal_category(tag) for c in certs for tag in c.normal_price_tags)
    require(cat_counts["NormalCategory.selector0"] == 6
            and cat_counts["NormalCategory.selector1"] == 6
            and cat_counts["NormalCategory.receive"] == 6
            and cat_counts["NormalCategory.spentWarm"] == 1
            and cat_counts["NormalCategory.jointPrep"] == 1
            and cat_counts["NormalCategory.calibratedRow"] == cat_counts["NormalCategory.propCrossing"],
            ("broken linked normal ledger", cat_counts))
    verify_cz_tours(t, certs, rows, end)
    return total_charge, normal_counts


def verify_cut_collection(cut_records, bell):
    """Verify the complete collection of verified cuts for the Bell arm (1 cut, charge 11894)
    or bare arm (45 cuts matching EXPECTED_BARE_COUNTS, sum 151554)."""
    if bell:
        require(len(cut_records) == 1, ("omitted bell cut", len(cut_records)))
        require(cut_records[0][0] == 11894, ("wrong bell charge", cut_records[0][0]))
    else:
        require(len(cut_records) == 45, ("omitted bare cut", len(cut_records)))
        charges = tuple(c[0] for c in cut_records)
        require(charges == EXPECTED_BARE_COUNTS, ("wrong bare cut sequence", charges))
        require(sum(charges) == 151554, ("wrong bare total", sum(charges)))
    return [c[0] for c in cut_records]


def shaped(rows):
    """Finite charts. An emitted logical label still lives in Stock,
    including both tag sectors and its entire orthogonal complement.
    """
    space = initial()
    spaces = [space]
    reached = {"F": "vacant", "D": "vacant"}
    locked = set()
    for i, r in enumerate(rows):
        s, w = r.step, r.wires
        if r.rule in ("blank", "move"):
            require(len(w) == 1 and w[0] not in space, r)  # one fresh factor
            space |= frozenset(w)
            reached[w[0]] = "zero" if r.rule == "blank" else "uniform"
        elif r.rule == "history":
            coin, flag, label = w
            require(rows[i-1].step == Step(s.window, "twirl", (coin, flag)) and
                    reached[coin] == "uniform" and label not in space, r)
            # Omit the inert coin from the measured algebra only.
            space = (space - {coin}) | {label}
            reached[label] = flag
        elif s.op == "detach":
            rail, cell, tag = w
            require(set(w) <= space and cell not in reached and tag not in reached, r)
            reached[cell], reached[tag] = "occupied", "completed or idle"
            reached[rail] = "retained number"
        elif s.op == "handoff":
            cell, native = w
            require(reached[cell] == "occupied" and reached[native] == "vacant", r)
            require(reached["m+."+native] == "retained number" and
                    reached["tag."+native] == "completed or idle", r)
            reached[cell], reached[native] = "vacant", "held"
        elif s.op in ("write", "take"):
            x, y = w
            require(x in space and y == "raw."+x, r)
            if s.op == "write":
                require(reached.get(x, "held") == "held", r)
                reached[x] = "outside"
                space |= frozenset([y])
            else:
                require(reached[x] == "outside" and y in space, r)
                reached[x] = "held"
        else:
            require(set(w) <= space, ("missing operand", r))
        if r.rule == "labs" and s.op == "select":
            require(reached[w[1]] in ("zero", "selected on visited orbitals"), r)
        if r.rule == "choose":
            reached[w[1]] = "selected on visited orbitals"
        if r.rule == "receive":
            require(reached[w[1]] == "selected on visited orbitals" and
                    reached[w[2]] in ("zero", "received on visited orbitals"), r)
            reached[w[2]] = "received on visited orbitals"
        if r.generator == "P*X":
            require(rows[i-1].rule == "blank" and rows[i-1].wires == (w[1],), r)
            if w[1] in ARRIVALS:
                locked.add(w[1])
                spaces.append(space)
                continue
        for a in locked.intersection(w):
            require(fixes_bit(r, a), ("rewrote arrival", r))
        spaces.append(space)
    require(not locked or locked == set(ARRIVALS), "some arrivals missing")
    return spaces


def channel(t, i, r, slots, spaces):
    # Every name includes the physical sector, complete chart and
    # actual position. A field comparison always uses the same physical
    # channel as the actual suffix. Never project the physical input.
    if r.rule in ("free", "choose"):
        require(not slots, "calibration is not a second pulse")
        return None
    if r.rule == "history":
        require(not slots, "extra flag operation")
        k = "trace private coin and remember"
    elif r.rule == "move":
        k = "fair tensor"
    elif r.rule == "blank":
        k = "prepare"
    elif r.field:
        k = "full field"
    else:
        k = "execute"
    return t.node(k, i, r, slots, spaces[i], spaces[i+1])


def emit(t, rows, slots, spaces):
    """Build the ideal prefix in forward order. Reduce one legal row
    using its actual guards. Concrete term equality verifies the
    handoff inside and between the changes of reference.
    """
    src = t.node("initial", spaces[0])
    result = []
    for i, r in enumerate(rows):
        e = channel(t, i, r, slots[i], spaces)
        def pair(d, why, ps):
            require(d.rule in ("spin", "sound", "free", "choose", "receive"), d)
            require(ps and d.sector and (d.area is not None or d.rule == "choose"), d)
            return (t.node("lab", why, d, ps), t.node("aim", why, d, ps))
        links = []
        if r.rule == "field":
            v = t.node("normal reference", i, r)
            links.append(Link("field", e, v, src, r.field))
        elif r.rule in ("move", "history"):
            links.append(Link("move", e, e, src))
        elif r.rule == "blank":
            links.append(Link("blank", e, t.node("basis zero", r.wires), src))
        elif r.rule == "labs":
            # The actual active lab action is kept for the X command.
            # Free phases vanish on the addressed orbital. On all other
            # orbitals they have integer weights 2(C n+(C+D)i).
            require(tuple(rows[i+j].rule for j in (1, 2, 3, 4)) ==
                    ("free", "free", "spin", "choose"), r)
            v = t.node("L1 L0", i, r, slots[i])
            phys = t.act(v, src)
            for k in (1, 0):
                d = rows[i+1+k]
                require(d.step == r.step and d.generator == ("inactive", k), d)
                lab, _ = pair(d, ("passive", i, k), (slots[i][k],))
                phys = t.act(lab, phys)
            # field takes E.apply src to this product at actual times.
            prod = t.node("drive product", i, v, slots[i])
            links.append(Link("field", e, prod, src, r.field))
            require(t.terms[phys][1] == lab, "first passive frame")
            # Matrix associativity: (F0 F1 (L1 L0)) x = F0(F1((L1 L0)x)).
            links.append(Link("expand", prod, None, src))
            lab_prefix = phys
        elif r.rule == "free":
            if r.step.op == "receive":
                # Both substitutions have already been bound to this w.
                require(rows[i-1].rule == "receive" and rows[i-1].step == r.step, r)
                continue
            j = r.generator[1]
            k = i-1-j
            require(rows[k].rule == "labs" and rows[k].step == r.step, r)
            a, _ = pair(r, ("passive", k, j), (slots[k][j],))
            # The calibrated value is 1 by periodicRow.
            links.append(Link("vary", a, None, t.terms[src][2]))
        elif r.rule == "choose":
            k = i-4
            x = rows[i-1]
            require(x.generator == ("central", "I-X") and x.step == r.step and
                    rows[k].rule == "labs" and rows[k].step == r.step, r)
            _, flip = pair(x, i-1, slots[i-1])
            slot = t.terms[src]
            input_lab = t.terms[slot[2]]
            require(slot[:2] == ("apply", flip) and input_lab[:2] ==
                    ("apply", t.node("L1 L0", k, rows[k], slots[k])), "not X L1 L0")
            # This is the matrix Issued.choose, acting on the input
            # *before* the pair of lab drives. No inverse or time travel.
            a, v = pair(r, ("X L1 L0", flip, input_lab[1]), slots[k])
            links.append(Link("associate", a, v, input_lab[2]))
        elif r.rule == "receive":
            # The inactive factor is identity on the driven block.
            # Free change first, exchange second. For the latter the
            # success input is in the vacuum and the first doublet.
            d = rows[i+1]
            require(d.step == r.step and d.generator == ("inactive", 2), r)
            f, _ = pair(d, ("passive", i, 2), slots[i])
            a, v = pair(r, i, slots[i])
            prod = t.node("drive product", i, a, slots[i])
            lab_prefix = t.act(f, t.act(a, src))
            links.extend((Link("field", e, prod, src, r.field),
                          Link("expand", prod, None, src),
                          Link("vary", f, None, t.act(a, src)), Link("vary", a, v, src)))
        else:
            require(r.rule in ("spin", "sound"), r)
            a, v = pair(r, i, slots[i])
            if r.field:
                links.extend((Link("field", e, a, src, r.field), Link("vary", a, v, src)))
            else:
                links.append(Link("gate", e, v, src))
        y = src if e is None else t.act(e, src)
        for link in links:
            u, v = link.ends(t)
            if link.method == "expand":
                v = lab_prefix
            if link.method == "associate":
                _, (_, x, l), _, _ = t.terms[link.real]
                u = t.act(x, t.act(l, link.seed))
            require(u == y, ("prefix mismatch", i, r, link))
            y = v
        result.append(Stage(i, src, y, e, tuple(links)))
        src = y
    return result


SOURCE = ("history.a", "history.b")


def terminal(t, rows, end, mark, space, bell, pullback_phase_override=None):
    if not bell:
        # Keep the entire raw slot. No terminal decoder on this arm.
        raw = tuple("raw."+w for w in mark.wires)
        require(set(raw) <= space, raw)
        return t.node("partial trace", mark.window, raw, space)
    require(mark.window == "receipt" and mark.wires == ("b", "b.flag"), "Bell mark")
    visible = ("ref", "a", "b", "a.flag", "b.flag")
    records = SOURCE + ARRIVALS + ("read",)
    require(set(visible+records) <= space, "missing final factor")
    # Compose the two nondemolition history instruments with all later
    # channels. Check inertness, incl. on a faulty control or restoration.
    for source in SOURCE:
        pos, = (i for i, r in enumerate(rows[:end]) if r.rule == "history" and r.wires[-1] == source)
        coin, flag, _ = rows[pos].wires
        require(flag == source[-1]+".spin" and coin == "coin."+flag, source)
        require(not any({coin, source}.intersection(r.wires) for r in rows[pos+1:end]),
                "history used as a control")
        for a, b in bits(2):
            # Trace the independent fair coin. Split the flag
            # instrument and forget the index, on every matrix unit.
            folded = sum(Q((-1)**(x*(a+b)), 2) for x in (0, 1))
            branches = tuple(folded*(a == i)*(b == i) for i in (0, 1))
            require(sum(branches) == folded == (a == b) and
                    branches[a] == folded, "unfaithful refinement")
    # Each row of the complete direct sum is a diagonal bra on the
    # classical records, traced over the full hidden basis. Use all
    # 512 histories, including all combinations with bad copies.
    hidden = space - set(records+visible)
    branches = {}
    groups = defaultdict(list)
    for s, r, y in product(bits(2), bits(6), (0, 1)):
        fine = old.register(r)
        branch = t.node("project and trace", tuple(zip(records, s+r+(y,))), visible, hidden)
        branches[s, fine, y] = branch
        out = int(y and s == (0, 0))
        groups[fine, out].append(branch)
        checked = bool(y and old.handler(r))
        lower = bool(out and old.handler(r))
        require(lower == (s == (0, 0) and checked), "accepted actual source failure")
        if s == r[4:] and y == old.handler(r):
            require(out == y, "changed nominal appended bit")
    require(len(branches) == 512 and len(groups) == 128 and
            sorted(v for block in groups.values() for v in block) == sorted(branches.values()),
            "incomplete terminal")
    failed = branches[(1, 0), old.register((0,)*6), 1]
    require(failed in groups[old.register((0,)*6), 0], "noisy flag counterexample")
    read = t.node("instrument", tuple((z, t.node("sum", *block)) for z, block in groups.items()))
    # Precompose the two comparison unitaries before the reading.
    # Their Kraus action on the actual stock is unitary on *all*
    # sectors. The ideal writer left the memory at the fixed fallback.
    for w in reversed(mark.wires):
        raw = "raw."+w
        write, = (r for r in rows[:end] if r.step.window == "receipt.send" and
                  r.wires == (w, raw))
        require(raw in space and write.generator == "tagged exchange", "unmatched slot")
        d = t.node("TaggedRadiationContact.fire", write.wires, write.area, space)
        read = t.node("via", d, read)
        # Both directions have amplitude -i on both columns. Returning
        # the nominal raw columns restores all off-diagonal entries.
        for f, i, j in bits(3):
            def turn(z):
                side, active, phase = z
                return ("memory" if side == "raw" else "raw", active, phase+1)
            sent = [turn(("memory", u, 0)) for u in (i, j)]
            require([(x, f, u) for x, u, _ in sent] == [("raw", f, i), ("raw", f, j)], w)
            returned = [turn(x) for x in sent]
            require(returned == [("memory", i, 2), ("memory", j, 2)], w)
        # Verify exact 2x2 Gaussian-rational matrix-unit coherence (diagonal AND off-diagonal |0><1|, |1><0|)
        # derived directly from the double-turn phases of logical columns 0 and 1.
        col_phases = []
        for u in (0, 1):
            _, _, ph = turn(turn(("memory", u, 0)))
            amp = _phase_amp(ph)
            if pullback_phase_override is not None and u in pullback_phase_override:
                amp = pullback_phase_override[u]
            col_phases.append(amp)
        verify_ideal_matrix_unit_coherence(tuple(col_phases))
    return read


def comparison(t, stages, rows, slots, spaces, stop, bell, possible_skip=None):
    """Build M backwards and evaluate both boundaries of every hybrid.

    A term (M, x) means deliver M x. Every reduction in the finite
    part is compile's run_prepend, on_reached, vary or prepared.
    possible_skip deliberately breaks the actual channel for a test.
    """
    end, mark = stop
    m = terminal(t, rows, end, mark, spaces[end], bell)
    suffix = [None]*(end+1)
    suffix[end] = m
    for i in reversed(range(end)):
        r = rows[i]
        e = channel(t, i, r, slots[i], spaces)
        if e is not None and i != possible_skip:
            m = t.node("via" if not r.field and r.rule == "spin" else "prepend", e, m)
        suffix[i] = m
    ideal = stages[0].src
    value = t.call(m, ideal)
    finite, normal = 0, Counter()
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
                normal.update(link.price)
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
                finite += 1
            elif link.method == "move":
                require(left == right, i)
            else:
                require(link.method in ("gate", "vary", "blank"), i)
                finite += 1
            require(value == t.call(g, left), ("broken endpoint", i, link.method))
            value = t.call(g, right)
        ideal = step.dst
        require(value == t.call(g, ideal), ("changed prefix", i))
    require(value == t.call(suffix[end], ideal), "did not reach the cut")
    return finite, normal


def verify_typed_negative_controls(t, stages, rows, slots, charts, perms, spaces, outcomes, bell):
    """Exercise all required adversarial negative controls on the typed derivation checker."""
    controls = {}
    cut = outcomes[-1]
    certs, term_cert = build_typed_derivation(t, stages, rows, slots, charts, perms, spaces, cut, bell)
    # 1. Exchanged selector slots
    labs_idx = next(idx for idx, c in enumerate(certs) if c.constructor_tag == "stepField"
                    and rows[c.row_index].rule == "labs")
    bad_slots = list(certs)
    p0, p1 = certs[labs_idx].pulses
    bad_slots[labs_idx] = replace(certs[labs_idx], pulses=(p1, p0))
    bad_slots[labs_idx + 1] = replace(certs[labs_idx + 1], pulses=(p1, p0))
    try:
        verify_typed_derivation(t, bad_slots, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "exchanged selector slots", exc)
        controls["exchanged_selector_slots_rejected"] = True
    else:
        raise ValueError("accepted exchanged selector slots")

    # 2. Incorrect pre-drive seed in choose / associate
    choose_idx = next(idx for idx, c in enumerate(certs)
                      if c.constructor_tag == "stepAssociate+stepVary")
    bad_seed = list(certs)
    bad_seed[choose_idx] = replace(certs[choose_idx], seed=certs[choose_idx].seed + 1)
    try:
        verify_typed_derivation(t, bad_seed, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "wrong pre-drive seed", exc)
        controls["wrong_selector_seed_rejected"] = True
    else:
        raise ValueError("accepted wrong selector seed")

    # 2b. Wrong central flip in choose meta
    bad_flip = list(certs)
    orig_flip, orig_lab, orig_k = certs[choose_idx].meta
    bad_flip[choose_idx] = replace(certs[choose_idx], meta=(orig_flip + 1, orig_lab, orig_k))
    try:
        verify_typed_derivation(t, bad_flip, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "wrong central flip in choose", exc)
        controls["wrong_choose_flip_rejected"] = True
    else:
        raise ValueError("accepted wrong central flip in choose")

    # 2c. Mutated calibrated_action on choose
    bad_cal = list(certs)
    bad_cal[choose_idx] = replace(certs[choose_idx], calibrated_action=certs[choose_idx].calibrated_action + 1)
    try:
        verify_typed_derivation(t, bad_cal, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "wrong choose calibrated_action", exc)
        controls["wrong_choose_action_rejected"] = True
    else:
        raise ValueError("accepted wrong choose calibrated_action")

    # 3. Refreshed passive duration (selector free AND receive free)
    free_idx = next(idx for idx, c in enumerate(certs)
                    if c.constructor_tag == "stepVary" and rows[c.row_index].rule == "free")
    bad_free = list(certs)
    orig_p = certs[free_idx].pulses[0]
    fresh_p = replace(orig_p, index=orig_p.index + 999)
    bad_free[free_idx] = replace(certs[free_idx], pulses=(fresh_p,))
    try:
        verify_typed_derivation(t, bad_free, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "refreshed passive duration", exc)
    else:
        raise ValueError("accepted refreshed selector passive duration")

    recv_free_idx = next(idx for idx, c in enumerate(certs)
                         if c.constructor_tag == "stepVary"
                         and rows[c.row_index].rule == "receive" and c.link_index == 2)
    bad_recv_free = list(certs)
    orig_rp = certs[recv_free_idx].pulses[0]
    bad_recv_free[recv_free_idx] = replace(certs[recv_free_idx],
                                           pulses=(replace(orig_rp, index=orig_rp.index + 999),))
    try:
        verify_typed_derivation(t, bad_recv_free, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "refreshed receive duration", exc)
        controls["refreshed_passive_duration_rejected"] = True
    else:
        raise ValueError("accepted refreshed receive passive duration")

    # 4. Altered single finite charge
    gate_idx = next(idx for idx, c in enumerate(certs) if c.finite_charge == 1)
    bad_charge = list(certs)
    bad_charge[gate_idx] = replace(certs[gate_idx], finite_charge=0)
    try:
        verify_typed_derivation(t, bad_charge, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError:
        pass
    else:
        raise ValueError("accepted altered finite charge")

    # 5. Altered single normal-price reference
    field_idx = next(idx for idx, c in enumerate(certs)
                     if c.constructor_tag == "stepField" and c.normal_price_tags)
    bad_price = list(certs)
    bad_price[field_idx] = replace(certs[field_idx], normal_price_tags=("forged price",))
    try:
        verify_typed_derivation(t, bad_price, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError:
        controls["altered_charge_or_normal_price_rejected"] = True
    else:
        raise ValueError("accepted altered normal-price reference")

    # 5b. Broken clean-state chain (clean_in mutation on row 1)
    bad_clean = list(certs)
    bad_clean[1] = replace(certs[1], clean_in=certs[1].clean_in + 1)
    try:
        verify_typed_derivation(t, bad_clean, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] in ("broken clean chain", "broken physical clean_in"), exc)
        controls["broken_clean_chain_rejected"] = True
    else:
        raise ValueError("accepted broken clean chain")

    # 5c. Mutated continuation suffix (cont_in mutation on pure rewrite)
    bad_cont = list(certs)
    bad_cont[choose_idx] = replace(certs[choose_idx], cont_in=certs[choose_idx].cont_in + 1)
    try:
        verify_typed_derivation(t, bad_cont, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] in ("broken continuation chain", "mutated continuation on pure rewrite"), exc)
        controls["mutated_continuation_rejected"] = True
    else:
        raise ValueError("accepted mutated continuation")

    # 5d. Wrong bijective reindex_perm (valid bijection placing wrong wire on the right)
    perm_idx = next(idx for idx, c in enumerate(certs)
                    if rows[c.row_index].rule == "spin" and len(c.reindex_perm) >= 2)
    bad_perm = list(certs)
    p_orig = certs[perm_idx].reindex_perm
    bad_perm[perm_idx] = replace(certs[perm_idx], reindex_perm=(p_orig[-1],) + p_orig[1:-1] + (p_orig[0],))
    try:
        verify_typed_derivation(t, bad_perm, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "bad operand reindex", exc)
        controls["wrong_reindex_perm_rejected"] = True
    else:
        raise ValueError("accepted wrong reindex_perm bijection")

    # 5e. Wrong lean_rule on non-terminal row
    bad_rule = list(certs)
    bad_rule[gate_idx] = replace(certs[gate_idx], lean_rule="ReplayChain.forgedRule")
    try:
        verify_typed_derivation(t, bad_rule, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "bad lean_rule", exc)
        controls["wrong_lean_rule_rejected"] = True
    else:
        raise ValueError("accepted wrong lean_rule")

    # 5f. Two-row consistent clean_out teleport exploit (rule conclusion soundness)
    consec_idx = next(idx for idx in range(len(certs) - 1)
                      if certs[idx].constructor_tag == "stepDeployed"
                      and certs[idx + 1].constructor_tag == "stepDeployed")
    bad_teleport = list(certs)
    forged_state = 999999
    bad_teleport[consec_idx] = replace(certs[consec_idx], clean_out=forged_state)
    bad_teleport[consec_idx + 1] = replace(
        certs[consec_idx + 1],
        clean_in=t.act(certs[consec_idx + 1].actual_channel, forged_state),
    )
    try:
        verify_typed_derivation(t, bad_teleport, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "bad gate rule conclusion", exc)
        controls["two_row_clean_teleport_rejected"] = True
    else:
        raise ValueError("accepted two-row clean_out teleport")

    # 5g. Forged labs pre-drive seed exploit (row_entry_clean binding)
    bad_labs_seed = list(certs)
    fake_seed = certs[labs_idx].seed + 777
    prod_node = certs[labs_idx].calibrated_action
    bad_labs_seed[labs_idx] = replace(certs[labs_idx], seed=fake_seed,
                                      clean_out=t.act(prod_node, fake_seed))
    bad_labs_seed[labs_idx + 1] = replace(certs[labs_idx + 1], seed=fake_seed,
                                          clean_in=t.act(prod_node, fake_seed))
    try:
        verify_typed_derivation(t, bad_labs_seed, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "forged labs pre-drive seed", exc)
        controls["forged_labs_seed_rejected"] = True
    else:
        raise ValueError("accepted forged labs pre-drive seed")

    # 6. Terminal tampering & swapped raw-factor ordering
    if not bell:
        bad_raw = replace(term_cert, calibrated_action=("b.flag", "b", "F", "D"))
        try:
            verify_typed_derivation(t, certs, bad_raw, rows, slots, charts, spaces, cut, bell)
        except ValueError as exc:
            require(exc.args[0][0] == "swapped raw-factor order", exc)
            controls["swapped_raw_order_rejected"] = True
        else:
            raise ValueError("accepted swapped raw-factor order")
        bad_term = replace(term_cert, lean_rule="ExecutedReplay.bellTerminalWithTwoExteriorPullbacks")
        try:
            verify_typed_derivation(t, certs, bad_term, rows, slots, charts, spaces, cut, bell)
        except ValueError as exc:
            require(exc.args[0] == "wrong terminal instrument", exc)
            controls["changed_terminal_rejected"] = True
        else:
            raise ValueError("accepted decoder on bare cut")
    else:
        bad_bell_term = replace(term_cert, lean_rule="ExecutedReplay.rawPartialTraceInstrument")
        try:
            verify_typed_derivation(t, certs, bad_bell_term, rows, slots, charts, spaces, cut, bell)
        except ValueError as exc:
            require(exc.args[0] == "wrong terminal instrument", exc)
            controls["changed_terminal_rejected"] = True
        else:
            raise ValueError("accepted wrong Bell terminal")

    # 7. (A3.4-R Control 1) Reordered CZ tour preserving nominal endpoint and total charge 33
    cz_step_start = next(i for i, r in enumerate(rows[:cut[0]]) if r.step.op == "CX")
    cz_start = cz_step_start + 7
    # Visit 0 is (-1,-1) (5 rows: cz_start..cz_start+5), Visit 1 is (-1,0) (3 rows: cz_start+5..cz_start+8).
    # Swapping visits 0 and 1 keeps total rows=33, total charge=33, and identical ideal CZ product.
    reordered_rows = list(rows)
    reordered_rows[cz_start:cz_start + 8] = rows[cz_start + 5:cz_start + 8] + rows[cz_start:cz_start + 5]
    try:
        verify_cz_tours(t, certs, reordered_rows, cut[0])
    except ValueError as exc:
        require(exc.args[0][0] == "reordered cz tour", exc)
        controls["reordered_cz_tour_rejected"] = True
    else:
        raise ValueError("accepted reordered CZ tour")

    # 8. (A3.4-R Control 2) Wrong per-pair CZ charge with compensating charge elsewhere (total stays 33)
    # Visit 0 has 5 rows (cz_start..cz_start+4); Visit 2 is (-1,1) with 5 rows (cz_start+8..cz_start+12).
    # Change one cert in Visit 0 from 1->0 (5->4) and one cert in Visit 2 from 1->2 (5->6): sum stays 33.
    v0_ci = next(idx for idx, c in enumerate(certs) if c.row_index == cz_start)
    v2_ci = next(idx for idx, c in enumerate(certs) if c.row_index == cz_start + 8)
    bad_cz_chg = list(certs)
    bad_cz_chg[v0_ci] = replace(certs[v0_ci], finite_charge=0)
    bad_cz_chg[v2_ci] = replace(certs[v2_ci], finite_charge=2)
    try:
        verify_cz_tours(t, bad_cz_chg, rows, cut[0])
    except ValueError as exc:
        require(exc.args[0][0] == "wrong cz pair charge", exc)
        controls["wrong_cz_pair_charge_compensated_rejected"] = True
    else:
        raise ValueError("accepted compensated wrong CZ per-pair charge")

    # 9. (A3.4-R Control 3) Changed complete-space extension agreeing on the clean subspace
    # (a) Symbolic derivation check: replacing padded "execute" with non-padded extension node
    dep_idx = next(idx for idx, c in enumerate(certs) if c.constructor_tag == "stepDeployed")
    orig_ch_node = t.terms[certs[dep_idx].actual_channel]
    alt_ch = t.node("execute_alt_complement", *orig_ch_node[1:])
    bad_ext = list(certs)
    bad_ext[dep_idx] = replace(certs[dep_idx], actual_channel=alt_ch)
    try:
        verify_typed_derivation(t, bad_ext, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "non-padded fullspace extension", exc)
    else:
        raise ValueError("accepted non-padded fullspace extension in derivation")
    # (b) Exact 3x3 Gaussian-rational check: diag(1,1,1) passes; diag(1,1,-1) agrees on clean 2D frame but fails off-frame
    require(verify_padded_extension_semantics(((Q(1), Q(0)), (Q(1), Q(0)), (Q(1), Q(0)))),
            "padded extension failed")
    try:
        verify_padded_extension_semantics(((Q(1), Q(0)), (Q(1), Q(0)), (Q(-1), Q(0))))
    except ValueError as exc:
        require(exc.args[0][0] == "changed fullspace extension off clean frame", exc)
        controls["changed_fullspace_extension_rejected"] = True
    else:
        raise ValueError("accepted altered off-frame fullspace extension")

    # 10. (A3.4-R Control 4) Omitted or interchanged exterior pullback at Bell terminal
    if bell:
        outer_term = t.terms[term_cert.actual_channel]  # ("via", d_b, mid)
        mid_term = t.terms[outer_term[2]]               # ("via", d_bflag, inst)
        inner_inst = mid_term[2]
        # (a) Omitted both exterior pullbacks
        omitted_term = replace(term_cert, actual_channel=inner_inst, cont_in=inner_inst, cont_out=inner_inst)
        try:
            verify_typed_derivation(t, certs, omitted_term, rows, slots, charts, spaces, cut, bell)
        except ValueError as exc:
            require(exc.args[0][0] == "omitted exterior pullback", exc)
        else:
            raise ValueError("accepted Bell terminal with omitted exterior pullbacks")
        # (b) Swapped order of exterior pullbacks (b.flag outside b)
        swapped_ch = t.node("via", mid_term[1], t.node("via", outer_term[1], inner_inst))
        swapped_term = replace(term_cert, actual_channel=swapped_ch, cont_in=swapped_ch, cont_out=swapped_ch)
        try:
            verify_typed_derivation(t, certs, swapped_term, rows, slots, charts, spaces, cut, bell)
        except ValueError as exc:
            require(exc.args[0][0] == "swapped exterior pullback", exc)
            controls["omitted_or_swapped_exterior_pullback_rejected"] = True
        else:
            raise ValueError("accepted Bell terminal with swapped exterior pullbacks")

    # 11. (A3.4-R Control 5) Mutated hidden_index_delta ("DROP ALL") or terminal reindex_perm ((999,))
    bad_hdelta = [replace(c, hidden_index_delta="DROP ALL") for c in certs]
    bad_term_hdelta = replace(term_cert, hidden_index_delta="DROP ALL")
    try:
        verify_typed_derivation(t, bad_hdelta, bad_term_hdelta, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] in ("bad hidden_index_delta", "bad terminal hidden_index_delta"), exc)
    else:
        raise ValueError("accepted DROP ALL hidden_index_delta")
    try:
        verify_typed_derivation(t, bad_hdelta, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "bad hidden_index_delta", exc)
    else:
        raise ValueError("accepted mutated step hidden_index_delta")
    bad_term_perm = replace(term_cert, reindex_perm=(999,))
    try:
        verify_typed_derivation(t, certs, bad_term_perm, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "bad terminal reindex_perm", exc)
        controls["mutated_hidden_delta_or_term_reindex_rejected"] = True
    else:
        raise ValueError("accepted mutated terminal reindex_perm")

    # 12. (A3.4-R Control 6) Repeated bare-cut index staying within the correct cut kind
    if not bell:
        cut_ends = [o[0] for o in outcomes]
        cut_windows = [o[1].window for o in outcomes]
        require(verify_strict_calendar_indices(cut_ends, cut_windows), "strict bare calendar failed")
        # (a) Repeated early cut (earlyB index 12 replaced by earlyB index 11: both in 1.x)
        rep_early = list(cut_ends)
        rep_early[12] = rep_early[11]
        try:
            verify_strict_calendar_indices(rep_early, cut_windows)
        except ValueError as exc:
            require(exc.args[0][0] == "repeated bare cut index", exc)
        else:
            raise ValueError("accepted repeated early bare cut index")
        # (b) Repeated paired cut (pairedBFlag index 23 replaced by pairedBFlag index 22: both in 2.x)
        rep_paired = list(cut_ends)
        rep_paired[23] = rep_paired[22]
        try:
            verify_strict_calendar_indices(rep_paired, cut_windows)
        except ValueError as exc:
            require(exc.args[0][0] == "repeated bare cut index", exc)
            controls["repeated_bare_cut_index_rejected"] = True
        else:
            raise ValueError("accepted repeated paired bare cut index")

    # 13. (A3.4-R Control 7) Normal price reassigned to wrong physical occurrence with unchanged totals
    f_idx1 = next(idx for idx, c in enumerate(certs)
                  if c.constructor_tag == "stepField" and c.normal_price_tags == ("storage",))
    f_idx2 = next(idx for idx, c in enumerate(certs)
                  if c.constructor_tag == "stepField" and c.normal_price_tags != ("storage",)
                  and c.normal_price_tags)
    bad_reassigned = list(certs)
    bad_reassigned[f_idx1] = replace(certs[f_idx1], normal_price_tags=certs[f_idx2].normal_price_tags)
    bad_reassigned[f_idx2] = replace(certs[f_idx2], normal_price_tags=certs[f_idx1].normal_price_tags)
    # Confirm aggregate category totals are identical before verification
    orig_tot = Counter(tag for c in certs for tag in c.normal_price_tags)
    mut_tot = Counter(tag for c in bad_reassigned for tag in c.normal_price_tags)
    require(orig_tot == mut_tot, "control setup changed totals")
    try:
        verify_typed_derivation(t, bad_reassigned, term_cert, rows, slots, charts, spaces, cut, bell)
    except ValueError as exc:
        require(exc.args[0][0] == "reassigned normal price occurrence", exc)
        controls["reassigned_normal_price_occurrence_rejected"] = True
    else:
        raise ValueError("accepted reassigned normal price occurrence")

    # 14. (A3.4-R Control 8) Ideal endpoint matrix-unit mismatch on off-diagonal coherence
    # Exercised directly through the REAL Bell terminal() exterior-pullback coherence verifier:
    # flipping column 1's returned double-turn phase (-1 -> +1) preserves BOTH diagonal basis inputs
    # |0><0| and |1><1| identically yet breaks off-diagonal coherence |0><1| -> -|0><1|.
    if bell:
        end_cut, mark_cut = cut
        try:
            terminal(t, rows, end_cut, mark_cut, spaces[end_cut], True,
                     pullback_phase_override={1: (Q(1), Q(0))})
        except ValueError as exc:
            require(exc.args[0][0] == "ideal off-diagonal coherence mismatch", exc)
            controls["ideal_offdiag_coherence_mismatch_rejected"] = True
        else:
            raise ValueError("accepted ideal off-diagonal coherence mismatch in terminal()")

    return controls


def verify_schedule(bell, shared_t=None):
    rows, marks = flatten(bell)
    slots, spaces = date(rows), shaped(rows)
    charts, perms = ordered_charts(rows)
    require(len(charts) == len(spaces) and
            all(frozenset(c) == s for c, s in zip(charts, spaces)),
            "ordered chart / space mismatch")
    t = shared_t if shared_t is not None else Expressions()
    stages = emit(t, rows, slots, spaces)
    outcomes = marks[-1:] if bell else marks
    cut_records = []
    cut_cert_sigs = []
    cut_word_ivs = []
    summary = {}
    for cut in outcomes:
        n, detail = comparison(t, stages, rows, slots, spaces, cut, bell)
        certs, term_cert = build_typed_derivation(t, stages, rows, slots, charts, perms, spaces, cut, bell)
        tn, tdetail = verify_typed_derivation(t, certs, term_cert, rows, slots, charts, spaces, cut, bell,
                                              init_clean=stages[0].src)
        require(tn == n and tdetail == detail, ("typed derivation mismatch", cut[1]))
        before, face = cut
        wivs = partition_word_intervals(stages, rows, before)
        wn = verify_word_partition(wivs, stages, rows, charts, before)
        require(wn == n, ("word partition charge vs comparison mismatch", face, wn, n))
        if cut == outcomes[-1]:
            verify_acoustic_tours(wivs, rows, charts, before)
            verify_cx_refinement(wivs, rows, charts, before)
        require(n == sum(r.rule not in ("field", "move", "history", "labs") for r in rows[:before]),
                ("lost charge", face))
        require(detail == Counter(a for r in rows[:before] for a in r.field), face)
        require(detail["full receive"] == detail["full selector 0"] ==
                detail["full selector 1"] == 6, "contact budget")
        require(detail["spent warm with Gibbs purifier"] == 1 and
                detail["ordered state and acquisition"] == 1, "joint preparation")
        require(detail["calibrated row"] == detail["propagation and crossing"], face)
        cut_records.append((n, detail, term_cert))
        cut_cert_sigs.append((before, tuple(_cert_prefix_signature(c) for c in certs)))
        cut_word_ivs.append((before, wivs))
        if face.window in ("1.open", "2.open", "receipt", "4.1"):
            summary[face.window] = n
    charged = verify_cut_collection(cut_records, bell)
    controls = verify_typed_negative_controls(t, stages, rows, slots, charts, perms, spaces, outcomes, bell)
    # Charge all motion at the true mark including the final crossing.
    idx = next(i for i, r in enumerate(rows) if r.step.window == "1.5" and r.step.op == "idle")
    try:
        comparison(t, stages, rows, slots, spaces, outcomes[-1], bell, possible_skip=idx)
    except ValueError as exc:
        require(exc.args[0] == ("suffix mismatch", idx), exc)
    else:
        raise ValueError("missed deleted idle")
    if bell:
        # Splitting W into three strict pieces allows both local unloads
        # and the full handler in their respective proper subintervals.
        for w, count in (("a.unload", 129), ("b.unload", 129), ("handler", 6893)):
            require(sum(len(ps) for r, ps in zip(rows, slots) if r.step.window == w) == count, w)
        x = Step("handler", "X", ("fa",))
        require(not all(fixes_bit(g, "fa") for g in lower(x)), "mutable-arrival control")
        # The all-zero arrivals are compatible with a failed source
        # on a faulty copy. A bare arrival instrument must be rejected.
        wrong = spaces[-1] - {"history.a"}
        try:
            terminal(t, rows, len(rows), marks[-1][1], wrong, bell)
        except ValueError as exc:
            require(exc.args[0] == "missing final factor", exc)
        else:
            raise ValueError("unrefined arrival accepted")
    else:
        for x in ("F", "D"):
            partial = [r for r in rows if r.step.op != "handoff" or r.wires[-1] != x]
            try:
                shaped(partial)
            except ValueError as exc:
                bad = exc.args[0]
                require(bad.step.op == "write" and bad.wires[0] == x, exc)
            else:
                raise ValueError("vacant late target was exposed")
        # Real omitted-bare-cut negative control through verify_cut_collection
        try:
            verify_cut_collection(cut_records[:-1], bell)
        except ValueError as exc:
            require(exc.args[0][0] == "omitted bare cut", exc)
        else:
            raise ValueError("accepted omitted bare cut")
    require(all(controls.values()), controls)
    return rows, slots, charged, summary, cut_cert_sigs, cut_word_ivs, stages, charts


def verify_word_and_correlated_controls(shared_t, bell_rows, bell_stages, bell_charts, bell_ivs,
                                        bare_rows, bare_stages, bare_charts, bare_cut_ivs, bare_cut_ends, prefix_ivs):
    """Execute all 28 decisive A3.4-RR through A3.4-RRRRR negative controls (Controls 27..54)."""
    rr_controls = {}

    # A3.4-RR Control 1: Replace preflight row 1 ("I-W", -1) orbital swap's ideal command by identity
    require(bell_ivs[1].lo == 1 and bell_ivs[1].hi == 2 and bell_ivs[1].lean_ctor == "WordStep.orbitalShift",
            "expected row 1 orbitalShift")
    bad_shift_ctor = list(bell_ivs)
    bad_shift_ctor[1] = replace(bell_ivs[1], lean_ctor="WordStep.idleContact", ideal_is_identity=True)
    try:
        verify_word_partition(tuple(bad_shift_ctor), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] == "bad idleContact", exc)
    else:
        raise ValueError("accepted idleContact constructor on preflight row 1 orbital shift")

    bad_shift_clean = list(bell_ivs)
    bad_shift_clean[1] = replace(bell_ivs[1], clean_dst=bell_ivs[1].clean_src)
    try:
        verify_word_partition(tuple(bad_shift_clean), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] in ("bad word clean dst", "nonidentity orbital shift given identity ideal"), exc)
    else:
        raise ValueError("accepted clean_dst == clean_src on preflight row 1 orbital shift")

    bad_shift_rows = list(bell_rows)
    bad_shift_rows[1] = replace(bell_rows[1], generator="compensated identity")
    try:
        verify_word_partition(bell_ivs, bell_stages, bad_shift_rows, bell_charts, len(bad_shift_rows))
    except ValueError as exc:
        require(exc.args[0][0] == "non-shift in orbitalShift", exc)
        rr_controls["orbital_shift_identity_ideal_rejected"] = True
    else:
        raise ValueError("accepted compensated identity generator on preflight row 1 orbital shift")

    # A3.4-RR Control 2: Replace a tagged exchange (write/take) by identity while preserving charge 1
    tag_idx = next(idx for idx, iv in enumerate(bell_ivs) if iv.lean_ctor == "WordStep.taggedContact")
    bad_tag_ctor = list(bell_ivs)
    bad_tag_ctor[tag_idx] = replace(bell_ivs[tag_idx], lean_ctor="WordStep.idleContact", ideal_is_identity=True)
    require(bad_tag_ctor[tag_idx].charge == 1, "control setup changed charge")
    try:
        verify_word_partition(tuple(bad_tag_ctor), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] == "bad idleContact", exc)
    else:
        raise ValueError("accepted idleContact constructor on tagged exchange")

    bad_tag_clean = list(bell_ivs)
    bad_tag_clean[tag_idx] = replace(bell_ivs[tag_idx], clean_dst=bell_ivs[tag_idx].clean_src)
    try:
        verify_word_partition(tuple(bad_tag_clean), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] in ("bad word clean dst", "nonidentity tagged exchange given identity ideal"), exc)
    else:
        raise ValueError("accepted clean_dst == clean_src on tagged exchange")

    bad_tag_rows = list(bell_rows)
    tag_row = bell_ivs[tag_idx].lo
    bad_tag_rows[tag_row] = replace(bell_rows[tag_row], generator="compensated identity")
    try:
        verify_word_partition(bell_ivs, bell_stages, bad_tag_rows, bell_charts, len(bad_tag_rows))
    except ValueError as exc:
        require(exc.args[0][0] == "non-tagged in taggedContact", exc)
        rr_controls["tagged_exchange_identity_ideal_rejected"] = True
    else:
        raise ValueError("accepted compensated identity generator on tagged exchange")

    # A3.4-RR Control 3: Count selector-X (row 2672) BOTH inside WordStep.selector AND standalone,
    # OR omit it from the partition
    sel_idx = next(idx for idx, iv in enumerate(bell_ivs) if iv.lean_ctor == "WordStep.selector")
    sel_iv = bell_ivs[sel_idx]
    require(sel_iv.lo == 2669 and sel_iv.hi == 2674, ("unexpected first selector span", sel_iv))
    bell_st_by_row = {st.row: st for st in bell_stages}
    st2672 = bell_st_by_row[2672]
    dup_x = WordInterval(
        lo=2672, hi=2673, lean_ctor="WordStep.deployedGate", charge=1,
        ideal_is_identity=False, normal_entries=(),
        clean_src=st2672.src, clean_dst=st2672.dst,
        actual_channels=(st2672.links,),
    )
    bad_dup = list(bell_ivs[:sel_idx + 1]) + [dup_x] + list(bell_ivs[sel_idx + 1:])
    try:
        verify_word_partition(tuple(bad_dup), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] == "overlapping word intervals", exc)
    else:
        raise ValueError("accepted double-counted selector-X")
    bad_omit = list(bell_ivs)
    bad_omit[sel_idx] = replace(sel_iv, hi=2672)
    try:
        verify_word_partition(tuple(bad_omit), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] in ("gap in word interval partition", "bad selector interval",
                                   "bad word clean dst", "word actual channel mismatch"), exc)
        rr_controls["selector_x_double_counted_or_omitted_rejected"] = True
    else:
        raise ValueError("accepted omitted selector-X")

    # A3.4-RR Control 4: Replace correlated 2.open state (80/81, 0, 0, 1/81) by product of marginals
    real_two_open, asym_two_open = compute_two_open_joint_laws(bare_rows, bare_stages)
    verify_correlated_two_open_state(real_two_open)
    product_two_open = {
        (0, 0): Q(80, 81) * Q(80, 81),
        (0, 1): Q(80, 81) * Q(1, 81),
        (1, 0): Q(1, 81) * Q(80, 81),
        (1, 1): Q(1, 81) * Q(1, 81),
    }
    try:
        verify_correlated_two_open_state(product_two_open)
    except ValueError as exc:
        require(exc.args[0][0] == "product factorization destroys 2.open correlation", exc)
        rr_controls["correlated_two_open_product_state_rejected"] = True
    else:
        raise ValueError("accepted product-of-marginals state at 2.open")

    # A3.4-RR Control 5: Structural split rejection for inserted U / U^{-1} around mark 2.open
    swap_u = {0: 1, 1: 0, 2: 2}
    require(swap_u[0] != 0 and all(swap_u[swap_u[o]] == o for o in (0, 1, 2)), "U not nonidentity involution")
    mut_bare_cuts = list(bare_cut_ivs)
    cut22_ivs = list(bare_cut_ivs[22])
    rem22_ivs = list(prefix_ivs[len(cut22_ivs):])
    c22 = cut22_ivs[-1].clean_dst
    u_node = shared_t.node("detour_orbital_swap", ("I-W", -1))
    c22_detour = shared_t.act(u_node, c22)
    require(c22_detour != c22, "detour U failed to change marked state")
    detour_u = WordInterval(
        lo=3467, hi=3468, lean_ctor="WordStep.orbitalShift", charge=1,
        ideal_is_identity=False, normal_entries=(),
        clean_src=c22, clean_dst=c22_detour,
        actual_channels=(("detour_U",),),
    )
    detour_u_inv = WordInterval(
        lo=3468, hi=3469, lean_ctor="WordStep.orbitalShift", charge=1,
        ideal_is_identity=False, normal_entries=(),
        clean_src=c22_detour, clean_dst=c22,
        actual_channels=(("detour_U_inv",),),
    )
    mut_cut22 = tuple(cut22_ivs + [detour_u])
    mut_rem22 = tuple([detour_u_inv] + rem22_ivs)
    require(mut_cut22[-1].clean_dst == mut_rem22[0].clean_src == c22_detour
            and mut_rem22[0].clean_dst == rem22_ivs[0].clean_src == c22,
            "detour inverse seam mismatch")
    require(mut_cut22 + mut_rem22 != prefix_ivs, "detour split unexpectedly equals structural prefix")
    mut_bare_cuts[22] = mut_cut22
    try:
        verify_structural_word_splits(bell_ivs, mut_bare_cuts, bare_cut_ends, prefix_row_end=3469)
    except ValueError as exc:
        require(exc.args[0][0] == "structural prefix split mismatch", exc)
        rr_controls["inserted_inverse_pair_around_mark_rejected"] = True
    else:
        raise ValueError("accepted invertible detour U / U^{-1} around mark 2.open")

    # A3.4-RR Control 6: Reassign a valid normal-price entry to a different physical occurrence
    n_idx1 = next(idx for idx, iv in enumerate(bell_ivs)
                  if iv.lean_ctor == "WordStep.idleContact" and iv.normal_entries)
    n_idx2 = next(idx for idx, iv in enumerate(bell_ivs)
                  if iv.lean_ctor == "WordStep.field" and iv.normal_entries)
    bad_occ = list(bell_ivs)
    e1 = bell_ivs[n_idx1].normal_entries[0]
    e2 = bell_ivs[n_idx2].normal_entries[0]
    bad_occ[n_idx1] = replace(bell_ivs[n_idx1], normal_entries=((e2[0], e1[1], e1[2]),))
    bad_occ[n_idx2] = replace(bell_ivs[n_idx2], normal_entries=((e1[0], e2[1], e2[2]),))
    orig_agg = Counter((cat, tag) for iv in bell_ivs for _, cat, tag in iv.normal_entries)
    mut_agg = Counter((cat, tag) for iv in bad_occ for _, cat, tag in iv.normal_entries)
    require(orig_agg == mut_agg, "control 6 changed aggregate ledger")
    try:
        verify_word_partition(tuple(bad_occ), bell_stages, bell_rows, bell_charts, len(bell_rows))
    except ValueError as exc:
        require(exc.args[0][0] in ("normal price occurrence outside step span",
                                   "reassigned word normal price occurrence"), exc)
        rr_controls["reassigned_word_normal_occurrence_rejected"] = True
    else:
        raise ValueError("accepted reassigned word normal-price occurrence")

    # A3.4-RRR Controls 33, 34, 35 (B-2RR): Forged WordStep.deployedGate substituted consistently on
    # BOTH Bell and bare branches for (33) acousticReset row 2, (34) blank row 2666, (35) taggedContact row 3292
    for ctrl_key, target_ctor, target_row, expected_err in (
        ("forged_deployed_on_acoustic_rejected", "WordStep.acousticReset", 2, "non-spin row assigned to deployedGate"),
        ("forged_deployed_on_blank_rejected", "WordStep.blank", 2666, "non-spin row assigned to deployedGate"),
        ("forged_deployed_on_tagged_rejected", "WordStep.taggedContact", 3292, "incompatible op assigned to deployedGate"),
    ):
        b_idx = next(idx for idx, iv in enumerate(bell_ivs) if iv.lo == target_row)
        require(bell_ivs[b_idx].lean_ctor == target_ctor, (ctrl_key, bell_ivs[b_idx]))
        mut_bell = list(bell_ivs)
        mut_bell[b_idx] = replace(bell_ivs[b_idx], lean_ctor="WordStep.deployedGate")
        try:
            verify_word_partition(tuple(mut_bell), bell_stages, bell_rows, bell_charts, len(bell_rows))
        except ValueError as exc:
            require(exc.args[0][0] == expected_err, (ctrl_key, exc))
        else:
            raise ValueError(("accepted forged deployedGate on Bell", ctrl_key, target_row))
        bare_full = bare_cut_ivs[-1]
        r_idx = next(idx for idx, iv in enumerate(bare_full) if iv.lo == target_row)
        require(bare_full[r_idx].lean_ctor == target_ctor, (ctrl_key, bare_full[r_idx]))
        mut_bare = list(bare_full)
        mut_bare[r_idx] = replace(bare_full[r_idx], lean_ctor="WordStep.deployedGate")
        try:
            verify_word_partition(tuple(mut_bare), bare_stages, bare_rows, bare_charts, len(bare_rows))
        except ValueError as exc:
            require(exc.args[0][0] == expected_err, (ctrl_key, exc))
            rr_controls[ctrl_key] = True
        else:
            raise ValueError(("accepted forged deployedGate on bare", ctrl_key, target_row))

    # A3.4-RRR Controls 36 & 37 (B-1RR): Exact Q[i] central-controlled vs uncontrolled acoustic JC tour
    v1_ctrl, coh_ctrl = simulate_jc_tour(central_controlled=True)
    v1_unctrl, coh_unctrl = simulate_jc_tour(central_controlled=False)
    require(v1_ctrl == {("d1", 1): (Q(1), Q(0))} and coh_ctrl == (Q(0), Q(-1, 2)),
            ("wrong controlled acoustic JC tour", v1_ctrl, coh_ctrl))
    require(v1_unctrl == {("d0", 1): (Q(0), Q(-1))} and v1_unctrl != v1_ctrl,
            ("uncontrolled acoustic did not corrupt inactive orbital", v1_unctrl))
    rr_controls["uncontrolled_acoustic_inactive_orbital_rejected"] = True
    require(coh_unctrl == (Q(0), Q(1, 2)) and coh_unctrl != coh_ctrl,
            ("uncontrolled acoustic cube did not flip vacuum/doublet coherence", coh_unctrl))
    rr_controls["uncontrolled_acoustic_cube_coherence_rejected"] = True

    # A3.4-RRR Control 38 (B-3RR): Unequal-marginal 2.open wrong-factor trace rejection
    verify_unequal_marginal_two_open(asym_two_open, trace_right=True)
    try:
        verify_unequal_marginal_two_open(asym_two_open, trace_right=False)
    except ValueError as exc:
        require(exc.args[0][0] == "wrong-factor trace on unequal-marginal 2.open state", exc)
        rr_controls["unequal_marginal_wrong_factor_trace_rejected"] = True
    else:
        raise ValueError("accepted wrong-factor trace on unequal-marginal 2.open state")

    # A3.4-RRR Controls 39-47 (B-3RR): Genuine end-to-end semantic mutation controls reaching
    # the Hidden-traced Bell Kraus/YES, exact Z[zeta_8] handler, Bell wire-chart, and bare partial-trace evaluations!
    for ctrl_key, mut_name, expected_prefix in (
        ("mutated_interpreted_bell_circuit_rejected", "bell_cx_flip",
         ("interpreted Bell raw 512-record Hidden-traced mismatch",
          "interpreted Bell Hidden-traced matrix-unit mismatch")),
        ("swapped_bell_unload_wires_rejected", "swap_a_unload",
         ("interpreted Bell raw 512-record Hidden-traced mismatch",
          "interpreted Bell Hidden-traced matrix-unit mismatch")),
        ("mutated_handler_t_gate_rejected", "drop_handler_t",
         ("handler simulation mismatch",)),
        ("broken_bare_admit_rejected", "break_1_admit",
         ("interpreted bare partial-trace mismatch",)),
        ("corrupted_bare_handoff_rejected", "corrupt_3_0_handoff",
         ("interpreted bare partial-trace mismatch",)),
        ("deleted_bare_send_write_rejected", "delete_2_open_send",
         ("interpreted bare partial-trace mismatch",)),
        ("bell_hidden_leak_rejected", "bell_hidden_leak",
         ("interpreted Bell raw 512-record Hidden-traced mismatch",
          "interpreted Bell Hidden-traced matrix-unit mismatch")),
        ("a_producer_hidden_leak_rejected", "a_producer_no_clear",
         ("interpreted Bell raw 512-record Hidden-traced mismatch",
          "interpreted Bell Hidden-traced matrix-unit mismatch")),
        ("dropped_bell_twirl_rejected", "drop_bell_twirl",
         ("interpreted Bell wire chart mismatch",)),
        # A3.4-RRRR Controls 48-52 (B-3RRR-4): Terminal-interface coordinate & off-diagonal probes,
        # caught by reached-state support and raw 512-record / grouped 128-outcome Hidden-traced
        # matrix-unit verification.
        ("flipped_history_a_rejected", "flip_history_a",
         ("interpreted Bell reached-state support mismatch",)),
        ("flipped_history_b_rejected", "flip_history_b",
         ("interpreted Bell reached-state support mismatch",)),
        ("flipped_a_flag_rejected", "flip_a_flag",
         ("interpreted Bell reached-state support mismatch",)),
        ("flipped_raw_b_flag_rejected", "flip_raw_b_flag",
         ("interpreted Bell reached-state support mismatch",)),
        ("flipped_bell_offdiag_phase_rejected", "flip_bell_offdiag_phase",
         ("interpreted Bell raw 512-record Hidden-traced mismatch",)),
    ):
        try:
            verify_interpreted_word_observations(
                bell_ivs, bell_rows, bell_charts,
                bare_cut_ivs, bare_rows, bare_charts, bare_cut_ends,
                mutate=mut_name,
            )
        except ValueError as exc:
            require(any(exc.args[0][0].startswith(p) for p in expected_prefix), (ctrl_key, exc))
            rr_controls[ctrl_key] = True
        else:
            raise ValueError(("accepted semantic mutation", ctrl_key, mut_name))

    # A3.4-RRRRR Controls 53 & 54 (KC8): (0,0)-fixing source-history permutations
    # (53: swap history.a <-> history.b; 54: controlled flip history.a ^= history.b),
    # each exercising BOTH Loop 1 (physical) AND Loop 2 (logical) reached-state support!
    for ctrl_key, phys_mut, port_mut in (
        ("swapped_history_ab_rejected", "swap_history_ab_phys", "swap_history_ab_port"),
        ("cnot_history_a_by_b_rejected", "cnot_history_a_by_b_phys", "cnot_history_a_by_b_port"),
    ):
        for mut_name, expected_msg in (
            (phys_mut, "interpreted Bell reached-state support mismatch"),
            (port_mut, "interpreted Bell port reached-state support mismatch"),
        ):
            try:
                verify_interpreted_word_observations(
                    bell_ivs, bell_rows, bell_charts,
                    bare_cut_ivs, bare_rows, bare_charts, bare_cut_ends,
                    mutate=mut_name,
                )
            except ValueError as exc:
                require(exc.args[0][0] == expected_msg, (ctrl_key, mut_name, exc))
            else:
                raise ValueError(("accepted history-permutation mutation", ctrl_key, mut_name))
        rr_controls[ctrl_key] = True

    return rr_controls


def check():
    prior = old.check()
    require(prior["kraus_entries"] == prior["prefix_units"] == 4096, "nominal coverage")
    shared_t = Expressions()
    a, sa, ca, ra, bell_sigs, bell_word_ivs, bell_stages, bell_charts = verify_schedule(True, shared_t)
    b, sb, cb, rb, bare_sigs, bare_word_ivs, bare_stages, bare_charts = verify_schedule(False, shared_t)
    left = next(i for i, r in enumerate(a) if r.step.window == "a.parity")
    right = next(i for i, r in enumerate(b) if r.step.window == "2.0")
    require(left == right == 3469 and a[:left] == b[:right] and sa[:left] == sb[:right],
            "different producer or early clock")
    prefix_charge = sum(r.rule not in ("field", "move", "history", "labs") for r in a[:left])
    require(prefix_charge == 3456, ("changed common prefix charge", prefix_charge))
    shared_prefix_bell = tuple(s for s in bell_sigs[0][1] if s[0] < left)
    shared_prefix_bare = tuple(s for s in bare_sigs[-1][1] if s[0] < right)
    require(shared_prefix_bell == shared_prefix_bare, "typed derivation prefix mismatch across Bell/bare")
    require(sum(s[-2] for s in shared_prefix_bell) == 3456, "typed derivation prefix charge mismatch")
    for j, (cut_end, cut_sig) in enumerate(bare_sigs):
        if j < 23:
            require(cut_end <= left and cut_sig == shared_prefix_bell[:len(cut_sig)],
                    ("prefixStop cut not literal prefix of shared anchor", j, cut_end))
        else:
            require(cut_end > left and cut_sig[:len(shared_prefix_bell)] == shared_prefix_bell,
                    ("postBranch cut does not extend shared anchor", j, cut_end))
    require(bell_sigs[0][1][:len(shared_prefix_bell)] == shared_prefix_bell,
            "Bell cut does not extend shared anchor")
    bell_ivs_full = bell_word_ivs[0][1]
    bare_cut_ends = [e for e, _ in bare_word_ivs]
    bare_cut_iv_list = [ivs for _, ivs in bare_word_ivs]
    prefix_ivs = verify_structural_word_splits(bell_ivs_full, bare_cut_iv_list, bare_cut_ends, left)
    bell_eval_entries = verify_interpreted_word_observations(
        bell_ivs_full, a, bell_charts,
        bare_cut_iv_list, b, bare_charts, bare_cut_ends,
    )
    require(bell_eval_entries == 4096, "interpreted Bell Kraus check incomplete")
    rr_controls = verify_word_and_correlated_controls(
        shared_t, a, bell_stages, bell_charts, bell_ivs_full,
        b, bare_stages, bare_charts, bare_cut_iv_list, bare_cut_ends, prefix_ivs,
    )
    require(all(rr_controls.values()), rr_controls)
    require(len(ca) == 1 and len(cb) == 45 and ca == [11894] and cb[-1] == 3593,
            "changed price")
    require(tuple(cb) == EXPECTED_BARE_COUNTS and sum(cb) == 151554,
            "changed 45-cut sequence")
    n = sum(ca + cb)
    require(n == 163436 + 11 + 1 == 163448, "two late admissions")
    per_call = Q(1, 6 * (n + 1))
    require(all(k * 6 * per_call < 1 for k in ca + cb) and n * 6 * per_call < 1, "finite share")
    return dict(
        bell=ra, bare=rb, N=n, common_rows=left, common_prefix_charge=prefix_charge,
        shared_prefix_certs_verified=True, structural_word_splits_verified=True,
        correlated_two_open_verified=True, raw_512_record_support_verified=True,
        interpreted_bell_kraus_entries=bell_eval_entries,
        bare_cuts=len(cb), bare_total=sum(cb), handler=6893, active_and_passive_pulses=18,
        handler_columns=128, histories=512,
        typed_derivation_verified=True,
        no_source_rejected=True, missing_handoffs_rejected=2,
        omitted_idle_rejected=True, overwritten_arrival_rejected=True,
        exchanged_selector_slots_rejected=True, wrong_selector_seed_rejected=True,
        refreshed_passive_duration_rejected=True, swapped_raw_order_rejected=True,
        changed_terminal_or_omitted_cut_rejected=True,
        altered_charge_or_normal_price_rejected=True,
        wrong_choose_flip_rejected=True,
        wrong_choose_action_rejected=True,
        broken_clean_chain_rejected=True,
        mutated_continuation_rejected=True,
        wrong_reindex_perm_rejected=True,
        wrong_lean_rule_rejected=True,
        two_row_clean_teleport_rejected=True,
        forged_labs_seed_rejected=True,
        reordered_cz_tour_rejected=True,
        wrong_cz_pair_charge_compensated_rejected=True,
        changed_fullspace_extension_rejected=True,
        omitted_or_swapped_exterior_pullback_rejected=True,
        mutated_hidden_delta_or_term_reindex_rejected=True,
        repeated_bare_cut_index_rejected=True,
        reassigned_normal_price_occurrence_rejected=True,
        ideal_offdiag_coherence_mismatch_rejected=True,
        **rr_controls,
    )


if __name__ == "__main__":
    print(check())
