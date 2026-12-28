#!/usr/bin/env python3
"""Check the nominal columns for the original protected-reader tests.

All array entries are rational. Each calculation acts on the entire
matrix-unit basis of its input, leaving any unmentioned tensor factor
unchanged. An unnormalized zero block is included. Physical error and
the two different comparisons for entropy are handled in Lean.
"""
from fractions import Fraction as Q
from itertools import product

if __package__:
    from . import check_protected_context_execution as duty
else:
    import check_protected_context_execution as duty

old, require = duty.m.old, duty.require
bits = old.bits
B, f, F, D, A, aFlag, pool = duty.ORDER+("pool",)
SITES = tuple(tuple(duty.ORDER[:j]) for j in range(7))


def gates(*operations):
    return "gates", operations


def read(*axes):
    return "read", axes


FINE = ("fine", ())
XB, XD = read(("X", B)), read(("X", D))
BF = gates(("CX", B, F))
JUMP = ((gates(("H", pool)), gates(("T", pool))),
        (gates(("CX", pool, B)),),
        (FINE, XB, gates(("S", B)), FINE, gates(("T", B))),
        (gates(("CX", B, F), ("S", f), ("H", pool)),), (), (),
        (read(("X", D), ("Z", B), ("Z", f), ("Z", F),
              ("Z", A), ("Z", aFlag), ("Z", pool)),))
LAST = read(("X", B), ("Z", f), ("Z", pool))
W1 = ((), (), (FINE, gates(("T", B), ("H", f)), read(("Z", B), ("X", f), ("Z", pool)),
               gates(("S", pool), ("T", f)), FINE, gates(("CX", pool, B)),
               gates(("H", B)), LAST, gates(("CX", B, f))), (BF,), (), (), ())
ZZ = read(("Z", B), ("Z", f))
TERMINAL = ((), (), (ZZ,), (BF,), (), (), (XD,))
BARE = ((),)*7


def admitted(word, cap):
    # Check every instruction against its actual clock and owner.
    rounds, layers, strokes, t, fine = 0, 0, 0, 0, []
    require(len(word) == 7 and cap in (0, 1), "clock catalogue")
    for j, actions in enumerate(word):
        wires = set(SITES[j]+((pool,) if cap else ()))
        require(len(actions) <= (10 if j <= 2 else 8), "slot count")
        for idx, (kind, ops) in enumerate(actions):
            if kind == "fine":
                require(j == 2 and not ops, "fine address")
                fine.append(idx)
                continue
            support = set()
            require(bool(ops), "empty primitive")
            for g, *pins in ops:
                if kind == "gates":
                    require(g in ("CX", "H", "S", "T") and len(pins) == 1+(g == "CX"), "layer")
                    strokes += 1
                    t += (g == "T")
                else:
                    require(kind == "read" and g in ("X", "Z") and len(pins) == 1, "read")
                require(len(set(pins)) == len(pins) and set(pins) <= wires and
                        not support.intersection(pins), "operand")
                support.update(pins)
            layers += (kind == "gates")
            rounds += (kind == "read")
    costs = (6+sum(map(len, word)), layers+rounds, layers, strokes, rounds, t, len(fine))
    require(all(x <= y for x, y in zip(costs, (16, 8, 6, 8, 2, 2, 2))), "cost")
    placement = tuple(fine.index(i) if i in fine else None for i in range(10))
    require(placement in set(duty.placements()), "address missing")
    windows = {s.window: s.wires for s in duty.ports(placement) if s.op == "mark"}
    for j, actions in enumerate(word):
        expected = tuple("late."+q if q in (A, aFlag) else q for q in SITES[j])
        for index in ("open", *range(len(actions))):
            require(windows[f"{j}.{index}"] == expected, "mark")
    require(windows["receipt"] == (B, f) and windows["6.end"] == expected, "closing marks")
    return costs


def xp(x, a, b):
    # H |x><x| H*, with the sign on both the ket and bra.
    return Q((-1)**(x*(a+b)), 2)


def bell_projector(i, j):
    return Q(i[0] == i[1] and j[0] == j[1], 2)


def verify_effect(basis, entry):
    # A real symmetric idempotent and its complement are positive.
    require(sum(entry(i, i) for i in basis) == 1, "rank")
    for i, j in product(basis, repeat=2):
        require(entry(i, j) == entry(j, i) ==
                sum(entry(i, k)*entry(k, j) for k in basis), "projector")


def fine_mark():
    require(JUMP[2][:2] == (FINE, XB), "jump order")
    order = next(old.interleavings())
    full = {i: old.simulate(i, old.ZERO, order) for i in bits(2)}
    # 8 is (sqrt(2))^6 from the six explicit Hadamards.
    def k(i, o, r):
        value = full[i].get(o+r, 0)
        require(value == old.fine_entry(i, o, r+(0, 0), (0, 0)), "fine")
        return Q(value, 8)

    # The four fine bits alone are exposed. A flag matrix unit
    # |v><w| is unchanged. No producer flag is projected here.
    count = 0
    for i, j in product(bits(2), repeat=2):
        total = 0
        for r in bits(4):
            pre = {(b, c): sum(k(i, (a, b), r)*k(j, (a, c), r) for a in range(2))
                   for b, c in bits(2)}
            flag_coeff = sum(pre[b, b] for b in range(2))
            total += flag_coeff
            for b, c in bits(2):
                require(pre[b, c] == (b == c)*flag_coeff/2, "wrong flag block")
                for x in range(2):
                    post = sum(xp(x, b, d)*pre[d, e]*xp(x, e, c) for d, e in bits(2))
                    require(post == xp(x, b, c)*flag_coeff/2, "wrong measured block")
                    count += 1
        require(total == (i == j), "missing fine mass")
    return count


def ghz(x, z, i, j):
    def amplitude(p):
        return (-1)**(x*p[0]) if p[1] == (z ^ p[0]) and p[0] == p[2] else 0
    return Q(amplitude(i)*amplitude(j), 2)


def third_clock():
    require(W1[2][-2:] == (LAST, gates(("CX", B, f))) and W1[3] == (BF,),
            "incorrect GHZ suffix")
    # Earlier history, hidden indices, A and references are arbitrary.
    # Last input coordinates (B,f,pool), then F arrives in |0>.
    totals = {ij: Q(0) for ij in product(bits(3), repeat=2)}
    count = 0
    for x, z, y in bits(3):
        verify_effect(bits(3), lambda i, j: ghz(x, z, i, j))

        def column(i):
            if i[1:] != (z, y):
                return {}
            # M(X_B,Z_f,Z_pool), CX_Bf, tick F, CX_BF. Pool is
            # fixed at y in this column and traced over after use.
            return {(b, b ^ z, b ^ 0): xp(x, b, i[0]) for b in range(2)}

        for i, j in totals:
            l, r = column(i), column(j)
            mass = sum(a*r.get(k, 0) for k, a in l.items())
            totals[i, j] += mass
            score = sum(a*b*ghz(x, z, t, s) for s, a in l.items() for t, b in r.items())
            require(score == mass, "lost coherent transfer")
            count += 1
        # Removing the second CX gives a product over F | Bf.
        wrong = {(b, b ^ z, 0): (-1)**(x*b) for b in range(2)}
        require(sum(Q(a*b, 2)*ghz(x, z, i, j) for i, a in wrong.items()
                    for j, b in wrong.items()) == Q(1, 4), "GHZ ablation")
    require(all(v == (i == j) for (i, j), v in totals.items()), "joint mass")
    return count


def sixth_clock():
    require(TERMINAL[2:6] == ((ZZ,), (BF,), (), ()) and TERMINAL[6] == (XD,), "D suffix")
    verify_effect(bits(2), bell_projector)
    # D and its visible reference. The preceding two-bit record and
    # CX_BF can act on every other factor and never touch this pair.
    # Sum those record weights by their full matrix-unit identity.
    for i, j in product(bits(3), repeat=2):
        def earlier(v, r):
            b, flag, formation = v
            return (b, flag, formation ^ b) if (b, flag) == r else None
        total = sum(earlier(i, r) is not None and earlier(i, r) == earlier(j, r)
                    for r in bits(2))
        require(total == (i == j), "c2 records")
    bare = sum(bell_projector(i, j)*bell_projector(j, i) for i, j in product(bits(2), repeat=2))
    inserted = Q(0)
    for x in range(2):
        def block(i, j):
            return sum(xp(x, i[0], k)*bell_projector((k, i[1]), (l, j[1]))*xp(x, l, j[0])
                       for k, l in bits(2))
        require(sum(block(i, i) for i in bits(2)) == Q(1, 2), "result mass")
        for i, j in product(bits(2), repeat=2):
            require(block(i, j) == xp(x, i[0], j[0])*xp(x, i[1], j[1])/2,
                    "replaced reference")
            inserted += block(i, j)*bell_projector(j, i)
    require(bare == 1 and inserted == Q(1, 2), "terminal separation")
    return (bare, inserted)


def check():
    require(admitted(JUMP, 1) == admitted(W1, 1) == (16, 8, 6, 8, 2, 2, 2), "full words")
    require(admitted(BARE, 0) == (6, 0, 0, 0, 0, 0, 0) and
            admitted(TERMINAL, 0) == (9, 3, 1, 1, 2, 0, 0), "bare or inserted")
    for x in range(2):
        verify_effect(range(2), lambda i, j: xp(x, i, j))
    return dict(words=4, fine_units=fine_mark(), ghz_units=third_clock(), bell=sixth_clock())


if __name__ == "__main__":
    print(check())
