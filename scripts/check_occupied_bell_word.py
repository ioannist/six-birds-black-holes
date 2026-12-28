#!/usr/bin/env python3
"""Exact finite action through both acoustic banks and the handler bit.

Use CarrierEcho.edge,selected for the primitive -i swaps. The zig-zag
position is 2*n+s, with n the occupied mode and s the current flavor.
For the parity circuit every path has exactly six Hadamards. Store only
its integer numerator over sqrt(2)^6 = 8. Work with all basis columns
and matrix units. There are no sampled states or input independence
assumptions on the old four flavors.
"""
from collections import defaultdict
from itertools import combinations, product
from fractions import Fraction


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def bits(width):
    return tuple(product((0, 1), repeat=width))


def edge_word(j):
    """For the j-th flavor, move k to 2k in decreasing order.

    At entry n < 2**j. At exit n' = 2*n+s < 2**(j+1).
    k=0 is already in place. Never move a previously filled 2*k'.
    """
    return tuple(edge for k in reversed(range(1, 2 ** (j + 1)))
                 for edge in range(k, 2 * k))


def reset_column(p, word):
    power = 0
    for edge in word:
        # Even edges are X-carrier echoes. Odd edges use block (edge+1)/2.
        if edge % 2:
            require(1 <= (edge + 1) // 2 <= 16, "JC excitation outside profile")
        else:
            require(0 <= edge // 2 <= 15, "carrier sign profile outside range")
        if p in (edge, edge + 1):
            p = 2 * edge + 1 - p
            power = (power + 1) % 4  # amplitude (-i)^power
        require(0 <= p < 32, "spill outside ideal permutation path")
    return p, power


def banks():
    transitions = []
    for j in range(4):
        word = edge_word(j)
        columns = tuple(reset_column(p, word) for p in range(32))
        require(sorted(p for p, _ in columns) == list(range(32)), "not a permutation")
        for p in range(2 ** (j + 1)):
            require(columns[p][0] == 2 * p, "reset does not store input")
        transitions.append(columns)
    encoded = {}
    for inputs in bits(4):
        n = power = 0
        out = []
        for j, s in enumerate(inputs):
            p, e = transitions[j][2*n+s]
            out.append(p % 2)
            n, power = p // 2, (power + e) % 4
        require(tuple(out) == (0, 0, 0, 0), "live bank is not blank")
        encoded[inputs] = n, power
    # Compute the matrix of E^* E before discarding the spent mode.
    # An arbitrary input |a><b| tensored with any reference matrix R_ab
    # has blank |0000><0000| and the following scalar after the spent trace.
    for a, b in product(bits(4), repeat=2):
        na, ea = encoded[a]
        nb, eb = encoded[b]
        if na == nb:
            require(a == b and (ea-eb) % 4 == 0, "nonorthogonal spent states")
        else:
            require(a != b, "lost a diagonal entry")
    return sum(len(edge_word(j)) for j in range(4))


def site_swap(x, a):
    """W_x on the three positions with central site 0, in either flavor."""
    if a == x:
        return 0
    return x if a == 0 else a


def orbital_tours():
    # PhysicalProcessor.involutive with generator 1-W implements each
    # W, including W_0 = I. Conjugate the one central operation with
    # the same W before and after it. On each orbital exactly one of
    # the three blocks acts, even for an arbitrary spin-oscillator pulse.
    for a in range(3):
        live = []
        for x in range(3):
            c = site_swap(x, a)
            require(site_swap(x, c) == a, "orbital not restored")
            if c == 0:
                live.append(x)
        require(live == [a], "wrong contact multiplicity")
    for a, b in product(range(3), repeat=2):
        for c, t, out in bits(3):
            # Two H gates on the target. Each path amplitude is +/-1/2.
            value = 0
            for v in (0, 1):
                sign = (-1)**(t*v + v*out)
                for x, y in product(range(3), repeat=2):
                    # Only the existing central density contact acts.
                    # OccupiedGateInputs.normalized uses area pi*z_i^2*z_j^2.
                    if site_swap(x, a) == site_swap(y, b) == 0:
                        sign *= (-1)**(c*v)
                value += sign
            require(value == 2 * (out == (c ^ t)), "orbital-dependent controlled gate")


def swap_into_occupied(a, b):
    # Three phase-corrected controlled contacts, PhysicalProcessor.copy.
    b ^= a
    a ^= b
    b ^= a
    return a, b


def cx_column(control, target):
    """H·CZ·H, including its sign. The tours are checked in orbital_tours."""
    amplitudes = tuple(sum((-1)**(target*v + control*v + v*out) for v in (0, 1))
                       for out in (0, 1))
    require(sorted(amplitudes) == [0, 2], "controlled contact phase")
    return amplitudes.index(2)


def producer(site, n, *, omit_failure_gate=False):
    """Nominal issued word on a ready column, phase in powers of -i."""
    occupied, flag, output, phase = n, 0, 0, 0
    for j in (0, 1):
        if occupied == j:
            flag ^= 1
            phase += 1
    flag ^= 1
    if flag == 0:
        require(occupied in (0, 1), "exchange outside the ideal low input")
        if occupied:
            occupied, output = 0, occupied
            phase += 1
    phase -= output  # S
    if site == 1 and not omit_failure_gate:
        output = cx_column(flag, output)
    return (output, flag), occupied, phase % 4


def handoff():
    # The two symbols for n>=2 exhaust equal and unequal hidden labels.
    # No high input receives the success swap. The hidden number survives
    # until the spent trace and the output comes from the actual CX.
    require(producer(1, 2, omit_failure_gate=True) == ((0, 1), 2, 0), "negative control")
    require(producer(1, 2) == ((1, 1), 2, 0), "missing B fallback contact")
    for site, n, m in product((0, 1), range(4), range(4)):
        a, spent_a, phase_a = producer(site, n)
        b, spent_b, phase_b = producer(site, m)
        survives = spent_a == spent_b and a[1] == b[1]
        require(survives == ((n < 2 and m < 2) or (n == m >= 2)), "hidden label")
        if survives:
            require(phase_a == phase_b, "lost relative success phase")
            require((a, b) == (((n, 0), (m, 0)) if n < 2 else ((site, 1), (site, 1))),
                    "incorrect occupied fallback")
    for a, b in bits(2):
        require(swap_into_occupied(a, b) == (b, a), "warm holder was overwritten")


def reached_prefixes():
    """Trace both spent modes and the undisplayed systems on each matrix unit.

    The physical code columns are those of WholeRadiationChart.signal.
    TaggedRadiationContact.both sends *both* columns to these same labels
    with one common phase. Keep code column indices here. There are no
    idle calls on the ideal detached prefixes. The physical idle and
    spectator costs are charged separately on the actual state.
    """
    def route(pair):
        (a, ea, pa), (b, eb, pb) = (producer(i, n) for i, n in enumerate(pair))
        return (a, b), (ea, eb), (pa+pb) % 4

    def ideal(n, site):
        return (n, 0) if n < 2 else (site, 1)

    def nominal(x, y):
        return (x < 2 and y < 2) or (x == y >= 2)

    units = 0
    for a, b, aa, bb in product(range(4), repeat=4):
        (left, right), w, p = route((a, b))
        (left2, right2), w2, p2 = route((aa, bb))
        keep = w == w2 and (left[1], right[1]) == (left2[1], right2[1])
        require(keep == (nominal(a, aa) and nominal(b, bb)), "flag trace")
        if keep:
            require(p == p2, "relative phase on a complete producer block")
            require((left, right, left2, right2) ==
                    (ideal(a, 0), ideal(b, 1), ideal(aa, 0), ideal(bb, 1)), "ports")
        # B-only after tracing A, both flags, and the complete hidden legs.
        first = (right[0], right2[0]) if keep and left == left2 and right[1] == right2[1] else None
        # Both B and its flag are already out at the paired mark.
        pair = (right, right2) if keep and left == left2 else None
        wanted = (ideal(b, 1), ideal(bb, 1)) if a == aa and nominal(b, bb) else None
        require(pair == wanted, "B/flag comparator")
        require(first == (None if wanted is None else (wanted[0][0], wanted[1][0])), "B trace")
        # The F matrix unit is arbitrary. The two D indices are also
        # those of the untouched Bell reference, with coefficient 1/2.
        for f, ff, d, dd in bits(4):
            emitted = {}
            if pair and d == dd:
                emitted[((pair[0], f, d), (pair[1], ff, dd))] = Fraction(1, 2)
            expected = {} if wanted is None or d != dd else {
                ((wanted[0], f, d), (wanted[1], ff, d)): Fraction(1, 2)}
            require(emitted == expected, "F/D return with Bell reference")
            units += 1
    require(units == 4096, "missing prefix matrix unit")
    return units


def apply_gate(columns, gate):
    op, a, b = gate
    result = defaultdict(int)
    for state, numerator in columns.items():
        new = list(state)
        if op == "H":
            for bit in (0, 1):
                new[a] = bit
                result[tuple(new)] += (-1)**(bit * state[a]) * numerator
        else:
            require(op == "CX", "unknown gate")
            new[b] ^= state[a]
            result[tuple(new)] += numerator
    return {k: v for k, v in result.items() if v}


def wing(i):
    return (("CX", i, 2+i), ("H", i, None), ("CX", i, 4+i), ("H", i, None))


PREPARE = (("H", 2, None), ("CX", 2, 3), ("H", 4, None), ("CX", 4, 5))
ZERO = (0, 0, 0, 0)


def interleavings():
    for left in combinations(range(8), 4):
        streams = iter(wing(0)), iter(wing(1))
        yield tuple(next(streams[int(t not in left)]) for t in range(8))


def simulate(ab, bank, schedule):
    circuit = PREPARE + schedule
    require(sum(op == "H" for op, _, _ in circuit) == 6, "normalization changed")
    state = {ab + bank: 1}
    for gate in circuit:
        state = apply_gate(state, gate)
    return state


def register(record):
    # s.1 is the phase (XX) label in ThreeRealizations.pauliParityProj.
    za, zb, xa, xb, fa, fb = record
    return ((xa ^ xb, za ^ zb), (za, xa)), (fa, fb)


def handler(record):
    ((phase, parity), _), (fa, fb) = register(record)
    return int(not (fa or fb or phase or parity))


def physical_toffoli():
    """The source's 18 CX, 25 T, 2 H word, with four work bits.

    Off-diagonal phases are measured in eighth roots of unity. Compute
    the three pairwise XORs and the three-way XOR on fresh targets,
    then reverse all nine CNOTs after the phases. The two H gates each
    contribute a factor of 1/sqrt(2), accounted for by the final 2.
    """
    pairs = ((0, 1), (0, 2), (1, 2), (0, 1, 2))
    tours = tuple((i, 3+j) for j, q in enumerate(pairs) for i in q)
    phases = (1, 1, 1, 7, 7, 7, 1)
    require(2*len(tours) == 18 and sum(phases) == 25, "Toffoli charge")
    truth = {}
    for a, b, d in bits(3):
        value = []
        for out in (0, 1):
            total = 0
            for v in (0, 1):
                row = [a, b, v, 0, 0, 0, 0]
                for i, j in tours:
                    row[j] = cx_column(row[i], row[j])
                angle = sum(t*x for t, x in zip(phases, row)) % 8
                for i, j in reversed(tours):
                    row[j] = cx_column(row[i], row[j])
                require(row == [a, b, v, 0, 0, 0, 0], "dirty phase scratch")
                require(angle in (0, 4), "unexpected relative phase")
                total += (-1)**(d*v + angle//4 + v*out)
            value.append(total)
        require(value == [2*int(out == (d ^ (a & b))) for out in (0, 1)],
                "wrong Toffoli column")
        truth[a, b, d] = value.index(2)
    return truth


def appended(truth, record, target):
    # Six arrivals 0..5, three AND bits 6..8, result 9, four
    # Toffoli phase bits reused, two final copy targets R,E.
    w = list(record) + [0, 0, 0, target]
    pairs = ((0, 1), (2, 3))
    for i, j in pairs:
        w[j] = cx_column(w[i], w[j])
    for j in (1, 3, 4, 5):
        w[j] ^= 1
    chain = ((1, 3, 6), (4, 5, 7), (6, 7, 8))
    for i, j, k in chain:
        w[k] = truth[w[i], w[j], w[k]]
    w[9] = cx_column(w[8], w[9])
    for i, j, k in reversed(chain):
        w[k] = truth[w[i], w[j], w[k]]
    for j in (1, 3, 4, 5):
        w[j] ^= 1
    for i, j in reversed(pairs):
        w[j] = cx_column(w[i], w[j])
    require(w[:9] == list(record) + [0, 0, 0], "handler changed input or work")
    read, spent = cx_column(w[9], 0), cx_column(cx_column(w[9], 0), 0)
    require(read == spent == w[9], "output copies")
    return read


def process_results():
    truth = physical_toffoli()
    result = {}
    for r in bits(6):
        result[r] = appended(truth, r, 0)
        require(result[r] == handler(r), "handler predicate")
        require(appended(truth, r, 1) == 1-result[r], "flipped-target test")
    # Full-flavor H, T and X each use three central strokes and
    # four site swaps. Full CZ uses nine central strokes and 24 swaps.
    # Each CX has two additional full Hadamards. Prepare ten targets
    # with a thermal comparison, one per work, result and copy bit.
    single, controlled = 3+4, 2*(3+4)+9+24
    toffoli = (25+2)*single + 18*controlled
    gate_count = (4+1+2)*controlled + 8*single + 6*toffoli
    require((single, controlled, toffoli, gate_count) == (7, 47, 1035, 6595),
            "central handler count")
    return result, gate_count+10, controlled


def fine_entry(ab, cd, record, flags):
    """Entry of 8 * CompletedFlaggedBell.fineOp, row cd, column ab."""
    ((phase, parity), _), recorded_flags = register(record)
    if flags != recorded_flags or ab[0] ^ ab[1] != parity or cd[0] ^ cd[1] != parity:
        return 0
    return 2 * (-1)**(phase * (ab[0] ^ cd[0]))


def parity(result):
    schedules = tuple(interleavings())
    require(len(schedules) == 70, "missing local order")
    # Include every non-ready input as well. Across sites commutation must
    # persist for the full input, including a reference entangled with it.
    columns = {}
    for ab, bank in product(bits(2), bits(4)):
        col = simulate(ab, bank, schedules[0])
        for order in schedules[1:]:
            require(simulate(ab, bank, order) == col, "schedule dependence")
        columns[ab, bank] = col
    # Unitarity on the full bank and data, checked on every pair of columns.
    for k, l in product(columns, repeat=2):
        inner = sum(x*columns[l].get(j, 0) for j, x in columns[k].items())
        require(inner == 64 * (k == l), "nonunitary data-bank circuit")
    records = bits(6)
    require(len({register(r) for r in records}) == 64, "lost a raw record")
    require(len({(r, t ^ handler(r)) for r in records for t in (0, 1)}) == 128,
            "handler not reversible")
    # Both flag measurements are retained and no branch is renormalized.
    for r, ab, cd, flags in product(records, bits(2), bits(2), bits(2)):
        physical = columns[ab, ZERO].get(cd+r[:4], 0) if r[4:] == flags else 0
        require(physical == fine_entry(ab, cd, r, flags), "wrong complete Kraus column")
    for k, l in product(bits(4), repeat=2):
        yes = sum(fine_entry(k[:2], cd, r, k[2:]) * fine_entry(l[:2], cd, r, l[2:])
                  for r in records if result[r] for cd in bits(2))
        good = {(0, 0, 0, 0), (1, 1, 0, 0)}
        require(yes == 32 * (k in good and l in good), "wrong complete YES effect")
    # Negative control. A flipped ZZ blank kills YES for Phi+, although
    # either individual site still sees the same mixed ancilla marginal.
    for bank, expected in ((ZERO, 1), ((0, 1, 0, 0), 0)):
        total = sum((columns[(0, 0), bank].get(cd+r[:4], 0)
                     + columns[(1, 1), bank].get(cd+r[:4], 0))**2
                    for r in records if result[r] for cd in bits(2))
        require(Fraction(total, 128) == expected, "bank fault control")


def check():
    orbital_tours()
    edges = banks()
    handoff()
    prefix_units = reached_prefixes()
    result, handler_calls, fallback_calls = process_results()
    parity(result)
    return dict(prefix_units=prefix_units, handler_calls=handler_calls, fallback_calls=fallback_calls,
                appended_columns=2*len(result), orbital_pairs=9, edges=edges, old_bank_matrix_units=256, schedules=70, records=64,
                kraus_entries=64*4*4*4, flipped_blank_yes=0)


if __name__ == "__main__":
    print(check())
