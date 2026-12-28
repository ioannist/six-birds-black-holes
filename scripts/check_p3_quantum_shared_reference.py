#!/usr/bin/env python3
"""Exact original coherent decoder and shared-reference compatibility controls.

Integer numerators plus rational channel weights represent the inverse-Bell
Hadamard exactly. The analytic P56 source fixture is independent of producers.
Finite controls do not replace the Lean all-channel/all-reference statements.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import runpy


ROOT = Path(__file__).resolve().parents[1]
helper = runpy.run_path(str(ROOT / 'review/exploration/P56_PARTNER_AUDIT.py'))
mul, branch, trace, scale, add, base, original = (
    helper[n] for n in
    ('mul', 'branch', 'trace', 'scale', 'add', 'rankone_base', 'original')
)


def adjoint(matrix):
    return {(j, i): v for (i, j), v in matrix.items()}


def ptrace(matrix, kept):
    def pack(i):
        return sum(((i >> wire) & 1) << k for k, wire in enumerate(kept))
    removed_mask = ~sum(1 << wire for wire in kept)
    out = defaultdict(F)
    for (i, j), v in matrix.items():
        if (i & removed_mask) == (j & removed_mask):
            out[pack(i), pack(j)] += v
    return {ij: v for ij, v in out.items() if v}


def with_spectator(matrix, width):
    return {(i+16*r, j+16*r): v for r in range(1 << (width-4))
            for (i, j), v in matrix.items()}


def decoder_numerator(width):
    # Actual chronological CX(C,D), H(C). Only H has a sqrt(2) denominator.
    op = {}
    for i, j in product(range(1 << width), repeat=2):
        if (i & ~12) != (j & ~12):
            continue
        t, q, c, e = (i >> 2) & 1, (i >> 3) & 1, (j >> 2) & 1, (j >> 3) & 1
        if e == (c ^ q):
            op[i, j] = F((-1)**(t*c))
    identity = {(i, i): F(2) for i in range(1 << width)}
    assert mul(adjoint(op), op) == identity
    return op


def decode(matrix, width):
    state = scale(branch(decoder_numerator(width), matrix), F(1, 2))
    # Keep A,B,decoded C, then any external EF. Discard only unused D.
    return ptrace(state, [1, 0, 2] + list(range(4, width)))


def recorded(states, flag_wire):
    return add(*[{(i+(int(b) << flag_wire), j+(int(b) << flag_wire)): v
                  for (i, j), v in matrix.items()} for b, matrix in states.items()])


def phase_bell(d):
    return {(i, j): F((-1)**(d*((i & 1)+(j & 1))), 2)
            for i, j in product((0, 3), repeat=2)}


def tensor(left, right, left_width):
    return {(i+(u << left_width), j+(v << left_width)): a*b
            for (i, j), a in left.items() for (u, v), b in right.items() if a*b}


def one_wire(op, wire, width):
    return {(i, j): op[(i >> wire) & 1, (j >> wire) & 1]
            for i, j in product(range(1 << width), repeat=2)
            if (i & ~(1 << wire)) == (j & ~(1 << wire))
            and ((i >> wire) & 1, (j >> wire) & 1) in op}


def apply_one_channel(spec, matrix, wire, width):
    return add(*[scale(branch(one_wire(op, wire, width), matrix), weight)
                 for weight, op in spec])


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bare = {True: yes, False: add(identity, scale(yes, -1))}
    i2 = {(i, i): F(1) for i in range(2)}
    x = {(1, 0): F(1), (0, 1): F(1)}
    z = {(0, 0): F(1), (1, 1): F(-1)}
    channels = {
        'identity': [(F(1), i2)], 'X': [(F(1), x)], 'Z': [(F(1), z)],
        'XZ': [(F(1), mul(x, z))],
        'dephase_Z': [(F(1), {(a, a): F(1)}) for a in range(2)],
        'reset_zero': [(F(1), {(0, a): F(1)}) for a in range(2)],
        'depolarize': [(F(1, 4), p) for p in (i2, x, z, mul(x, z))],
    }
    for spec in channels.values():
        assert add(*[scale(mul(adjoint(k), k), w) for w, k in spec]) == i2
    q_ab = {(i, j): F(1, 2) for i, j in product((0, 3), repeat=2)}
    i4 = {(i, i): F(1) for i in range(4)}
    cq_ab = add(*[{(int(b)+2*i, int(b)+2*j): v
                   for (i, j), v in scale(p, F(1, 4)).items()}
                  for b, p in ((True, q_ab), (False, add(i4, scale(q_ab, -1))))])
    assert cq_ab[1, 7] == F(1, 8)
    source_returns = purified_returns = local_port_returns = phase_controls = 0
    off_diagonal_reference_cases = 0
    fidelities, conditional_yes = [], []
    for d in range(2):
        full, physical = original(d)
        decoded, decoded_full = decode(physical, 4), decode(full, 5)
        target = phase_bell(d)
        expected = {(a+2*b+4*b, a+2*c+4*c): F((-1)**(d*(b+c)), 4)
                    for a, b, c in product(range(2), repeat=3)}
        expected_full = {(a+2*b+4*b+8*a, e+2*c+4*c+8*e): F((-1)**(d*(b+c)), 4)
                         for a, e, b, c in product(range(2), repeat=4)}
        assert decoded == expected and ptrace(decoded, [1, 2]) == target
        source_returns += 1
        assert decoded_full == expected_full and ptrace(decoded_full, [0, 1, 2]) == decoded
        purified_returns += 1
        assert trace(mul(phase_bell(0), target)) == (F(1) if d == 0 else F(0))
        assert trace(mul(target, ptrace(decoded, [1, 2]))) == 1
        phase_controls += 1
        selected = {b: decode(branch(with_spectator(k, 5), full), 5) for b, k in bare.items()}
        omega = recorded(selected, 4)  # A,B,C,EF,flag
        assert trace(omega) == 1
        actual_ab = ptrace(omega, [4, 0, 1])
        assert actual_ab == cq_ab
        before_record = recorded({b: branch(with_spectator(k, 5), full)
                                  for b, k in bare.items()}, 5)
        source_n = ptrace(before_record, [4, 5, 1, 0])
        assert ptrace(omega, [3, 4, 0, 1]) == source_n
        assert ptrace(omega, [3, 2]) == ptrace(decoded_full, [3, 2])
        off_diagonal_reference_cases += int(any((i & 1) != (j & 1) for i, j in source_n))
        yes_bc = ptrace(selected[True], [1, 2])
        assert yes_bc == {(i, i): F(1, 16) for i in range(4)}
        yes_prob = trace(selected[True])
        assert yes_prob == F(1, 4)
        yes_fidelity = trace(mul(target, yes_bc))/yes_prob
        assert yes_fidelity == F(1, 4)
        conditional_yes.append(str(yes_fidelity))
        bc = ptrace(omega, [1, 2])
        assert bc == add(scale(target, F(1, 2)), scale(i4, F(1, 8)))
        fidelity = trace(mul(target, bc))
        assert fidelity == F(5, 8)
        fidelities.append(str(fidelity))
        # Both single-qubit marginals match: the missing data are correlations.
        assert ptrace(bc, [0]) == ptrace(target, [0])
        assert ptrace(bc, [1]) == ptrace(target, [1])
        for spec in channels.values():
            changed = apply_one_channel(spec, omega, 2, 5)
            alone = apply_one_channel(spec, decoded_full, 2, 4)
            assert ptrace(changed, [3, 4, 0, 1]) == source_n
            assert ptrace(changed, [3, 2]) == ptrace(alone, [3, 2])
            local_port_returns += 2
    assert off_diagonal_reference_cases == 2
    # Each port is individually feasible, but perfect BC forces the critical
    # CQAB cross-entry to vanish for every tested positive complement.
    complements = [{(a, a): F(1)} for a in range(4)]
    complements += [{(i, j): F(1, 2) for i, j in product(pair, repeat=2)}
                    for pair in combinations(range(4), 2)]
    for sigma in complements:
        extension = tensor(sigma, phase_bell(0), 2)  # tag,A,B,C
        assert trace(extension) == 1 and ptrace(extension, [2, 3]) == phase_bell(0)
        assert ptrace(extension, [0, 1, 2]).get((1, 7), F(0)) == 0
    left_extension = tensor(cq_ab, {(0, 0): F(1)}, 3)
    assert trace(left_extension) == 1 and ptrace(left_extension, [0, 1, 2]) == cq_ab
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction; integer inverse-Bell numerator/2 density action',
        'original_sources': 2, 'actual_coherent_source_returns': source_returns,
        'actual_purified_EF_source_returns': purified_returns,
        'explicit_phase_controls': phase_controls,
        'complete_exterior_channels_checked': len(channels),
        'full_external_reference_port_returns': local_port_returns,
        'off_diagonal_external_reference_cases': off_diagonal_reference_cases,
        'actual_bare_CQAB_yes_cross_entry': '1/8',
        'perfect_BC_product_CQAB_cross_entry': '0',
        'positive_BC_extensions_checked': len(complements),
        'each_port_separately_extendible': True,
        'actual_YES_probability': '1/4', 'conditional_YES_BC_fidelity': conditional_yes,
        'actual_joint_BC_fidelity': fidelities,
        'single_qubit_marginals_preserved': True,
        'scope': 'actual original source/phase/purifier controls; generic all-state incompatibility and all-reference compatibility require Lean; no quantum-budget minimum or all-time/gravity claim',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
