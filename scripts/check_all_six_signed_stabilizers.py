#!/usr/bin/env python3
"""Check the signed Appendix A generators and the decoded retained marginal."""

from itertools import product
import json

import sympy as sp

from check_coherent_models import StabilizerState, full_stabilizer_density, reduced, require
from six_birds_bh.stabilizer import Pauli


WIRE = {name: index for index, name in enumerate('CLDBARPQ')}
STAGES = (
    (('h', 'C'), ('cx', 'C', 'B'), ('h', 'L'), ('cx', 'L', 'A'), ('h', 'D')),
    (('cx', 'B', 'L'), ('h', 'B')),
    (('h', 'A'), ('s', 'A')),
)
CLASSICAL_GENERATORS = (
    ('XD', 'XLXA', 'ZLZA', 'XCXB', 'ZCZB'),
    ('XD', 'XLXA', 'XBZLZA', 'XCZBXL', 'ZCXB'),
    ('XD', 'XLZA', 'XBZLYA', 'XCZBXL', 'ZCXB'),
)
REFERENCE_GENERATORS = ('ZDXR', 'XDZR', 'XCZBXL', 'ZCXB', 'XBZLXP', 'XLZAZP', 'ZAXQ', 'XBZLYAZQ')


def apply_gates(state, gates):
    for gate, *wires in gates:
        state.gate(gate, *(WIRE[wire] for wire in wires))


def signed_pauli(spec, parity):
    x = z = 0
    phase = 2 * parity
    for operator, wire in zip(spec[::2], spec[1::2], strict=True):
        bit = 1 << WIRE[wire]
        if operator in 'XY':
            x |= bit
        if operator in 'ZY':
            z |= bit
        phase += int(operator == 'Y')
    return Pauli(x, z, phase % 4)


def check_generators(state, specs, signs):
    declared = StabilizerState(state.n, [signed_pauli(spec, sign) for spec, sign in zip(specs, signs, strict=True)])
    require(declared.group() == state.group(), 'complete literal signed stabilizer group')


def check_tableaus():
    n_classical = n_quantum = 0
    for d, f0, f1 in product((0, 1), repeat=3):
        state = StabilizerState(5)
        apply_gates(state, [('x', wire) for wire, bit in (('D', d), ('L', f0), ('A', f1)) if bit])
        for gates, words in zip(STAGES, CLASSICAL_GENERATORS, strict=True):
            apply_gates(state, gates)
            check_generators(state, words, (d, f0, f1, 0, 0))
            n_classical += len(words)
    for f0, f1 in product((0, 1), repeat=2):
        state = StabilizerState(6)
        apply_gates(state, (('h', 'D'), ('cx', 'D', 'R')))
        apply_gates(state, [('x', wire) for wire, bit in (('L', f0), ('A', f1)) if bit])
        for gates, words in zip(STAGES, CLASSICAL_GENERATORS, strict=True):
            apply_gates(state, gates)
            check_generators(state, words[1:] + ('XDZR', 'ZDXR'), (f0, f1, 0, 0, 0, 0))
            n_quantum += len(words) + 1

    state = StabilizerState(8)
    for physical, reference in (('D', 'R'), ('L', 'P'), ('A', 'Q')):
        apply_gates(state, (('h', physical), ('cx', physical, reference)))
    for gates in STAGES:
        apply_gates(state, gates)
    check_generators(state, REFERENCE_GENERATORS, (0,) * len(REFERENCE_GENERATORS))

    apply_gates(state, (('cx', 'C', 'L'), ('h', 'C')))
    actual = reduced(full_stabilizer_density(state), [WIRE['C'], WIRE['B'], WIRE['A']], state.n)
    bell = sp.Matrix([1, 0, 0, 1])
    require(actual == sp.kronecker_product(sp.eye(2)/2, bell*bell.T/2),
            'decoded P4 density on the physical A, B and decoded C')
    return dict(p1_signed_generators=n_classical, p2_signed_generators=n_quantum,
                p4_signed_generators=len(REFERENCE_GENERATORS), exact_decoded_p4_marginal=True)


if __name__ == '__main__':
    print(json.dumps(check_tableaus()))
