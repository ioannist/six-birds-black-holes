#!/usr/bin/env python3
"""Exact replay of the retained product-X and exterior-causality controls."""

from itertools import product
import json

import sympy as sp

from check_coherent_models import reduced, require
from check_flagged_bell_port import bell_projection
from check_history_models import fixed_spec, g, signed


HALF = sp.Rational(1, 2)
QUARTER = sp.Rational(1, 4)


def ket_projector(size, index):
    ket = sp.eye(size)[:, index]
    return ket * ket.H


def gram_sum(operators):
    return sum((operator.H * operator for operator in operators), sp.zeros(operators[0].cols))


def check_parity_state_update():
    hadamard = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
    layer = sp.kronecker_product(hadamard, hadamard)
    x = sp.Matrix([[0, 1], [1, 0]])
    rho = bell_projection()
    for parity, outcomes in enumerate(((0, 3), (1, 2))):
        native = [ket_projector(4, outcome) * layer for outcome in outcomes]
        ideal = HALF * (sp.eye(4) + (-1)**parity * sp.kronecker_product(x, x))
        require(gram_sum(native) == ideal, 'coarse parity has the ideal effect on every state')
        if parity == 0:
            resolved = sum((op * rho * op.H for op in native), sp.zeros(4))
            luders = ideal * rho * ideal
            require(sp.trace(resolved) == sp.trace(luders) == 1, 'same deterministic even result')
            require(luders == rho and resolved == sp.diag(HALF, 0, 0, HALF),
                    'the complete measurement loses the even-sector coherence')
            require(layer.H * resolved * layer != luders,
                    'different state update even after returning to the input basis')


def source(diary):
    word = [g('h', 0), g('cx', 0, 2), g('h', 2), g('cx', 2, 3)]
    spec = fixed_spec('original_cut_two_product_x', 4, 1, 1, word, [2, 3, 0, 1], diary, purify=True)
    # The source wire order from low to high is B,A,C,D,E_F.
    # This reduction traces only E_F and gives the matrix chart A,B,C,D.
    density = reduced(signed(spec), [3, 2, 0, 1], 5)
    ket = sp.zeros(8, 1)
    for b, c in product(range(2), repeat=2):
        ket[4*b + 3*c] = (-1)**(b*(c + diary)) * HALF
    require(density == sp.kronecker_product(sp.eye(2) * HALF, ket * ket.H), 'original conditioned four-wire state')
    return density


def replay_product_x(bell):
    x = sp.Matrix([[0, 1], [1, 0]])
    x_read = [HALF * (sp.eye(2) + sign*x) for sign in (1, -1)]
    flags = (sp.eye(4) - bell, bell)
    partner = [sp.kronecker_product(sp.eye(4), HALF * (sp.eye(4) + sign * sp.kronecker_product(x, x)))
               for sign in (1, -1)]
    records = list(product(range(2), range(2), range(2), range(4)))
    raw_operators = []
    for flag, a, b, cd in records:
        ab = sp.kronecker_product(x_read[a], x_read[b]) * flags[flag]
        raw_operators.append(sp.kronecker_product(ab, ket_projector(4, cd)))
    for flag in range(2):
        block = [op for record, op in zip(records, raw_operators) if record[0] == flag]
        require(gram_sum(block) == sp.kronecker_product(flags[flag], sp.eye(4)), 'preserves the binary POVM')

    target_operators = [op * target for op in raw_operators for target in partner]
    raw_with_setting = [op / sp.sqrt(2) for op in raw_operators]
    target_with_setting = [op / sp.sqrt(2) for op in target_operators]
    for setting in (raw_with_setting, target_with_setting):
        require(gram_sum(setting) == HALF * sp.eye(16), 'fair setting for every input')

    for diary in range(2):
        density = source(diary)
        raw = [sp.trace(op * density * op.H) for op in raw_operators]
        joint = [sp.trace(op * density * op.H) for op in target_operators]
        forgotten = [joint[2*i] + joint[2*i+1] for i in range(len(raw))]
        require(sum(raw) == sum(joint) == 1, 'normalized raw and partner-first laws')
        require(all(p >= 0 for p in raw + joint), 'Born probabilities, including zero cells')
        distances = [abs(p - q) for p, q in zip(raw, forgotten)]
        require([d for d in distances if d] == [sp.Rational(1, 8)] * 4 and
                all(flag == 0 and a != b for (flag, a, b, _), d in zip(records, distances) if d),
                'four differing NO cells with opposite X outcomes')
        require(HALF * sum(distances) == QUARTER, 'TV at either fixed diary input')
        for operators, conditional in [(raw_with_setting, raw), (target_with_setting, joint)]:
            recorded = [sp.trace(op * density * op.H) for op in operators]
            require(recorded == [HALF * p for p in conditional], 'both setting-conditional laws')


def check_causal_bound(bell):
    branches = (bell, sp.eye(4) - bell)
    exterior_input, exterior_output = [], []
    for a in range(2):
        density = ket_projector(4, 2*a)
        output = sum((p * density * p for p in branches), sp.zeros(4))
        exterior_input.append(reduced(density, [0], 2))
        exterior_output.append(reduced(output, [0], 2))
    require(exterior_input == [sp.diag(1, 0)] * 2, 'same initial exterior state')
    require(exterior_output == [HALF * sp.eye(2), sp.diag(1, 0)], 'distinct required exterior states')
    spectrum = (exterior_output[0] - exterior_output[1]).eigenvals()
    require(spectrum == {-HALF: 1, HALF: 1}, 'half-trace distance between the required states')
    # The trace-norm triangle bound for a common output is half this distance.
    return HALF * HALF * sum(abs(value) * multiplicity for value, multiplicity in spectrum.items())


def main():
    bell = bell_projection()
    check_parity_state_update()
    replay_product_x(bell)
    worst_case = check_causal_bound(bell)
    require(worst_case == QUARTER, 'worst-case exterior-only error lower bound')
    print(json.dumps(dict(status='PASS', raw_cells=64, partner_joint_cells=128, total_variation='1/4',
                          equal_parity_effects_distinct_state_updates=True,
                          passive_error_sum_lower_bound='1/4', independent_fair_setting=True,
                          causal_half_trace_lower_bound=str(worst_case)), sort_keys=True))


if __name__ == '__main__':
    main()
