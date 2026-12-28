#!/usr/bin/env python3
"""Exact replay of the four-qubit source and certificates for its flagged Bell port."""

import json

import sympy as sp

from check_coherent_models import reduced, require
from check_history_models import fixed_spec, g, signed
from check_multiwire_program_models import clean, gate_matrix


def bell_projection(phase=0):
    ket = sp.Matrix([1, 0, 0, (-1)**phase])
    return ket * ket.H / 2


def check_stability_certificate(yes_face, target):
    """Verify the operator bound on a branch for every positive Young parameter."""
    no_face = sp.eye(8) - yes_face
    diagonal = yes_face / 4 + 3 * no_face / 4
    supported_no = 4 * no_face * target * no_face / 3
    no_gap = no_face - supported_no
    require(yes_face * target * yes_face == yes_face / 4, 'YES-face compression')
    require(no_gap == no_gap.H == no_gap**2, 'positive NO-face gap')

    root_three = sp.sqrt(3)
    cross = 4 * yes_face * target * no_face / root_three
    u = sp.symbols('u', positive=True)
    factor = u * yes_face - cross.H / u
    # D + sqrt(3)/4 (u² Q + u⁻² R) - P is a sum of two positive matrices.
    upper = diagonal + root_three * (u**2 * yes_face + no_face / u**2) / 4
    gap = (sp.Rational(3, 4) + root_three / (4 * u**2)) * no_gap + root_three * factor * factor.H / 4
    require(clean(upper - target - gap) == sp.zeros(8), 'parametric positive gap for full flagged stability')

    # Use u²=t on YES and u²=1/t on NO. The sum of the correction weights is
    # t(1-l)+l/t for wrong-face mass l. The wrong-face effect has ideal
    # expectation zero, so l <= epsilon by the trace-distance effect bound.
    # D = I/4 + R/2 is a lifted AB effect with ideal expectation 5/8. Its
    # expectation increases by at most epsilon/2. For epsilon>0 take
    # t=sqrt(epsilon); the difference from 2*sqrt(epsilon) is the sum of
    # sqrt(epsilon)*l and (epsilon-l)/sqrt(epsilon), both nonnegative.
    # At epsilon=0 the bound follows by letting t tend to zero. Testing the
    # target projection itself gives the corresponding trace-distance floor.
    before = sp.trace(yes_face * diagonal) / 8 + sp.trace(no_face * diagonal) / 8
    require(before == sp.Rational(5, 8), 'ideal full flagged diagonal contribution')
    epsilon = sp.symbols('epsilon', positive=True)
    leaked = sp.symbols('leaked', nonnegative=True)
    t = sp.sqrt(epsilon)
    require(sp.simplify(2*t - (t*(1-leaked) + leaked/t) - (t*leaked + (epsilon-leaked)/t)) == 0,
            'wrong-face correction for both flags')


def check_port():
    # The physical wire order is B,A,C,D,E_F, with low-order B. In the reduced
    # three-qubit matrix the tensor factors are ordered A,B,C. E_F is idle
    # through the preparation and decoder, and traced only after decoding.
    source_word = [g('h', 0), g('cx', 0, 2), g('h', 2), g('cx', 2, 3)]
    decoder = gate_matrix(5, g('h', 2)) * gate_matrix(5, g('cx', 2, 3))
    require(clean(decoder.H * decoder) == sp.eye(32), 'one unitary decoder for both inputs')
    bare = bell_projection()
    yes_face = sp.kronecker_product(bare, sp.eye(2))
    no_face = sp.eye(8) - yes_face
    require(yes_face == yes_face.H == yes_face**2 and no_face == no_face.H == no_face**2,
            'complete bare projective Bell instrument')
    quarter = sp.Rational(1, 4)
    optimum = sp.Rational(5, 8)
    for phase in (0, 1):
        spec = fixed_spec('original_flagged_bell_port', 4, 1, 1, source_word,
                          [2, 3, 0, 1], phase, purify=True)
        decoded = clean(decoder * signed(spec) * decoder.H)
        require(reduced(decoded, [3], 5) == sp.diag(1, 0), 'decoder returns unused wire D to zero')
        abc = reduced(decoded, [2, 0, 1], 5)
        bell_target = bell_projection(phase)
        target = sp.kronecker_product(sp.eye(2), bell_target)
        require(target == target.H == target**2 and abc == target / 2, 'decoded state on the original input')
        check_stability_certificate(yes_face, target)

        yes, no = yes_face * abc * yes_face, no_face * abc * no_face
        require(reduced(yes, [1, 2], 3) == bare * quarter, 'full unnormalized flagged YES marginal')
        require(reduced(no, [1, 2], 3) == (sp.eye(4) - bare) * quarter, 'full unnormalized flagged NO marginal')
        require(sp.trace(yes * target) == sp.Rational(1, 16) and sp.trace(no * target) == sp.Rational(9, 16),
                'YES and NO contributions to the attained Bell overlap')
        bc = reduced(yes + no, [0, 1], 3)
        require(bc == optimum * bell_target + (sp.eye(4) - bell_target) / 8, 'all-trial output spectrum')
        require(sp.trace(bc * bell_target) == optimum, 'attained overlap on each input')
        # The difference from the target is -3/8 on its range and +1/8 on
        # the orthogonal rank-three space, giving half-trace distance 3/8.
        distance = (1 - optimum + (sp.eye(4) - bell_target).trace() / 8) / 2
        require(distance == sp.Rational(3, 8), 'attained half-trace distance on each input')

        independent_yes, independent_no = quarter * abc, (1 - quarter) * abc
        require(sp.trace(independent_yes) == quarter and sp.trace(independent_no) == 1 - quarter,
                'independent flag keeps both masses')
        require(reduced(independent_yes + independent_no, [1, 2], 3) == sp.eye(4) / 4
                and reduced(independent_yes, [1, 2], 3) != bare * quarter,
                'independent flag keeps unflagged AB and changes the YES block')
        require(reduced(independent_yes + independent_no, [0, 1], 3) == bell_target,
                'weaker port attains a pure BC Bell target')
    return {
        'status': 'PASS', 'inputs': 2, 'optimal_overlap': '5/8', 'minimum_half_trace_distance': '3/8',
        'yes_overlap_contribution': '1/16', 'no_overlap_contribution': '9/16',
        'robustness': '5/8 + epsilon + sqrt(3*epsilon)/2', 'weaker_port_overlap': '1',
    }


if __name__ == '__main__':
    print(json.dumps(check_port()))
