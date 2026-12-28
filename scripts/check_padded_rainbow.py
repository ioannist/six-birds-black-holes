#!/usr/bin/env python3
"""Exact tensor-product calculation for every b >= 2 in the padded rainbow family.

Work in the factor order (B_i,A_i) for each pair and (Ref,D) for the diary.
Disjoint local gates act on their displayed factor. Tensor products multiply
purities and traces, so identical factors can be counted with symbolic
nonnegative integer multiplicities without allocating an exponentially large state.
"""
import json

import sympy as sp

from check_rainbow_independence import bell_overlap, cx, hadamard, partial, purity, zero


def local_spectra():
    blank = zero(4)
    blank[0][0] = 1
    pair = cx(hadamard(blank, 0), 0, 1)
    assert bell_overlap(pair) == 1
    pair_purities = tuple(purity(partial(pair, indices)) for indices in ([], [0], [0, 1]))
    assert pair_purities == (1, sp.Rational(1, 2), 1)
    # Check that every positive eigenvalue is equal in each reduction.
    for indices, p in zip(([], [0], [0, 1]), pair_purities):
        m = sp.Matrix(partial(pair, indices))
        assert m * m == p * m
    joint_diary = hadamard(pair, 1)
    assert hadamard(joint_diary, 1) == pair
    ref = partial(joint_diary, [0])
    assert sp.Matrix(ref) == sp.eye(2) / 2
    diary_purities = []
    for d in (0, 1):
        rho = zero(2)
        rho[d][d] = 1
        rotated = hadamard(rho, 0)
        assert hadamard(rotated, 0) == rho
        diary_purities.append(purity(rotated))
    assert diary_purities == [1, 1]
    quantum_diary = sp.Matrix(partial(joint_diary, [1]))
    assert quantum_diary == sp.eye(2) / 2
    return sp.Rational(pair_purities[1]), (sp.Rational(diary_purities[0]), purity(quantum_diary.tolist()))


def supported_rows(split_purity, diary_purities):
    # Before D, t pairs are split and b-t untouched. After D, k pairs
    # are complete, r=b-k split, and D is on the radiation side.
    t, slack, k, r = sp.symbols('t slack k r', integer=True, nonnegative=True)
    for m, diary_purity in enumerate(diary_purities):
        assert diary_purity == sp.Rational(1, 2)**m
        # The local spectra are flat. Global entropy (in bits) is the
        # log2 of their support rank. Clock zero also has rank one.
        for b, clock, split_count, d_purity, exponent in (
            (t + slack, t, t, 1, t),
            (k + r, k + r + 1 + k, r, diary_purity, r + m),
        ):
            n = 2*b + 1
            assert sp.simplify(split_purity**split_count * d_purity * 2**exponent) == 1
            assert sp.simplify(sp.Min(clock, n-clock+m) - exponent) == 0
        # Nonterminal transitions: next B, D itself, and next A.
        # These parameterizations cover the three ranges exhaustively.
        for b, clock, successor in (
            (t+1+slack, t, t+1),
            (t, t, t+m),
            (k+r+1, 2*k+r+2, r+m),
        ):
            assert sp.simplify(sp.Min(2*b+1, clock+1, 2*b+1-(clock+1)+m)-successor) == 0
        # The kernel and the schedule both keep the terminal reading.
        assert diary_purity == 2**(-sp.Integer(m))


def diamond_witness():
    # Input on the two full copies: blank projector tensor maximally mixed.
    # A finite right average of the Haar integrand over all wirewise bit
    # flips preserves the Haar average. On one wire the average below
    # replaces the first-copy blank by I/2. Their product is I/d, fixed
    # by every unitary. The second-copy I/d is fixed throughout.
    X = sp.Matrix([[0, 1], [1, 0]])
    blank = sp.diag(1, 0)
    assert (blank + X * blank * X.H) / 2 == sp.eye(2) / 2
    # Test the first copy with the projector onto the literal word's
    # blank output. This factorizes into b Bell projectors and H|0><0|H.
    pair_blank = zero(4)
    pair_blank[0][0] = 1
    pair = sp.Matrix(cx(hadamard(pair_blank, 0), 0, 1))
    diary = sp.Matrix(hadamard(blank.tolist(), 0))
    for proj in (pair, diary):
        assert proj == proj.H and proj * proj == proj and proj.trace() == 1
    b = sp.symbols('b', integer=True, positive=True)
    d = 2**(2*b+1)
    point_yes = (pair * pair).trace()**b * (diary * diary).trace()
    haar_yes = (pair / 4).trace()**b * (diary / 2).trace()
    assert sp.simplify(haar_yes - 1/d) == 0 and point_yes == 1
    # The projector has operator norm one; trace duality bounds the
    # trace norm below by this acceptance gap on our trace-one input.
    margin = point_yes - haar_yes - 1/(4*d)
    assert margin.subs(b, 2) > 0
    assert sp.factor(margin.subs(b, b+1) - margin).is_positive


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('exact tensor checks require assertions')
    supported_rows(*local_spectra())
    diamond_witness()
    print(json.dumps(dict(status='PASS', scope='all b >= 2', bell_probability='1',
                          classical_shift=0, quantum_shift=1, diary_wire_count=1,
                          diamond_lower_bound='1 - 1/2^(2b+1)')))
