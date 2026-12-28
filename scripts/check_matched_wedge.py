#!/usr/bin/env python3
"""Verify the finite/Gram match and an exact enclosure of the fixed-Z=2 neighbourhood."""

from fractions import Fraction
import json
from math import factorial
from pathlib import Path

import sympy as sp

import check_wedge_source as native
from check_synthesis_oracle_core import read_json


ROOT = Path(__file__).resolve().parents[1]
GRAM_RADIUS = Fraction(1, 1024)
COEFFICIENT_RADIUS = Fraction(1, 8192)


def gram_centres(states, rows):
    blocks = [sp.Matrix(states[name]["columns"]) for name in native.NAMES]
    assert all(block.shape == (2, 4) for block in blocks)
    centre = sp.Matrix.hstack(*blocks)
    assert centre[:, [0, 7]] == sp.eye(2)
    assert centre * centre.T == sp.diag(5, 2)

    cuts = {}
    for name, block in zip(native.NAMES, blocks):
        gram = block.T * block
        trace = sp.trace(gram)
        assert trace >= 1
        ab = gram / trace
        a = sp.Matrix(2, 2, lambda i, j: sum(ab[2*i+b, 2*j+b] for b in range(2)))
        path = []
        for system, density in (("A", a), ("AB", ab)):
            stored = sp.Matrix([[sp.Rational(*pair) for pair in line] for line in states[name][system]])
            assert density == stored and sp.trace(density) == 1
            purity = sp.trace(density**2)
            assert density**2 == purity*density and purity in (1, sp.Rational(1, 2))
            path.append(int(purity == sp.Rational(1, 2)))
        assert path == states[name]["entropy_bits"] == rows[name]
        cuts[name] = path
    return cuts


def neighbourhood_bounds():
    delta, radius = GRAM_RADIUS, COEFFICIENT_RADIUS
    # The second positive eigenvalue of the full Gram centre is 2. A
    # Frobenius delta ball in the physical rank-at-most-two carrier retains it.
    assert 2 - delta > 0

    # Every 4x4 principal block has trace-norm perturbation and trace
    # perturbation at most 2*delta. After trace normalization the total
    # error is at most 4*delta/(1-2*delta). Partial trace contracts this
    # Hermitian trace-norm error, so the same enclosure holds at both cuts.
    minimum_trace = 1 - 2*delta
    density_error = 4*delta / minimum_trace
    eigenvalue_error = Fraction(1, 128)
    assert minimum_trace == Fraction(511, 512)
    assert density_error == Fraction(2, 511) < eigenvalue_error

    # Weyl's eigenvalue bound gives at most u error per eigenvalue. For
    # x in [0,1], |(-x log x)'| <= 1-log x, decreasing and integrable at
    # zero. Its largest integral over an interval of length u is the
    # integral from zero to u. Apply it to at most four eigenvalues.
    u = sp.symbols("u", positive=True)
    primitive = u * (2 - sp.log(u))
    assert sp.simplify(sp.diff(primitive, u) - (1 - sp.log(u))) == 0
    assert sp.limit(primitive, u, 0, dir="+") == 0
    error_nats = sp.expand(4*primitive.subs(u, sp.Rational(eigenvalue_error)))
    assert sp.expand_log(error_nats, force=True) == (2 + 7*sp.log(2))/32
    # log 2 >= 1/2 by integrating 1/x on [1,2]. Therefore
    # log(2)/2 - error_nats = (9*log(2)-2)/32 has a positive lower bound.
    assert (9*Fraction(1, 2) - 2)/32 > 0

    # For every coefficient perturbation of norm <radius the Gram change
    # is bounded by (2 sqrt(7) + radius)*radius, using the full centre.
    assert radius < 1 and (7-radius)**2 > 4*7
    assert 7*radius < delta and 7 + 7*radius < 8
    # The 32 independent circular Gaussians give a 64-dimensional ball,
    # whose volume is pi^32*radius^64/32!. The Gaussian density throughout
    # the ball is at least pi^(-32)*exp(-8).
    probability = sp.exp(-8) * sp.Rational(radius**64 / factorial(32))
    assert probability.is_positive
    return density_error, error_nats, probability


def main():
    matched = read_json(ROOT / "certificates/wedge_source_v1.json")
    replica = read_json(ROOT / "certificates/replica_gravity_v2.json")
    native.verify(matched)
    scientific_corruptions = native.rejections(matched)

    # The native verifier checks all flags and proves the zero-flag density
    # match to the same retained Grams. Here the exact centres determine
    # the labels that stay fixed throughout the open neighbourhood.
    catalogue = matched["histories"][0]["selected"]
    rows = {}
    for entry in catalogue:
        zero_flags = {row["clock"]: row["index"] for row in entry["records"] if row["d"] == row["f"] == 0}
        rows[entry["label"]] = [zero_flags[1], zero_flags[2]]
    cuts = gram_centres(replica["states"], rows)
    density_error, error_nats, probability = neighbourhood_bounds()
    joint = [[Fraction(sum(path == [i, j] for path in cuts.values()), len(cuts)) for j in range(4)]
             for i in range(4)]
    row_distances = []
    for row in joint:
        mass = sum(row)
        if mass:
            row_distances.append(sum(abs(value/mass - int(j == 1)) for j, value in enumerate(row))/2)
    assert row_distances == [Fraction(1, 2)]*2
    print(json.dumps(dict(status="PASS", gram_rank=2, fixed_cut_pairs=cuts,
                          normalized_trace_norm_bound=str(density_error), entropy_bound_nats=str(error_nats),
                          original_conditional_probability_lower_bound=str(probability),
                          supported_tv=[str(value) for value in row_distances],
                          scientific_corruptions=scientific_corruptions), sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("exact wedge verification requires Python assertions")
    main()
