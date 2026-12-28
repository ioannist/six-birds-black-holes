#!/usr/bin/env python3
"""Exhaustive auxiliary GF(2) check for the m=1,k=0 ordering calculation.

Enumerates every Lagrangian by its unique reduced row-echelon basis and every
nonzero dual mark. Compares the full stopping-time histogram with a separate
rank/mark transition calculation, and tests local counts and history-conditioned
rank transitions. This is exact finite geometry, not a Lean proof or a return
from the original circuit ensemble. That physical return remains separate.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import argparse
import hashlib
import json
from math import prod
from pathlib import Path


def pairing(a, b, n):
    mask = (1 << n) - 1
    return (((a & mask) & (b >> n)) ^ ((a >> n) & (b & mask))).bit_count() % 2


def isotropic_bases(n, dimension):
    """All subspaces exactly once: least-set-bit pivots, free columns to right."""
    for pivots in combinations(range(2 * n), dimension):
        slots = [(i, j) for i, p in enumerate(pivots)
                 for j in range(p + 1, 2 * n) if j not in pivots]
        for assignment in range(1 << len(slots)):
            rows = [1 << p for p in pivots]
            for bit, (i, j) in enumerate(slots):
                if assignment & (1 << bit):
                    rows[i] |= 1 << j
            if all(pairing(rows[i], rows[j], n) == 0
                   for i in range(dimension) for j in range(i)):
                yield tuple(rows)


def elements_with_coefficients(rows):
    elements = [(0, 0)]
    for i, row in enumerate(rows):
        elements += [(v ^ row, coefficient | (1 << i))
                     for v, coefficient in elements]
    return elements


def isotropic_count(n, dimension):
    if dimension < 0 or dimension > n:
        return 0
    value = prod(Fraction(4 ** (n - i) - 1, 2 ** (dimension - i) - 1)
                 for i in range(dimension))
    assert value.denominator == 1
    return int(value)


def lagrangian_count(n):
    return prod(2 ** j + 1 for j in range(1, n + 1))


def symplectic_count(n):
    return 2 ** (n * n) * prod(4 ** j - 1 for j in range(1, n + 1))


def cut_probability(n, c, d):
    r = 2 * c - n + d
    e = n - c - d
    if not (0 <= d <= n - c and 0 <= r <= c and e >= 0):
        return Fraction(0)
    return Fraction(isotropic_count(c, r) * isotropic_count(n - c, d)
                    * symplectic_count(e), lagrangian_count(n))


def transitions(h, d):
    assert 0 <= d <= h and h > 0
    denominator = 4 ** d * (4 ** h - 1)
    return (Fraction(4 ** h - 4 ** d, denominator),
            Fraction(3 * 4 ** h * (2 ** d - 1), denominator),
            Fraction(4 ** h * (2 ** d - 1) * (2 ** d - 2), denominator))


def flagged_chain(n):
    """Separate exact recurrence retaining BOTH first-hit times on one path."""
    current = {(n, None, 0 if n <= 1 else None): Fraction(1)}
    for c in range(n):
        following = defaultdict(Fraction)
        for (d, recovery, saturation), mass in current.items():
            r = 2 * c - n + d
            for decrement, probability in enumerate(transitions(n - c, d)):
                if probability == 0:
                    continue
                next_d = d - decrement
                next_r = 2 * (c + 1) - n + next_d
                next_saturation = saturation
                if saturation is None and next_d <= 1:
                    next_saturation = c + 1
                if recovery is not None:
                    following[next_d, recovery, next_saturation] += mass * probability
                else:
                    survival = Fraction(2 ** (n - next_r) - 1,
                                        2 ** (n - r) - 1)
                    following[next_d, None, next_saturation] += mass * probability * survival
                    following[next_d, c + 1, next_saturation] += mass * probability * (1 - survival)
        current = {state: mass for state, mass in following.items() if mass}
        assert sum(current.values()) == 1
    joint = defaultdict(Fraction)
    for (d, recovery, saturation), mass in current.items():
        assert d == 0 and recovery is not None and saturation is not None
        joint[recovery, saturation] += mass
    return dict(joint)


def strict_order_formula(n):
    result = Fraction(0)
    for c in range(n):
        h = n - c
        for d in (2, 3):
            marginal = cut_probability(n, c, d)
            if not marginal:
                continue
            r = 2 * c - n + d
            recovery = Fraction(2 ** n - 2 ** (n - r), 2 ** n - 1)
            p0, _, p2 = transitions(h, d)
            crossing = 1 - p0 if d == 2 else p2
            result += marginal * crossing * recovery
    return result


def exhaustive_check(n):
    joint = Counter()
    cut_counts = Counter()
    histories = defaultdict(Counter)
    subspace_counts = []
    total_marks = 2 ** n - 1
    lagrangians = 0
    for dimension in range(n):
        count = sum(1 for _ in isotropic_bases(n, dimension))
        assert count == isotropic_count(n, dimension), (n, dimension, count)
        subspace_counts.append(count)
    for rows in isotropic_bases(n, n):
        lagrangians += 1
        elements = elements_with_coefficients(rows)
        assert len({v for v, _ in elements}) == 2 ** n
        radiation_coefficients = []
        ranks = []
        deficits = []
        for c in range(n + 1):
            low = (1 << c) - 1
            radiation_mask = low | (low << n)
            hole_mask = ((1 << (2 * n)) - 1) ^ radiation_mask
            local = [coefficient for v, coefficient in elements if v & hole_mask == 0]
            hole_local = [v for v, _ in elements if v & radiation_mask == 0]
            r = len(local).bit_length() - 1
            d = len(hole_local).bit_length() - 1
            assert len(local) == 2 ** r and len(hole_local) == 2 ** d
            assert d == n - 2 * c + r
            radiation_coefficients.append(local)
            ranks.append(r)
            deficits.append(d)
            cut_counts[c, d] += 1
        saturation = next(c for c, d in enumerate(deficits) if d <= 1)
        assert all(deficits[c] >= deficits[c + 1] for c in range(n))
        for c in range(n):
            histories[c, tuple(deficits[:c + 1])][deficits[c + 1]] += 1
        recovered_at = [0] * (n + 1)
        for mark in range(1, total_marks + 1):
            first = None
            for c, local in enumerate(radiation_coefficients):
                recovered = any((mark & coefficient).bit_count() % 2 for coefficient in local)
                recovered_at[c] += recovered
                if recovered and first is None:
                    first = c
            assert first is not None
            joint[first, saturation] += 1
        for c, r in enumerate(ranks):
            assert recovered_at[c] == 2 ** n - 2 ** (n - r)
    subspace_counts.append(lagrangians)
    assert lagrangians == lagrangian_count(n) == isotropic_count(n, n)
    for c in range(n + 1):
        assert sum(cut_probability(n, c, d) for d in range(n - c + 1)) == 1
        for d in range(n - c + 1):
            assert Fraction(cut_counts[c, d], lagrangians) == cut_probability(n, c, d)
    for (c, history), next_counts in histories.items():
        total = sum(next_counts.values())
        d = history[-1]
        for decrement, probability in enumerate(transitions(n - c, d)):
            assert Fraction(next_counts[d - decrement], total) == probability, (n, c, history)
    denominator = lagrangians * total_marks
    exact_joint = {key: Fraction(count, denominator) for key, count in joint.items()}
    assert sum(joint.values()) == denominator
    assert exact_joint == flagged_chain(n)
    strict = sum((mass for (recovery, saturation), mass in exact_joint.items()
                  if recovery < saturation), Fraction(0))
    assert strict == strict_order_formula(n)
    return dict(n=n, isotropic_subspace_counts=subspace_counts,
                lagrangians=lagrangians, marked_geometries=denominator,
                conditioned_rank_histories=len(histories),
                joint_counts=[dict(recovery=key[0], saturation=key[1], count=count)
                              for key, count in sorted(joint.items())],
                strict_order_probability=str(strict))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=4, choices=range(1, 5))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    report = dict(scope='auxiliary exact GF(2) geometry; original circuit-law return separate',
                  arithmetic='integers and fractions.Fraction; exhaustive, no sampling',
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  cases=[exhaustive_check(n) for n in range(1, args.max_n + 1)])
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    for case in report['cases']:
        print(f"N={case['n']}: {case['marked_geometries']} marked geometries; "
              f"Pr[recovery<saturation]={case['strict_order_probability']}; all checks passed")


if __name__ == '__main__':
    main()
