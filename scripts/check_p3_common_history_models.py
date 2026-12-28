#!/usr/bin/env python3
"""Exact finite P3.F37 common-history fixture; no claim about all J_D codes.

Uses the existing independent Fraction source reconstruction, not a producer.
The two complete instruments have genuine nonuniform Born noise and retain
full Bell/Z labels. Lean supplies the general theorem; this checks its physical
return on both original formation-averaged sources and detects bad couplings.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import runpy


ROOT = Path(__file__).resolve().parents[1]
arithmetic = runpy.run_path(str(ROOT / 'review/exploration/P56_PARTNER_AUDIT.py'))
mul, branch, trace, scale, add, base, original = (
    arithmetic[name]
    for name in ('mul', 'branch', 'trace', 'scale', 'add', 'rankone_base', 'original')
)
BASES = tuple(product(range(4), repeat=2))
IDENTITY = {(j, j): F(1) for j in range(16)}
PROJECTORS = {s: base(*s) for s in BASES}


def push(law, readout):
    result = defaultdict(F)
    for h, mass in law.items():
        result[readout(h)] += mass
    return {h: mass for h, mass in result.items() if mass}


def coefficients(index, s):
    b, z = s
    if index == 0:
        return (F(3, 5), F(4, 5)) if (b + z) % 2 else (F(4, 5), F(3, 5))
    return (F(1), F(0), F(0)) if b == 0 else (F(1, 3), F(2, 3), F(2, 3))


def instrument(index):
    return {
        (s, r): scale(PROJECTORS[s], c)
        for s in BASES
        for r, c in enumerate(coefficients(index, s))
    }


def outcome_law(ops, rho):
    return {a: trace(branch(k, rho)) for a, k in ops.items()}


def check_return(law, instruments):
    assert sum(law.values()) == 1
    assert all(mass >= 0 for mass in law.values())
    for d in (0, 1):
        _, rho = original(d)
        xx = {(j ^ 12, j): F(1) for j in range(16)}
        targets = [scale(add(IDENTITY, scale(xx, (-1) ** t)), F(1, 2)) for t in (0, 1)]
        for i, ops in enumerate(instruments):
            expected_source = {
                (a[0], a): p for a, p in outcome_law(ops, rho).items() if p
            }
            assert push(law, lambda h: ((h[1], h[2]), h[3][i])) == expected_source
            expected_target = {}
            for t, target in enumerate(targets):
                for a, p in outcome_law(ops, branch(target, rho)).items():
                    if p:
                        expected_target[(t, a[0], a)] = p
            assert push(law, lambda h: (h[0], (h[1], h[2]), h[3][i])) == expected_target
    # The entire two-instrument noise vector is held fixed in each split.
    for (t, b, z, noise), mass in law.items():
        if mass:
            assert law[(1 - t, b, z, noise)] == mass


def main():
    instruments = [instrument(i) for i in (0, 1)]
    kernels = []
    for ops in instruments:
        grams = [mul({(j, i): v for (i, j), v in k.items()}, k) for k in ops.values()]
        assert add(*grams) == IDENTITY
        kernels.append({s: outcome_law(ops, PROJECTORS[s]) for s in BASES})
    law = {}
    for t, b, u in product(range(2), range(4), range(2)):
        s = b, 3 * u
        for noise in product(*[tuple(ops) for ops in instruments]):
            mass = F(1, 16)
            for i, a in enumerate(noise):
                mass *= kernels[i][s][a]
            if mass:
                law[t, b, 3 * u, noise] = mass
    check_return(law, instruments)

    # Replacing a conditional Born kernel by its source average breaks the
    # Bell/Z/outcome correlations, even while all masses remain normalized.
    averaged = {
        a: sum((kernels[0][s][a] for s in BASES), F(0)) / len(BASES)
        for a in instruments[0]
    }
    broken = {}
    for t, b, u in product(range(2), range(4), range(2)):
        s = b, 3 * u
        for noise in product(*[tuple(ops) for ops in instruments]):
            p = F(1, 16) * averaged[noise[0]] * kernels[1][s][noise[1]]
            if p:
                broken[t, b, 3 * u, noise] = p
    assert sum(broken.values()) == 1
    try:
        check_return(broken, instruments)
    except AssertionError:
        pass
    else:
        raise AssertionError('incorrect unconditional coupling passed')

    report = {
        'status': 'PASS', 'arithmetic': 'stdlib Fraction',
        'original_sources': 2, 'complete_instruments': 2,
        'positive_common_histories': len(law),
        'same_entire_record_split_pairs': len(law) // 2,
        'actual_joint_target_Bell_Z_outcome_marginals': 4,
        'actual_original_Bell_Z_outcome_marginals': 4,
        'normalized_wrong_coupling_rejected': True,
        'scope': 'finite sharp Bell/full-Z refinements; not all J_D, all-time, or simultaneous quantum outputs',
    }
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
