#!/usr/bin/env python3
"""Actual binary-FIRST whole-record calibration and completeness control."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import runpy


ROOT = Path(__file__).resolve().parents[1]
helpers = runpy.run_path(str(ROOT / 'review/exploration/P56_PARTNER_AUDIT.py'))
mul, branch, trace, scale, add, base, original = (
    helpers[n] for n in
    ('mul', 'branch', 'trace', 'scale', 'add', 'rankone_base', 'original')
)


def adjoint(matrix):
    return {(j, i): v for (i, j), v in matrix.items()}


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bell = {True: yes, False: add(identity, scale(yes, -1))}
    az = [{(j, j): F(1) for j in range(16) if (j >> 1) & 1 == r} for r in range(2)]
    bz = [{(j, j): F(1) for j in range(16) if j & 1 == r} for r in range(2)]
    xb = {(j ^ 1, j): F(1) for j in range(16)}
    observers = {
        'binary': bell,
        'B_Z_before_binary': {(r, b): mul(p, bz[r]) for r in range(2) for b, p in bell.items()},
        'A_Z_before_binary': {(r, b): mul(p, az[r]) for r in range(2) for b, p in bell.items()},
        'B_Z_after_binary': {(r, b): mul(bz[r], p) for r in range(2) for b, p in bell.items()},
        'X_B_after_binary': {b: mul(xb, p) for b, p in bell.items()},
    }
    z_ops = {z: {(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)}
    hh = {(4*u+ab, 4*v+ab): F((-1)**((u & v).bit_count()), 2)
          for u, v, ab in product(range(4), repeat=3)}
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    target = {t: scale(add(identity, scale(xx, (-1)**t)), F(1, 2)) for t in range(2)}
    contexts = {'full_Z': z_ops, 'native_HH_full_Z': {z: mul(p, hh) for z, p in z_ops.items()},
                'full_partner': target}
    factors = 0
    branch_returns = 0
    classification = {}
    for n_name, n_ops in observers.items():
        assert add(*[mul(adjoint(k), k) for k in n_ops.values()]) == identity
        kappa = {a: trace(branch(k, yes))/4 for a, k in n_ops.items()}
        derived_bit = {a: v > 0 for a, v in kappa.items()}
        sharp = all(add(*[mul(adjoint(k), k) for a, k in n_ops.items()
                         if derived_bit[a] == b]) == p for b, p in bell.items())
        expected = n_name not in ('B_Z_before_binary', 'A_Z_before_binary')
        assert sharp == expected
        for e_name, e_ops in contexts.items():
            assert add(*[mul(adjoint(k), k) for k in e_ops.values()]) == identity
            support = {}
            for d in range(2):
                source_support = {}
                _, rho = original(d)
                for a, k in n_ops.items():
                    for y, e in e_ops.items():
                        raw = branch(e, branch(k, rho))
                        for b, p in bell.items():
                            diagnostic = branch(e, branch(k, branch(p, rho)))
                            probability = trace(diagnostic)
                            if probability:
                                support.setdefault((a, y), set()).add(b)
                                source_support.setdefault((a, y), set()).add(b)
                            if b:
                                assert probability == kappa[a]*trace(branch(e, rho))/4
                                factors += 1
                            if sharp:
                                assert diagnostic == (raw if b == derived_bit[a] else {})
                                branch_returns += 1
                assert all(len(bs) == 1 for bs in source_support.values()) == sharp
            recognized = all(len(bs) == 1 for bs in support.values())
            assert recognized == sharp
            classification[n_name + '/' + e_name] = recognized
    # Nonzero postselection can hide a wrong local Bell effect. Retaining the
    # rejected outcome restores the complete-instrument recognition test.
    extra = {(j, j): F(1) for j in range(16) if j % 4 == 1}
    wide_yes = add(yes, extra)
    wide = {True: wide_yes, False: add(identity, scale(wide_yes, -1))}
    assert add(*[mul(adjoint(k), k) for k in wide.values()]) == identity
    assert wide_yes != yes
    assert mul(adjoint(target[0]), target[0]) != identity
    retained_mass = []
    for d in range(2):
        _, rho = original(d)
        selected = []
        wrong_with_reject = []
        for b, p in bell.items():
            for a, k in wide.items():
                state = branch(k, branch(p, rho))
                accepted = trace(branch(target[0], state))
                selected.append(accepted)
                if b != a:
                    assert accepted == 0
                    wrong_with_reject.append(trace(branch(target[1], state)))
        assert sum(selected) == F(1, 2)
        assert sum(wrong_with_reject) > 0
        retained_mass.append(str(sum(selected)))
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction',
        'original_sources': 2, 'complete_local_observers': 5,
        'complete_exterior_contexts': 3,
        'one_source_calibration_cases': 30,
        'actual_binary_only_YES_factor_cells': factors,
        'recognized_binary_full_physical_branch_returns': branch_returns,
        'whole_record_recognition_equals_derived_sharpness': classification,
        'postselection_wrong_sharpness_hidden': True,
        'postselection_retained_probability': retained_mass,
        'keeping_rejected_outcome_exposes_wrong_tag': True,
        'scope': 'earlier binary-only calibration without partner insertion; finite models of one-source whole-record recognition, not original J_D/history coverage',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
