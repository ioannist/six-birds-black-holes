#!/usr/bin/env python3
"""Exact Born kernels, one interval seed, and operational history controls."""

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


def intervals(masses):
    assert all(p >= 0 for p in masses) and sum(masses) == 1
    result = []
    lower = F(0)
    for p in masses:
        result.append((lower, lower+p))
        lower += p
    return result


def sample(masses, seed):
    assert 0 <= seed < 1
    return next(i for i, (a, b) in enumerate(intervals(masses)) if a <= seed < b)


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bell = {True: yes, False: add(identity, scale(yes, -1))}
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    target = {t: scale(add(identity, scale(xx, (-1)**t)), F(1, 2)) for t in range(2)}
    az = [{(j, j): F(1) for j in range(16) if (j >> 1) & 1 == r} for r in range(2)]
    bz = [{(j, j): F(1) for j in range(16) if j & 1 == r} for r in range(2)]
    xa = {(j ^ 2, j): F(1) for j in range(16)}
    xb = {(j ^ 1, j): F(1) for j in range(16)}
    xa_p = [scale(add(identity, scale(xa, (-1)**x)), F(1, 2)) for x in range(2)]
    xb_p = [scale(add(identity, scale(xb, (-1)**x)), F(1, 2)) for x in range(2)]
    observers = {
        'binary': bell,
        'B_Z_before_binary': {(r, b): mul(p, bz[r]) for r in range(2) for b, p in bell.items()},
        'A_Z_before_binary': {(r, b): mul(p, az[r]) for r in range(2) for b, p in bell.items()},
        'B_Z_after_binary': {(r, b): mul(bz[r], p) for r in range(2) for b, p in bell.items()},
        'X_B_after_binary': {b: mul(xb, p) for b, p in bell.items()},
        'binary_then_AB_X': {(b, x, y): mul(mul(xa_p[x], xb_p[y]), p)
                             for b, p in bell.items() for x, y in product(range(2), repeat=2)},
    }
    z_ops = {z: {(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)}
    hh = {(4*u+ab, 4*v+ab): F((-1)**((u & v).bit_count()), 2)
          for u, v, ab in product(range(4), repeat=3)}
    contexts = {'Z': z_ops, 'native_HH_Z': {z: mul(p, hh) for z, p in z_ops.items()},
                'partner': target}
    sources = {d: original(d)[1] for d in range(2)}
    tags = list(product((False, True), range(2)))
    weights = {(b, t): F(1, 8) if b else F(3, 8) for b, t in tags}
    densities = {}
    for b, t in tags:
        states = [branch(bell[b], branch(target[t], sources[d])) for d in range(2)]
        assert states[0] == states[1]
        assert trace(states[0]) == weights[b, t]
        densities[b, t] = scale(states[0], 1/weights[b, t])
        assert trace(densities[b, t]) == 1
    rows = []
    success_branches = 0
    separate_joint_cases = 0
    actual_born_returns = 0
    for n_name, n_ops in observers.items():
        assert add(*[mul(adjoint(k), k) for k in n_ops.values()]) == identity
        for e_name, e_ops in contexts.items():
            assert add(*[mul(adjoint(k), k) for k in e_ops.values()]) == identity
            records = list(product(n_ops, e_ops))
            binary_support, partner_support, pair_support = {}, {}, {}
            pair_matrices = {}
            for d in range(2):
                rho = sources[d]
                for a, y in records:
                    k, e = n_ops[a], e_ops[y]
                    for b in (False, True):
                        if d == 0 and trace(branch(e, branch(k, branch(bell[b], rho)))):
                            binary_support.setdefault((a, y), set()).add(b)
                    for t in range(2):
                        if trace(branch(e, branch(k, branch(target[t], rho)))):
                            partner_support.setdefault((a, y), set()).add(t)
                    for b, t in tags:
                        state = branch(e, branch(k, branch(bell[b], branch(target[t], rho))))
                        pair_matrices[d, b, t, a, y] = state
                        if trace(state):
                            pair_support.setdefault((a, y), set()).add((b, t))
                        conditional = trace(branch(e, branch(k, densities[b, t])))
                        assert trace(state) == weights[b, t]*conditional
                        actual_born_returns += 1
            separate = all(len(s) == 1 for s in binary_support.values()) and all(
                len(s) == 1 for s in partner_support.values())
            paired = all(len(s) == 1 for s in pair_support.values())
            assert separate == paired
            separate_joint_cases += 1
            if separate:
                bit = {a: trace(branch(k, yes)) > 0 for a, k in n_ops.items()}
                beta = {r: next(iter(ts)) for r, ts in partner_support.items()}
                for d, a, y, (b, t) in product(range(2), n_ops, e_ops, tags):
                    raw = branch(e_ops[y], branch(n_ops[a], sources[d]))
                    expected = raw if (b, t) == (bit[a], beta.get((a, y), 0)) else {}
                    assert pair_matrices[d, b, t, a, y] == expected
                    success_branches += 1
            for b, t in tags:
                masses = [trace(branch(e_ops[y], branch(n_ops[a], densities[b, t])))
                          for a, y in records]
                assert sum(masses) == 1
                rows.append((n_name, e_name, (b, t), records, masses))
    # One fixed seed domain is used by EVERY row. These finite probe points
    # verify endpoints and cells; probabilities are interval lengths, not
    # frequencies of a finite uniform sample.
    extra_rows = [[F(0), F(0), F(1), F(0)], [F(1, 3), F(0), F(2, 3), F(0)],
                  [F(1, 1000003), F(0), F(1000002, 1000003)]]
    all_rows = [row[-1] for row in rows] + extra_rows
    seeds = {F(0)}
    for masses in all_rows:
        for i, (a, b) in enumerate(intervals(masses)):
            assert b-a == masses[i]
            if b > a:
                seeds.update((a, (a+b)/2))
                assert sample(masses, a) == i
            elif a < 1:
                assert sample(masses, a) != i
    selected = 0
    for masses in all_rows:
        for u in seeds:
            assert masses[sample(masses, u)] > 0
            selected += 1
    # A source-false alpha may differ on a record occurring only on source
    # true. The all-input local bit survives; that SAME alpha is not certified
    # for both sources by a one-source premise.
    n_ops = observers['binary_then_AB_X']
    exceptional = ((False, 0, 1), 0)
    for b, a, y in product((False, True), n_ops, z_ops):
        alpha = True if (a, y) == exceptional else a[0]
        if b != alpha:
            assert trace(branch(z_ops[y], branch(n_ops[a], branch(bell[b], sources[0])))) == 0
    a, y = exceptional
    false_mass = trace(branch(z_ops[y], branch(n_ops[a], sources[0])))
    true_mass = trace(branch(z_ops[y], branch(n_ops[a], sources[1])))
    forgotten = sum(trace(branch(z_ops[y], branch(n_ops[a], branch(p, sources[0]))))
                    for p in target.values())
    assert (false_mass, true_mass, forgotten) == (F(0), F(1, 4), F(1, 8))
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction',
        'original_sources': 2, 'actual_normalized_tag_densities': len(densities),
        'separate_joint_recognition_cases': separate_joint_cases,
        'actual_Born_probability_returns': actual_born_returns,
        'successful_original_full_branch_returns': success_branches,
        'actual_conditional_Born_kernel_rows': len(rows),
        'pointwise_sampler_probe_checks': selected,
        'zero_mass_and_shared_endpoint_rows': len(extra_rows),
        'same_alpha_one_source_does_not_certify_other_source': True,
        'source_false_exceptional_raw_mass': str(false_mass),
        'source_true_exceptional_raw_mass': str(true_mass),
        'source_false_target_forgotten_mass': str(forgotten),
        'scope': 'exact finite diagnostics of actual universal tagged history; original uninserted failed-context laws and all-time J_D coverage are not asserted',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
