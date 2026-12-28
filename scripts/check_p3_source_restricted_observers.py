#!/usr/bin/env python3
"""Exact source-faithful binary observation outside the all-input POVM class.

Measure formation A first, retaining f, then the actual binary Bell test. A
is maximally mixed on the physical source; forgetting f returns the entire
declared physical instrument, but its fine YES outcome reveals the partner.
The NO support calculation supplies a different route to joint exclusion.
"""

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
transpose = lambda a: {(j, i): v for (i, j), v in a.items()}


def partial_trace_ab(matrix):
    return {
        (i, j): value
        for i in range(2) for j in range(2)
        if (value := sum((matrix.get((2*a+i, 2*a+j), F(0)) for a in range(4)), F(0)))
    }


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    flags = {True: yes, False: add(identity, scale(yes, -1))}
    formation = [{(j, j): F(1) for j in range(16) if (j >> 1) & 1 == f} for f in (0, 1)]
    ops = {(b, f): mul(p, formation[f]) for b, p in flags.items() for f in (0, 1)}
    assert add(*[mul(transpose(k), k) for k in ops.values()]) == identity
    grouped_yes_effect = add(*[mul(transpose(k), k) for a, k in ops.items() if a[0]])
    assert grouped_yes_effect != yes  # Source correctness is strictly different.
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    targets = [scale(add(identity, scale(xx, (-1) ** t)), F(1, 2)) for t in (0, 1)]
    purified_returns = []
    split_count = 0
    for d in (0, 1):
        full, rho = original(d)
        for b, p in flags.items():
            assert add(*[branch(ops[b, f], rho) for f in (0, 1)]) == branch(p, rho)
            for target in targets:
                rt = branch(target, rho)
                assert add(*[branch(ops[b, f], rt) for f in (0, 1)]) == branch(p, rt)
            p_full = {(i+16*r, j+16*r): v for (i, j), v in p.items() for r in (0, 1)}
            fine_full = [{(i+16*r, j+16*r): v for (i, j), v in ops[b, f].items()
                          for r in (0, 1)} for f in (0, 1)]
            purified_returns.append(add(*[branch(k, full) for k in fine_full]) == branch(p_full, full))
        for f, t in product(range(2), repeat=2):
            for z in (0, 3):
                pz = {(j, j): F(1) for j in range(16) if j // 4 == z}
                rt = branch(targets[t], rho)
                yes_mass = trace(branch(mul(pz, ops[True, f]), rt))
                assert yes_mass == (F(1, 16) if f == t else 0)
                no_mass = trace(branch(mul(pz, ops[False, f]), rt))
                assert no_mass == (F(1, 16) if f == t else F(1, 8))
        # The SAME entire NO/f/z record remains possible for opposite targets.
        for f, z in product(range(2), (0, 3)):
            pz = {(j, j): F(1) for j in range(16) if j // 4 == z}
            assert all(trace(branch(mul(pz, ops[False, f]), branch(p, rho))) > 0 for p in targets)
            split_count += 1
    assert not all(purified_returns)  # No E_F-preserving instrument claim.

    early_x = []
    for r, s in product(range(2), repeat=2):
        pc = scale(add(identity, scale({(j ^ 4, j): F(1) for j in range(16)}, (-1) ** r)), F(1, 2))
        pd = scale(add(identity, scale({(j ^ 8, j): F(1) for j in range(16)}, (-1) ** s)), F(1, 2))
        early_x.append(mul(pc, pd))
    early_z = [{(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)]
    domination_cells = 0
    for d in (0, 1):
        _, rho = original(d)
        for f in (0, 1):
            kappa = trace(branch(ops[False, f], rho))
            assert kappa == F(3, 8)
            for target in targets:
                rt = branch(target, rho)
                for ext in (early_z, early_x, [identity]):
                    for e in ext:
                        p_ext = trace(branch(e, rt))
                        p_joint = trace(branch(mul(e, ops[False, f]), rt))
                        assert p_joint >= 2 * kappa * p_ext / 3
                        domination_cells += 1

    # A different formation basis is also physically source-faithful. Its
    # fine raw record law need not survive inserting the partner test first.
    xa = {(j ^ 2, j): F(1) for j in range(16)}
    formation_x = [scale(add(identity, scale(xa, (-1) ** f)), F(1, 2)) for f in (0, 1)]
    x_ops = {(b, f): mul(p, formation_x[f]) for b, p in flags.items() for f in (0, 1)}
    assert add(*[mul(transpose(k), k) for k in x_ops.values()]) == identity
    for d in (0, 1):
        _, rho = original(d)
        for b, p in flags.items():
            assert add(*[branch(x_ops[b, f], rho) for f in (0, 1)]) == branch(p, rho)
    _, rho0 = original(0)
    x_record = mul(early_z[0], x_ops[True, 0])
    assert trace(branch(x_record, rho0)) == F(1, 8)
    assert sum((trace(branch(x_record, branch(p, rho0))) for p in targets), F(0)) == F(1, 16)

    # Rational three-qubit NO support. ABC is indexed as 4*a+2*b+c.
    q_ab = {(i, j): F(1, 2) for i in (0, 3) for j in (0, 3)}
    f_ab = add({(i, i): F(1) for i in range(4)}, scale(q_ab, -1))
    f_abc = {(2*i+c, 2*j+c): v for (i, j), v in f_ab.items() for c in (0, 1)}
    embedding = {(4*a+2*b+b, a): F(1) for a, b in product(range(2), repeat=2)}
    v0 = mul(f_abc, embedding)
    assert mul(transpose(v0), v0) == {(i, i): F(3, 2) for i in range(2)}
    support = scale(mul(v0, transpose(v0)), F(2, 3))
    assert mul(support, support) == support
    no_source = scale(mul(v0, transpose(v0)), F(1, 4))
    assert trace(no_source) == F(3, 4)
    linear_cells = 0
    for i, j in product(range(2), repeat=2):
        m = {(i, j): F(1)}
        tau = mul(mul(v0, m), transpose(v0))
        expected = add({(k, k): F(i == j) for k in range(2)}, scale(m, -F(1, 2)))
        assert partial_trace_ab(tau) == {ij: v for ij, v in expected.items() if v}
        assert trace(tau) == F(3, 2) * trace(m)
        r_lift = {(2*a+i, 2*a+j): F(1) for a in range(4)}
        assert mul(mul(transpose(v0), r_lift), v0) == expected
        linear_cells += 1
    # The PSD gap has an exact congruence formula, also valid over complex scalars.
    spin = {(0, 1): F(1), (1, 0): F(-1)}
    for i, j in product(range(2), repeat=2):
        m = {(i, j): F(1)}
        lhs = mul(mul(spin, transpose(m)), transpose(spin))
        rhs = add({(k, k): trace(m) for k in range(2)}, scale(m, -1))
        assert lhs == rhs
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction', 'original_sources': 2,
        'local_complete_refinement_outcomes': len(ops),
        'full_physical_coarse_instrument_return': True,
        'all_input_binary_POVM_correctness': False,
        'YES_refinement_reveals_partner': True,
        'NO_same_entire_record_split_witnesses': split_count,
        'NO_support_rank': 2, 'NO_source_probability': '3/4',
        'NO_complex_linear_marginal_basis_cells': linear_cells,
        'NO_marginal_lower_coefficient': 'trace(tau)/3',
        'actual_probability_domination_cells': domination_cells,
        'formation_X_source_coarse_return': True,
        'formation_X_raw_original_probability': '1/8',
        'formation_X_raw_target_forgotten_probability': '1/16',
        'purified_E_F_coarse_return': all(purified_returns),
        'scope': 'source-restricted physical instrument return; general PSD domination requires its mathematical proof; no full J_D or all-time claim',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
