#!/usr/bin/env python3
"""Exact original-source counterexample to record-law -> quantum-source return.

The complete local detector measures outgoing B in Z, retains r, then performs
the actual binary Bell test and retains b. Correct recorded laws alone permit
r to reveal the early partner. This does not refute F37's conditional logic or
the positive theorems with an explicit quantum-instrument correctness premise.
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


def transpose(matrix):
    return {(j, i): v for (i, j), v in matrix.items()}


def early_marginal(matrix):
    return {
        (i, j): value
        for i, j in product(range(4), repeat=2)
        if (value := sum((matrix.get((4*i+ab, 4*j+ab), F(0))
                          for ab in range(4)), F(0)))
    }


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bell = {True: yes, False: add(identity, scale(yes, -1))}
    outgoing_z = [
        {(j, j): F(1) for j in range(16) if j & 1 == r}
        for r in range(2)
    ]
    ops = {(r, b): mul(p, outgoing_z[r]) for r in range(2) for b, p in bell.items()}
    assert add(*[mul(transpose(k), k) for k in ops.values()]) == identity
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    targets = [scale(add(identity, scale(xx, (-1)**t)), F(1, 2)) for t in range(2)]
    early_z = [{(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)]
    formation = [
        {(j, j): F(1) for j in range(16) if (j >> 1) & 1 == f}
        for f in range(2)
    ]
    law_cells = 0
    marginal_returns = 0
    histories = set()
    for d in range(2):
        _, rho = original(d)
        for (r, b), k in ops.items():
            actual = branch(k, rho)
            target_forgotten = add(*[branch(k, branch(p, rho)) for p in targets])
            # Even the full selective physical output returns for this actual
            # fine experiment; it differs from the declared coarse NO output.
            assert actual == target_forgotten
            assert trace(branch(k, branch(targets[1-r], rho))) == 0
            for t, z in product(range(2), range(4)):
                expected = (F(1, 16) if b else F(3, 16)) if r == t and z in (0, 3) else F(0)
                actual_mass = trace(branch(early_z[z], branch(k, branch(targets[t], rho))))
                assert actual_mass == expected
                if actual_mass:
                    histories.add((t, r, b, z))
                law_cells += 1
        for b, p in bell.items():
            assert trace(add(*[branch(ops[r, b], rho) for r in range(2)])) == (F(1, 4) if b else F(3, 4))
            for t in range(2):
                rt = branch(targets[t], rho)
                # Equality of EARLY matrices earns the declared (T,b,y)
                # record law for every physical early instrument E.
                assert early_marginal(add(*[branch(ops[r, b], rt) for r in range(2)])) == early_marginal(branch(p, rt))
                marginal_returns += 1
            for f in range(2):
                conditioned = scale(branch(formation[f], rho), F(2))
                assert trace(conditioned) == 1
                assert early_marginal(add(*[branch(ops[r, b], conditioned) for r in range(2)])) == early_marginal(branch(p, conditioned))
                for r in range(2):
                    assert branch(ops[r, b], conditioned) == add(*[
                        branch(ops[r, b], branch(q, conditioned)) for q in targets
                    ])
                for t in range(2):
                    rt = branch(targets[t], conditioned)
                    assert early_marginal(add(*[branch(ops[r, b], rt) for r in range(2)])) == early_marginal(branch(p, rt))
                    marginal_returns += 1
                    for r in range(2):
                        assert trace(branch(ops[r, b], rt)) == (
                            F(1, 4) if t == f else (F(0) if b else F(1, 2))
                        ) * (r == t)
        ideal_no = branch(bell[False], rho)
        actual_no = add(*[branch(ops[r, False], rho) for r in range(2)])
        assert ideal_no != actual_no
        if d == 0:
            # Lean AB/CD indices x=((0,0),(0,0)), y=((0,1),(0,0)).
            assert ideal_no.get((0, 1), F(0)) == F(1, 16)
            assert actual_no.get((0, 1), F(0)) == 0
        assert add(*[branch(ops[r, True], rho) for r in range(2)]) == branch(bell[True], rho)
    assert len(histories) == 8
    by_record = {}
    exterior = {}
    for t, r, b, z in histories:
        by_record.setdefault((z, r, b), set()).add(t)
        exterior.setdefault(z, set()).add(t)
    assert all(ts == {r} for (z, r, b), ts in by_record.items())
    assert all(ts == {0, 1} for ts in exterior.values())
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction', 'original_sources': 2,
        'actual_G0_target_joint_probability_cells': law_cells,
        'positive_histories_per_source': len(histories),
        'declared_early_matrix_returns': marginal_returns,
        'uniform_formation_record_return': True,
        'full_selective_fine_target_forgetting_return': True,
        'record_handler_recovers_partner': True,
        'exterior_G0_record_alone_has_target_splits': True,
        'quantum_coarse_YES_return': True,
        'quantum_coarse_NO_return': False,
        'ideal_NO_distinguishing_entry': '1/16',
        'actual_NO_distinguishing_entry': '0',
        'scope': 'counterexample to record-law admission implying full quantum NO-source correctness; abstract beta-conditioned F37 remains intact',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
