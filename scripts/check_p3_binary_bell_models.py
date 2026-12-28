#!/usr/bin/env python3
"""Exact binary-Bell refinement, joint split and record-return controls.

Every local instrument has the SAME all-input binary Bell coarsening. The
NO branch may leak the partner or change target-forgotten raw record laws.
Only actual target-FIRST marginals are coupled in the shared finite history.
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


def push(law, readout):
    result = defaultdict(F)
    for h, p in law.items():
        result[readout(h)] += p
    return {h: p for h, p in result.items() if p}


def main():
    identity = {(j, j): F(1) for j in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    no = add(identity, scale(yes, -1))
    flags = {True: yes, False: no}
    phase = add(*[base(2, z) for z in range(4)])
    odd = [{(j, j): F(1) for j in range(16) if j % 4 == v} for v in (1, 2)]
    xb = {(j ^ 1, j): F(1) for j in range(16)}  # canonical outgoing B
    x = [scale(add(identity, scale(xb, (-1) ** r)), F(1, 2)) for r in (0, 1)]
    zops = [{(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)]
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    targets = [scale(add(identity, scale(xx, (-1) ** t)), F(1, 2)) for t in (0, 1)]
    # Local operations; the identity on early CD is retained in these matrices.
    instruments = [
        {(b, 0): p for b, p in flags.items()},
        {(b, r): mul(x[r], p) for b, p in flags.items() for r in (0, 1)},
        {(True, 0): yes, (False, 1): phase, (False, 2): odd[0], (False, 3): odd[1]},
    ]
    transpose = lambda a: {(j, i): v for (i, j), v in a.items()}
    for ops in instruments:
        for b, p in flags.items():
            assert add(*[mul(transpose(k), k) for a, k in ops.items() if a[0] == b]) == p
        assert add(*[mul(transpose(k), k) for k in ops.values()]) == identity

    tables = []
    raw_return = []
    full_output_return = []
    for d in (0, 1):
        _, rho = original(d)
        source_tables = []
        source_returns = []
        output_returns = []
        for ops in instruments:
            joint = {}
            actual = {}
            outputs_match = True
            for a, k in ops.items():
                for z, pz in enumerate(zops):
                    op = mul(pz, k)
                    actual[a, z] = trace(branch(op, rho))
                    target_outputs = [branch(op, branch(target, rho)) for target in targets]
                    outputs_match &= branch(op, rho) == add(*target_outputs)
                    for t, out in enumerate(target_outputs):
                        p = trace(out)
                        if p:
                            joint[t, a, z] = p
                    # The earlier BINARY tag really is the implemented observable.
                    for b, flag in flags.items():
                        if b != a[0]:
                            assert not branch(op, branch(flag, rho))
            assert sum(joint.values()) == 1
            assert push(joint, lambda h: (h[0], h[1][0], h[2])) == {
                (t, b, z): F(1 if b else 3, 16)
                for t, b, z in product(range(2), (True, False), (0, 3))
            }
            source_returns.append(push(joint, lambda h: (h[1], h[2])) ==
                                  {h: p for h, p in actual.items() if p})
            output_returns.append(outputs_match)
            source_tables.append(joint)
        tables.append(source_tables)
        raw_return.append(source_returns)
        full_output_return.append(output_returns)
    assert tables[0] == tables[1]
    assert raw_return == [[True, False, True]] * 2
    assert full_output_return == [[False, False, True]] * 2
    _, rho0 = original(0)
    op = mul(zops[0], instruments[1][False, 0])
    assert trace(branch(op, rho0)) == F(5, 16)
    assert sum((trace(branch(op, branch(p, rho0))) for p in targets), F(0)) == F(3, 16)

    # One finite family history, allowing NO kernels to depend on the target.
    # YES kernels agree between targets, giving actual whole-family splits.
    law = {}
    for t, b, z in product(range(2), (True, False), (0, 3)):
        coarse = F(1 if b else 3, 16)
        for noise in product(*[tuple(ops) for ops in instruments]):
            mass = coarse
            for i, a in enumerate(noise):
                mass *= tables[0][i].get((t, a, z), F(0)) / coarse if a[0] == b else 0
            if mass:
                law[t, b, z, noise] = mass
    assert sum(law.values()) == 1
    for i, actual in enumerate(tables[0]):
        assert push(law, lambda h: (h[0], h[3][i], h[2])) == actual
    yes_mass = sum(p for h, p in law.items() if h[1])
    assert yes_mass == F(1, 4)
    pairs = 0
    for (t, b, z, noise), p in law.items():
        if b:
            assert law[1 - t, b, z, noise] == p
            pairs += t == 0
    hybrid = tables[0][2]
    deterministic = F(0)
    balanced = F(0)
    for a, z in push(hybrid, lambda h: (h[1], h[2])):
        p0, p1 = [hybrid.get((t, a, z), F(0)) for t in (0, 1)]
        if p0 == p1:
            balanced += p0 + p1
        elif not p0 or not p1:
            deterministic += p0 + p1
    assert balanced == deterministic == F(1, 2)
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction', 'original_sources': 2,
        'all_input_binary_Bell_instruments': 3,
        'positive_common_histories': len(law), 'same_entire_record_YES_split_pairs': pairs,
        'YES_probability': str(yes_mass),
        'hybrid_NO_partner_leakage_probability': str(deterministic),
        'actual_untargeted_record_returns': raw_return[0],
        'actual_full_output_returns': full_output_return[0],
        'NO_X_actual_probability': '5/16', 'NO_X_target_forgotten_probability': '3/16',
        'scope': 'binary target-FIRST splits; unmeasured original law return remains a separate condition',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
