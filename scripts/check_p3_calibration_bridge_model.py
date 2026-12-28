#!/usr/bin/env python3
"""Exact obstruction to deriving Bell-FIRST success from source-only return.

The actual instrument measures outgoing Z_B and then full Bell/full exterior Z.
P56's integer bit0 is canonical P74's outgoing B, not its formation wire A.
This checks a joint-law failure; it does not refute original C.5 unconditionally.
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


def main():
    identity = {(j, j): F(1) for j in range(16)}
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    bell_z = {(b, z): base(b, z) for b, z in product(range(4), repeat=2)}
    outgoing_z = [{(j, j): F(1) for j in range(16) if j % 2 == r} for r in (0, 1)]
    ops = {(r, c, z): mul(bell_z[c, z], outgoing_z[r])
           for r, c, z in product(range(2), range(4), range(4))}
    transpose = lambda a: {(j, i): v for (i, j), v in a.items()}
    assert add(*[mul(transpose(k), k) for k in ops.values()]) == identity
    cells = 0
    for d in (0, 1):
        _, rho = original(d)
        for r, c, z in ops:
            op = ops[r, c, z]
            direct = branch(op, rho)
            after_bell = add(*[branch(op, branch(bell_z[b, z], rho)) for b in range(4)])
            assert direct == after_bell  # full selective output, not only its mass
            assert trace(direct) == (F(1, 16) if z in (0, 3) else 0)
            for b in range(4):
                p = trace(branch(op, branch(bell_z[b, z], rho)))
                assert p == (F(1, 32) if z in (0, 3) and c % 2 == b % 2 else 0)
                cells += 1
            for t in (0, 1):
                target = scale(add(identity, scale(xx, (-1) ** t)), F(1, 2))
                rt = branch(target, rho)
                before = trace(branch(op, rt))
                after = sum((trace(branch(op, branch(bell_z[b, z], rt)))
                             for b in range(4)), F(0))
                assert before == (F(1, 16) if z in (0, 3) and r == t else 0)
                assert after == (F(1, 32) if z in (0, 3) else 0)
                cells += 1
        # Earlier Bell phase0 andphase1 both have positive mass at the SAME
        # entire later record r0,c10,z00. No function of that record recovers it.
        for b in (0, 2):
            assert trace(branch(ops[0, 2, 0], branch(bell_z[b, 0], rho))) == F(1, 32)
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction', 'original_sources': 2,
        'actual_joint_probability_cells': cells,
        'source_selective_output_preserved_after_earlier_Bell': True,
        'wrong_earlier_Bell_probability': '1/32',
        'same_entire_record_opposite_earlier_Bell_phases': True,
        'target_correlation_changes_from': '0', 'target_correlation_changes_to': '1/32',
        'scope': 'source-only recognition does not imply actual earlier-Bell joint return; original J_D/all-time claim remains open',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
