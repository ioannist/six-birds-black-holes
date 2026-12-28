#!/usr/bin/env python3
"""Exact actual-source YES factorization and same-exterior-decoder reduction.

The early instrument is varied independently of the local binary Bell
instrument. Z and XX record POVMs match the established G0/G1 readouts;
retained XX Lüders poststates differ from the native terminal-Z output. The
rational rotated context tests the stronger arbitrary-instrument identity.
No source-forgotten whole-record compatibility is inferred for failed decoders.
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


def main():
    identity = {(j, j): F(1) for j in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    no = add(identity, scale(yes, -1))
    phase = add(*[base(2, z) for z in range(4)])
    odd = [{(j, j): F(1) for j in range(16) if j % 4 == v} for v in (1, 2)]
    xb = {(j ^ 1, j): F(1) for j in range(16)}
    xs = [scale(add(identity, scale(xb, (-1) ** r)), F(1, 2)) for r in (0, 1)]
    infallers = [
        {(True, 0): yes, (False, 0): no},
        {(b, r): mul(xs[r], p) for b, p in ((True, yes), (False, no)) for r in (0, 1)},
        {(True, 0): yes, (False, 1): phase, (False, 2): odd[0], (False, 3): odd[1]},
    ]
    z = [{(j, j): F(1) for j in range(16) if j // 4 == u} for u in range(4)]
    early_x = []
    for r, s in product(range(2), repeat=2):
        pc = scale(add(identity, scale({(j ^ 4, j): F(1) for j in range(16)}, (-1) ** r)), F(1, 2))
        pd = scale(add(identity, scale({(j ^ 8, j): F(1) for j in range(16)}, (-1) ** s)), F(1, 2))
        early_x.append(mul(pc, pd))
    rotated_one = [
        {(0, 0): F(9, 25), (0, 1): F(12, 25), (1, 0): F(12, 25), (1, 1): F(16, 25)},
        {(0, 0): F(16, 25), (0, 1): F(-12, 25), (1, 0): F(-12, 25), (1, 1): F(9, 25)},
    ]
    rotated = []
    for pc, pd in product(rotated_one, repeat=2):
        rotated.append({(i, j): pc[(i >> 2) & 1, (j >> 2) & 1] * pd[i >> 3, j >> 3]
                        for i in range(16) for j in range(16) if i % 4 == j % 4})
    exteriors = [z, early_x, [identity], rotated]
    transpose = lambda a: {(j, i): v for (i, j), v in a.items()}
    for inf in infallers:
        assert add(*[mul(transpose(k), k) for k in inf.values()]) == identity
        for flag, p in ((True, yes), (False, no)):
            assert add(*[mul(transpose(k), k) for a, k in inf.items() if a[0] == flag]) == p
    for ops in exteriors:
        assert add(*[mul(transpose(k), k) for k in ops]) == identity
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    targets = [scale(add(identity, scale(xx, (-1) ** t)), F(1, 2)) for t in (0, 1)]
    q_local = {(a, b): p for (a, b), p in yes.items() if a < 4 and b < 4}
    factor_cells = 0
    supported_split_witnesses = 0
    for d in (0, 1):
        _, rho = original(d)
        conditional = [branch(p, rho) for p in targets]
        for rt in conditional:
            sigma = defaultdict(F)
            for (a, b), value in rt.items():
                if a % 4 == b % 4:
                    sigma[a // 4, b // 4] += value
            sigma = {ij: value for ij, value in sigma.items() if value}
            product_state = {(a + 4*c, b + 4*e): v*w/4
                             for (a, b), v in q_local.items() for (c, e), w in sigma.items()}
            assert branch(yes, rt) == product_state
        for ext_index, ext in enumerate(exteriors):
            p_ext = [[trace(branch(k, rt)) for k in ext] for rt in conditional]
            has_decoder = all(not p_ext[0][y] or not p_ext[1][y] for y in range(len(ext)))
            assert has_decoder == (ext_index == 1)
            for inf in infallers:
                a0 = next(a for a in inf if a[0] and trace(branch(inf[a], base(0, 0))) > 0)
                kappa = trace(branch(inf[a0], base(0, 0)))
                assert kappa > 0
                for a, op in inf.items():
                    if not a[0]:
                        continue
                    weight = trace(branch(op, base(0, 0)))
                    for t, rt in enumerate(conditional):
                        for y, k in enumerate(ext):
                            assert mul(k, op) == mul(op, k)
                            assert trace(branch(mul(k, op), rt)) == weight * p_ext[t][y] / 4
                            factor_cells += 1
                if not has_decoder:
                    y = next(y for y in range(len(ext)) if p_ext[0][y] > 0 and p_ext[1][y] > 0)
                    for rt in conditional:
                        assert trace(branch(mul(ext[y], inf[a0]), rt)) > 0
                    supported_split_witnesses += 1
                else:
                    # The successful joint handler ignores a; fixing a0 gives
                    # exactly the SAME exterior parity handler and instrument.
                    decode = lambda a, y: ((y >> 1) ^ y) & 1
                    for t, rt in enumerate(conditional):
                        for y, k in enumerate(ext):
                            if trace(branch(k, rt)):
                                assert decode(a0, y) == t
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction', 'original_sources': 2,
        'local_binary_instruments': len(infallers), 'early_instrument_contexts': len(exteriors),
        'full_quantum_YES_source_product_identities': 4,
        'actual_YES_probability_factor_cells': factor_cells,
        'actual_whole_record_split_witnesses': supported_split_witnesses,
        'exterior_decoder_contexts': ['parallel_XX'],
        'scope': 'same-exterior-instrument reduction on actual original source; no all-time or full J_D history recognition',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
