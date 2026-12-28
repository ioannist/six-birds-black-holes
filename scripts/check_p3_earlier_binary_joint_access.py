#!/usr/bin/env python3
"""Exact earlier binary/partner diagnostics with unrestricted whole records."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import runpy


ROOT = Path(__file__).resolve().parents[1]
helpers = runpy.run_path(str(ROOT / 'review/exploration/P56_PARTNER_AUDIT.py'))
mul, branch, trace, scale, add, base, original = (
    helpers[name] for name in
    ('mul', 'branch', 'trace', 'scale', 'add', 'rankone_base', 'original')
)


def adjoint(matrix):
    return {(j, i): v for (i, j), v in matrix.items()}


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bell = {True: yes, False: add(identity, scale(yes, -1))}
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    target = [scale(add(identity, scale(xx, (-1)**t)), F(1, 2)) for t in range(2)]
    az = [{(j, j): F(1) for j in range(16) if (j >> 1) & 1 == r} for r in range(2)]
    bz = [{(j, j): F(1) for j in range(16) if j & 1 == r} for r in range(2)]
    infallers = {
        'binary': bell,
        'outgoing_Z_then_binary': {(r, b): mul(p, bz[r]) for r in range(2) for b, p in bell.items()},
        'formation_Z_then_binary': {(r, b): mul(p, az[r]) for r in range(2) for b, p in bell.items()},
    }
    z_ops = {z: {(j, j): F(1) for j in range(16) if j // 4 == z} for z in range(4)}
    hadamards = {(4*u+ab, 4*v+ab): F((-1)**((u & v).bit_count()), 2)
                 for u, v, ab in product(range(4), repeat=3)}
    assert mul(adjoint(hadamards), hadamards) == identity
    native_ops = {z: mul(p, hadamards) for z, p in z_ops.items()}
    x_ops = {z: mul(adjoint(hadamards), k) for z, k in native_ops.items()}
    contexts = {'G0_full_Z': z_ops, 'parallel_X_Luders': x_ops,
                'G1_HH_full_Z': native_ops}
    factor_cells = 0
    returned_branches = 0
    recognition = {}
    raw_law_failures = []
    for n_name, n_ops in infallers.items():
        assert add(*[mul(adjoint(k), k) for k in n_ops.values()]) == identity
        kappa = {a: trace(branch(k, yes))/4 for a, k in n_ops.items()}
        assert sum(kappa.values()) == 1
        for e_name, e_ops in contexts.items():
            assert add(*[mul(adjoint(k), k) for k in e_ops.values()]) == identity
            support = {}
            for d in range(2):
                _, rho = original(d)
                for a, k in n_ops.items():
                    for y, e in e_ops.items():
                        raw = branch(e, branch(k, rho))
                        tagged_sum = {}
                        for b, t in product((False, True), range(2)):
                            prepared = branch(bell[b], branch(target[t], rho))
                            tagged = branch(e, branch(k, prepared))
                            probability = trace(tagged)
                            tagged_sum = add(tagged_sum, tagged)
                            if probability:
                                support.setdefault((a, y), set()).add((b, t))
                            if b:
                                exterior = trace(branch(e, branch(target[t], rho)))
                                assert probability == kappa[a]*exterior/4
                                factor_cells += 1
                            if n_name == 'binary' and e_name != 'G0_full_Z':
                                label = (a, y.bit_count() % 2)
                                assert tagged == (raw if (b, t) == label else {})
                                returned_branches += 1
                        if trace(tagged_sum) != trace(raw):
                            raw_law_failures.append((n_name, e_name, d, str(a), y))
            binary_ok = all(len({b for b, t in labels}) == 1 for labels in support.values())
            partner_ok = all(len({t for b, t in labels}) == 1 for labels in support.values())
            assert binary_ok == (n_name == 'binary')
            assert partner_ok == (e_name != 'G0_full_Z')
            recognition[n_name + '/' + e_name] = {'earlier_binary': binary_ok, 'partner': partner_ok}
    assert returned_branches == 128
    assert raw_law_failures
    # The exact native program and product-X measurement have equal POVMs,
    # but their retained physical output states differ.
    for y in range(4):
        assert mul(adjoint(native_ops[y]), native_ops[y]) == x_ops[y]
    _, rho = original(0)
    assert any(branch(native_ops[y], rho) != branch(x_ops[y], rho) for y in range(4))
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction',
        'original_sources': 2, 'local_instruments': 3, 'exterior_contexts': 3,
        'actual_YES_probability_factor_cells': factor_cells,
        'successful_pair_tag_full_physical_branch_cells': returned_branches,
        'failed_context_raw_law_changes': len(raw_law_failures),
        'whole_record_recognition': recognition,
        'native_G1_and_X_Luders_POVM_equal': True,
        'native_G1_and_X_Luders_retained_outputs_differ': True,
        'scope': 'actual earlier binary-plus-partner diagnostic; success-only original branch return, not original full J_D/common-history recognition',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
