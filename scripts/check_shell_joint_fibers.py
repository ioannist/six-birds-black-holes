#!/usr/bin/env python3
"""Narrow exact return from the frozen shell model to its full (M,Q) fibers.

Reuse the passed original encoding/geometry audit by exact identity.  Do not
repeat its full matrix scan.  Positive radical masses may be compared by
their exact rational squares without changing their equality fibers.
"""
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def mass_charge_key(value):
    m = value['mass']
    coefficient = Fraction(*m['coefficient'])
    assert coefficient > 0 and type(m['sqrt']) is int and m['sqrt'] > 0
    return coefficient**2*m['sqrt'], Fraction(*value['charge'])


def main():
    baseline_receipt = ROOT/'review/execution/P7_SHELLS_v01/SHELL_TOY_a1.json'
    receipt = json.loads(baseline_receipt.read_text())
    assert receipt['actual_wait_exit_code'] == 0 and receipt['reaped']
    baseline = ROOT/receipt['certificate']
    assert sha(baseline) == receipt['certificate_sha256']
    for path, digest in receipt['source_sha256'].items():
        assert sha(ROOT/path) == digest == receipt['source_after_sha256'][path]
    data = json.loads(baseline.read_text())
    logical = data['quantum_code']['logical']
    labels = data['quantum_code']['microcanonical']
    returned = []
    neutral_controls = []
    for gi, geometry in enumerate(data['geometries']):
        observed = geometry['encoded_catalog_readouts']
        fibers = defaultdict(list)
        for i, x in enumerate(logical):
            if x[3] == 0:  # The SAME fixed-exterior catalog, all its interior words.
                fibers[mass_charge_key(observed[i])].append(i)
        assert len(fibers) == 6
        for row in labels:
            i = row['logical_indices'][0]
            fiber = fibers[mass_charge_key(observed[i])]
            assert fiber == row['logical_indices']
            assert len(fiber) == row['interior_dimension'] == 2**row['sector'][0]
            returned.append({'geometry': gi, 'sector': row['sector'],
                             'whole_joint_fiber': fiber, 'dimension': len(fiber)})
        # Change h to zero in the SAME finite catalog. The independent neutral
        # RN mass is r/2, with M^2=r^2/4, regardless of the duplicate charge slot.
        geometry_rows = {tuple(s['sector']): s for s in geometry['shells']}
        neutral_fibers, no_duplicate_fibers = defaultdict(list), defaultdict(list)
        for i, x in enumerate(logical):
            if x[3] != 0:
                continue
            radius_squared = Fraction(*geometry_rows[tuple(x[:2])]['radius_squared'])
            key = radius_squared/4, Fraction(0)
            neutral_fibers[key].append(i)
            if x[1] == 0:  # Neutral C=0 counterpart, with no duplicate charge slots.
                no_duplicate_fibers[key].append(i)
        assert len(neutral_fibers) == len(no_duplicate_fibers) == 3
        for key, fiber in neutral_fibers.items():
            n = logical[fiber[0]][0]
            restricted = no_duplicate_fibers[key]
            assert len(fiber) == 2**(n+1) and len(restricted) == 2**n
            assert {logical[i][1] for i in fiber} == {0, 1}
            neutral_controls.append({'geometry': gi, 'quanta': n,
                'zero_spacing_duplicate_joint_dimension': len(fiber),
                'no_duplicate_neutral_joint_dimension': len(restricted),
                'extra_entropy_log2': 1})
    artifact = {'schema': 'shell-joint-mass-charge-fibers-v1',
        'source_certificate': str(baseline.relative_to(ROOT)),
        'source_certificate_sha256': sha(baseline),
        'source_audit_receipt': str(baseline_receipt.relative_to(ROOT)),
        'source_audit_receipt_sha256': sha(baseline_receipt),
        'whole_fixed_exterior_joint_fibers': returned,
        'neutral_duplicate_controls': neutral_controls,
        'equality_semantics': 'Masses are positive, so equality of exact rational M^2 and Q is equality of M and Q.',
        'prior_full_matrix_audit_repeated': False}
    output = Path(sys.argv[1]).resolve()
    assert not output.exists()
    output.write_text(json.dumps(artifact, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': 'PASS', 'whole_joint_fiber_returns': len(returned),
        'duplicate_slot_controls': len(neutral_controls), 'neutral_no_duplicate_returns': len(neutral_controls),
        'certificate': str(output.relative_to(ROOT)), 'certificate_sha256': sha(output),
        'checker_sha256': sha(Path(__file__).resolve()), 'prior_full_matrix_audit_repeated': False}))


if __name__ == '__main__':
    main()
