#!/usr/bin/env python3
"""Check frozen T2 provenance and accepted later thermodynamics sources."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    gibbs = json.loads((ROOT/'docs/sources/P37_GIBBS_PROMOTION.json').read_text())
    targets = set()
    for row in gibbs['files']:
        assert sha(ROOT/row['source']) == row['source_sha256'], row['source']
        assert sha(ROOT/row['target']) == row['target_sha256'], row['target']
        targets.add(row['target'])
    for row in gibbs['additional_owned_construction']:
        assert sha(ROOT/row['target']) == row['target_sha256'], row['target']
        targets.add(row['target'])
    ledger = json.loads((ROOT/'docs/sources/P37_LEDGER_SOURCE_SELECTION.json').read_text())
    row = ledger['integration']
    assert sha(ROOT/row['owned_module']) == row['owned_module_sha256']
    targets.add(row['owned_module'])
    assert len(targets) == 11, 'complete original T2 source coverage'
    # P7 added modules to this directory after the eleven-file T2 acceptance.
    # Keep that provenance frozen and cover the additions using their accepted
    # source receipts, rather than excluding new files from the directory check.
    for packet, milestone in [('SHELLS', 'P7.SHELLS'),
                              ('TEMP_SIGN', 'P7.TEMP_SIGN'),
                              ('TEMP_NORM', 'P7.TEMP_NORM'),
                              ('FIRST_LAW', 'P7.FIRST_LAW')]:
        acceptance = json.loads((ROOT/
            f'review/execution/P7_{packet}_ACCEPTANCE_v01.json').read_text())
        assert acceptance['milestone'] == milestone
        assert acceptance['status'].startswith('accepted_proved_'), milestone
        scoped_path = ROOT/acceptance['scoped_component_check']
        assert sha(scoped_path) == acceptance['scoped_component_check_sha256']
        scoped = json.loads(scoped_path.read_text())
        assert scoped['milestone'] == milestone and scoped['checks_pass'] is True
        for source in scoped['passed_compile_receipts']:
            path = source['source']
            assert path not in targets, f'duplicate source ownership: {path}'
            assert sha(ROOT/path) == source['source_sha256'], path
            targets.add(path)
    expected = {str(p.relative_to(ROOT)) for p in
                (ROOT/'lean/SixBirdsBH/Thermodynamics').rglob('*.lean')}
    assert targets == expected, ('complete thermodynamics source coverage',
                                 sorted(targets - expected), sorted(expected - targets))
    assert ledger['imports'] == ['Mathlib.LinearAlgebra.Matrix.NonsingularInverse',
                                 'Mathlib.Tactic.LinearCombination']
    print(f'PASS: eleven original T2 modules and {len(expected)-11} accepted P7 '
          'modules; complete frozen thermodynamics source coverage.')


if __name__ == '__main__':
    main()
