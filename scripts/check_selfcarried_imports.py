#!/usr/bin/env python3
"""Check the minimal, byte-preserved SelfCarried import and staged provenance."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    manifest = json.loads((ROOT/'lean/vendor/selfcarried_manifest.json').read_text())
    assert manifest['toolchain'] == (ROOT/'lean/lean-toolchain').read_text().strip()
    rows = manifest['files']
    assert len(rows) == 8 and len({r['module'] for r in rows}) == 8
    selected = {r['module'] for r in rows}
    for row in rows:
        target, archived = ROOT/row['target'], ROOT/row['archive_source']
        assert digest(target) == digest(archived) == row['sha256'], row['module']
        for line in target.read_text().splitlines():
            if re.match(r'^import\s', line):
                for module in line.split()[1:]:
                    assert module.startswith('Mathlib.') or module in selected, (target, module)
    for row in manifest['auxiliary_files']:
        assert digest(ROOT/row['target']) == row['sha256'], row['target']
    for row in manifest['owned_integration']:
        assert digest(ROOT/row['target']) == row['sha256'], row['target']
        assert digest(ROOT/row['archive_source']) == row['archive_sha256'], row['archive_source']
    archive = ROOT/manifest['archive']
    assert digest(archive/'SOURCE_PROVENANCE.json') == manifest['archive_provenance_sha256']
    assert digest(archive/'REPRODUCTION.json') == manifest['archive_reproduction_sha256']
    assert json.loads((archive/'REPRODUCTION.json').read_text())['status'] == 'PASS'
    print('PASS: eight exact selected imports, complete dependency closure, archive and integrated-proof hashes.')


if __name__ == '__main__':
    main()
