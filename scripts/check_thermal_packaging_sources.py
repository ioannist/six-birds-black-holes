#!/usr/bin/env python3
"""Validate exact native thermal proof promotions and model provenance."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def checked(name,digest):
    p = ROOT/name
    assert sha(p) == digest,name
    return p


def functions(path):
    text = path.read_text()
    lines = text.splitlines(True)
    return {n.name: ''.join(lines[n.lineno-1:n.end_lineno])
            for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}


def main():
    m = json.loads((ROOT/'docs/sources/P40_THERMAL_PROMOTION.json').read_text())
    selection = json.loads(checked(m['source_selection'],m['source_selection_sha256']).read_text())
    assert len(m['files']) == len(selection['sources']) == 7
    assert {row['source'] for row in m['files']} == {row['source'] for row in selection['sources']}
    for row in m['files']:
        source = checked(row['source'],row['source_sha256'])
        target = checked(row['target'],row['target_sha256'])
        text = source.read_text()
        for old,new in m['import_module_map'].items():
            text = text.replace('import '+old+'\n','import '+new+'\n')
        for old,new in m['namespace_map'].items():
            text = text.replace(old,new)
        text = '\n'.join(line for line in text.splitlines() if not line.startswith('#print axioms '))
        nonblank = lambda s: [line for line in s.splitlines() if line.strip()]
        assert nonblank(text) == nonblank(target.read_text()),row['target']
        assert row['proof_body_changes'] is False
    assert len(m['additional_owned_construction']) == 1
    for row in m['additional_owned_construction']:
        checked(row['target'],row['target_sha256'])
    for row in m['source_receipts']:
        p = checked(row['path'],row['sha256'])
        receipt = json.loads(p.read_text())
        if 'modules' in receipt:
            assert all(row['exit_code'] == 0 for row in receipt['modules'])
        elif 'exit_code' in receipt:
            assert receipt['exit_code'] == 0
        elif 'lean_exit_code' in receipt:
            assert receipt['lean_exit_code'] == 0
        else:
            assert receipt['status'].startswith('PASS'),receipt['status']
    toy = json.loads((ROOT/'docs/sources/P40_THERMAL_TOY_CONSTRUCTION.json').read_text())
    old = functions(checked(toy['source'],toy['source_sha256']))
    new = functions(ROOT/toy['target'])
    assert len(toy['selected_function_names']) == 11
    for name in toy['selected_function_names']:
        assert old[name] == new[name],name
    print('PASS: seven exact native thermal proof promotions, one assembled return and eleven unchanged model construction functions.')


if __name__ == '__main__':
    main()
