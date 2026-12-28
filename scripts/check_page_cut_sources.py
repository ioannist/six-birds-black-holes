#!/usr/bin/env python3
"""Bind actual T4.2 proof promotions and unchanged scalar toy constructions."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(path, digest):
    p = ROOT/path
    assert sha(p) == digest, path
    return p


def function_bodies(path):
    source = path.read_text()
    lines = source.splitlines(True)
    return {node.name: ''.join(lines[node.lineno-1:node.end_lineno])
            for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)}


def main():
    m = json.loads((ROOT/'docs/sources/P39_PAGECUT_PROMOTION.json').read_text())
    assert len(m['files']) == 2
    for row in m['files']:
        source = checked(row['source'], row['source_sha256'])
        target = checked(row['target'], row['target_sha256'])
        text = source.read_text()
        for old, new in m['import_module_map'].items():
            text = text.replace('import '+old+'\n', 'import '+new+'\n')
        # A qualified name contains the corresponding unqualified sibling name.
        for old, new in sorted(m['namespace_map'].items(), key=lambda pair: len(pair[0]), reverse=True):
            text = text.replace(old, new)
        text = '\n'.join(line for line in text.splitlines() if not line.startswith('#print axioms '))
        nonblank = lambda s: [line for line in s.splitlines() if line.strip()]
        assert nonblank(text) == nonblank(target.read_text()), row['target']
        assert row['proof_body_changes'] is False
    for row in m['source_receipts']:
        receipt_path = checked(row['path'], row['sha256'])
        receipt = json.loads(receipt_path.read_text())
        assert receipt['exit_code'] == 0
        if 'sources' in receipt:
            for path, digest in receipt['sources'].items():
                assert sha(receipt_path.parent/path) == digest, path
        else:
            checked(receipt['source'], receipt['source_sha256'])
            checked(receipt['log'], receipt['log_sha256'])
    toy = json.loads((ROOT/'docs/sources/P39_TOY_CONSTRUCTION.json').read_text())
    source = checked(toy['source'], toy['source_sha256'])
    before, after = function_bodies(source), function_bodies(ROOT/toy['target'])
    for name in toy['selected_function_names']:
        assert before[name] == after[name], name
    assert len(toy['selected_function_names']) == 6
    print('PASS: two exact scalar/network proof promotions and six unchanged scalar toy functions; owned graph construction is separate.')


if __name__ == '__main__':
    main()
