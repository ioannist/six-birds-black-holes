#!/usr/bin/env python3
"""Check the general linear-gluing promotion without claiming T5 completion."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    m=json.loads((ROOT/'docs/sources/P42_CECH_PROMOTION.json').read_text())
    def checked(name,digest):
        p=ROOT/name;assert sha(p)==digest,name;return p
    source=checked(m['source'],m['source_sha256']).read_text()
    for old,new in m['namespace_map'].items():source=source.replace(old,new)
    source='\n'.join(s for s in source.splitlines() if not s.startswith('#print axioms '))+'\n'
    assert source==checked(m['target'],m['target_sha256']).read_text()
    r=json.loads(checked(m['source_receipt'],m['source_receipt_sha256']).read_text())
    assert r['exit_code']==0 and r['source_sha256']==m['source_sha256']
    checked(r['log'],r['log_sha256'])
    for row in r['dependencies']:checked(row['source'],row['sha256'])
    checked(m['source_review'],m['source_review_sha256'])
    for row in m['control_files']:checked(row['path'],row['sha256'])
    assert not m['proof_body_changes'] and not m['original_T5_nonzero_H1_complete']
    print('PASS: exact general marginal-gluing promotion; original nonzero-H1 T5 remains open.')


if __name__=='__main__':main()
