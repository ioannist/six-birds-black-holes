#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
from six_birds_bh.horizon_receipts import build_models


def main():
    base = ROOT/'certificates/horizon_receipts_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base/'models.json'
    target.write_text(json.dumps(build_models(), indent=2, sort_keys=True)+'\n')
    paths = [ROOT/p for p in ['src/six_birds_bh/horizon_receipts.py',
        'scripts/run_horizon_receipt_models.py', 'scripts/check_horizon_receipt_models.py',
        'tests/test_horizon_receipts.py',
        'review/exploration/P38_RECEIPTS_STANDALONE/Native.lean',
        'review/exploration/P38_RECEIPTS_STANDALONE/Acquisition.lean',
        'review/exploration/P38_RECEIPTS_STANDALONE/Main.lean',
        'review/exploration/P38_RECEIPTS_STANDALONE/Verified.lean']]
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    manifest = dict(sources={str(p.relative_to(ROOT)): sha(p) for p in paths},
                    artifacts={str(target.relative_to(ROOT)): sha(target)})
    (base/'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
    print('Generated actual guarded acquisitions, native code returns and nine-coordinate price collision.')


if __name__ == '__main__':
    main()
