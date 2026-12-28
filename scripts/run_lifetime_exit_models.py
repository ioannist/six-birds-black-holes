#!/usr/bin/env python3
"""Generate exact finite H9 lifetime cases and source provenance."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.lifetime_exit import build_models


def main():
    base = ROOT / 'certificates/lifetime_exit_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base / 'models.json'
    target.write_text(json.dumps(build_models(), indent=2, sort_keys=True) + '\n')
    paths = [Path(__file__).resolve(), ROOT / 'scripts/check_lifetime_exit_models.py',
             ROOT / 'tests/test_lifetime_exit.py', ROOT / 'src/six_birds_bh/__init__.py',
             ROOT / 'src/six_birds_bh/lifetime_exit.py', ROOT / 'lean/vendor/selfcarried_manifest.json']
    paths += sorted((ROOT / 'lean/vendor/selfcarried').rglob('*.lean'))
    paths += sorted((ROOT / 'lean/SixBirdsBH/Singularity').glob('*.lean'))
    receipt = dict(sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
                   artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (base / 'manifest.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print('Generated 12 finite lifetime cases, all firing choices, sharp and failed-hypothesis controls.', flush=True)


if __name__ == '__main__':
    main()
