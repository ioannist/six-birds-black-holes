#!/usr/bin/env python3
"""Generate exact finite Gibbs and midpoint-ledger models and provenance."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.thermodynamics import build_models


def main():
    base = ROOT / 'certificates/thermodynamics_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base / 'models.json'
    target.write_text(json.dumps(build_models(), indent=2, sort_keys=True) + '\n')
    paths = [Path(__file__).resolve(), ROOT / 'scripts/check_thermodynamics_models.py',
             ROOT / 'tests/test_thermodynamics.py', ROOT / 'src/six_birds_bh/__init__.py',
             ROOT / 'src/six_birds_bh/thermodynamics.py']
    paths += sorted((ROOT / 'lean/SixBirdsBH/Thermodynamics').rglob('*.lean'))
    receipt = dict(sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
                   artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (base / 'manifest.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print('Generated exact finite Gibbs regimes and midpoint storage ledgers.', flush=True)


if __name__ == '__main__':
    main()
