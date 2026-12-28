#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
from six_birds_bh.thermal_packaging import build_models

SOURCE_PATHS = ['src/six_birds_bh/thermal_packaging.py',
    'scripts/run_thermal_packaging_models.py','scripts/check_thermal_packaging_models.py',
    'tests/test_thermal_packaging.py'] + [
    'lean/SixBirdsBH/Dictionary/'+name+'.lean' for name in [
        'NumberEnergy','ThermalNative','ThermalPackages','ThermalHost','NumberBoltzmann',
        'ThermalPreparation','ThermalReset','ThermalPackaging']] + [
    'docs/sources/P40_THERMAL_PROMOTION.json','docs/sources/P40_THERMAL_TOY_CONSTRUCTION.json',
    'review/exploration/P39_H4_SOURCE_SELECTION.json']


def main():
    base = ROOT/'certificates/thermal_packaging_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base/'models.json'
    target.write_text(json.dumps(build_models(), indent=2, sort_keys=True)+'\n')
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    manifest = dict(sources={name: sha(ROOT/name) for name in SOURCE_PATHS},
                    artifacts={str(target.relative_to(ROOT)): sha(target)})
    (base/'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
    print('Generated actual native Gibbs-package Bayes rows, log2/3 deficit and separate CPTP reset controls.')


if __name__ == '__main__':
    main()
