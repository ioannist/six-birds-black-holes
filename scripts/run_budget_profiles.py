#!/usr/bin/env python3
"""Source-bound low/extensive formation optimization on all retained words."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.budget_profiles import experiment


def main():
    source = ROOT / 'certificates/ensemble_v1/models.json'
    base = json.loads(source.read_text())
    experiments = []
    for data in base['experiments']:
        experiments.append(experiment(data))
        print(f'Finished n={data["n"]}: four formation/diary cohorts, all128 words.', flush=True)
    result = dict(schema_version=1,
                  scope='Exact optimized finite empirical profiles; no uniform Clifford/IID/asymptotic claim',
                  source_ensemble=dict(path=str(source.relative_to(ROOT)),
                                       sha256=hashlib.sha256(source.read_bytes()).hexdigest()),
                  conventions=dict(input_label='LOW n X bits, then n Z bits',
                                   axis_order='all diary Z, then all diary X',
                                   blank_coordinates='physical m+k through n-1; formation Z corrections forbidden',
                                   clock_zero='original initial state before scrambling',
                                   subset_bitsets='bit j denotes local active-wire subset mask j'),
                  experiments=experiments)
    output = ROOT / 'certificates/recovery/optimized_v1'
    output.mkdir(parents=True, exist_ok=True)
    target = output / 'models.json'
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    sources = [Path(__file__).resolve(), ROOT / 'src/six_birds_bh/budget_profiles.py',
               ROOT / 'src/six_birds_bh/stabilizer.py', source,
               ROOT / 'certificates/ensemble_v1/manifest.json']
    manifest = dict(sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in sources},
                    artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (output / 'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    print('Generated1536 complete optimized profiles with all-smaller exclusions and all three boundaries.', flush=True)


if __name__ == '__main__':
    main()
