#!/usr/bin/env python3
"""Original rank-law gate readouts on source-bound optimized profiles."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.rank_laws import experiment


def main():
    source = ROOT / 'certificates/recovery/optimized_v1/models.json'
    data = json.loads(source.read_text())
    result = dict(schema_version=1,
                  scope='Qualified finite128-index empirical rank/budget/linear/order tests; analytic uniform-channel1/9 law kept separate',
                  optimized_source=dict(path=str(source.relative_to(ROOT)), sha256=hashlib.sha256(source.read_bytes()).hexdigest()),
                  conventions=dict(pure_rank='ALL transported initial Z generators; baseline V|0>',
                                   conditioned_quantum_rank='NONdiary initial Z; formation conditioned',
                                   common_blank_rank='BLANK initial Z only; physical D/F both mixed',
                                   linear_curve='max(0,intercept-time); positive clocks only',
                                   tolerance='one entropy/access qubit uniformly across positive clocks',
                                   ties='smallest integer intercept; same offset for whole trajectory/cohort',
                                   saturation='first pure-baseline entropy >= n-time-1; not Page/maxmix'),
                  experiments=[experiment(e) for e in data['experiments']])
    out = ROOT / 'certificates/recovery/rank_v1'
    out.mkdir(parents=True, exist_ok=True)
    target = out / 'models.json'
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    sources = [Path(__file__).resolve(), ROOT / 'src/six_birds_bh/rank_laws.py',
               ROOT / 'src/six_birds_bh/budget_profiles.py', ROOT / 'src/six_birds_bh/stabilizer.py',
               source, ROOT / 'certificates/recovery/optimized_v1/manifest.json',
               ROOT / 'certificates/ensemble_v1/models.json',
               ROOT / 'certificates/ensemble_v1/manifest.json']
    manifest = dict(sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                    artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (out / 'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    print('Generated rank/linear/order readouts for1536profiles and4224 k0 radiation-only cells.', flush=True)


if __name__ == '__main__':
    main()
