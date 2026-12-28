#!/usr/bin/env python3
"""Export the original A.6 per-instance costs without changing base experiments."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.resolutions import experiment_ledger
from six_birds_bh.replacement import fixtures


def main():
    source = ROOT / 'certificates/ensemble_v1/models.json'
    base = json.loads(source.read_text())
    result = dict(
        schema_version=1,
        units='entropy in bits; KL costs in nats',
        scope='A.6 per fixed physical schedule/catalog on the retained n8/10/12 batches; no uniform Clifford or ideal IID inference',
        source=dict(path=str(source.relative_to(ROOT)), sha256=hashlib.sha256(source.read_bytes()).hexdigest()),
        intrinsic_scope='each fixed schedule/catalog only; mixed-schedule ensemble conditional entropy is separately retained in the base artifact',
        cost_encoding='exact rational coefficients of log(prime); cost-code arrays index each experiment palette; terminal clock included',
        experiments=[experiment_ledger(e) for e in base['experiments']],
        replacement_fixtures=fixtures(),
    )
    out = ROOT / 'certificates/resolutions_v1'
    out.mkdir(exist_ok=True)
    path = out / 'models.json'
    path.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    sources = [Path(__file__).resolve(), ROOT / 'src/six_birds_bh/resolutions.py',
               ROOT / 'src/six_birds_bh/information.py', source,
               ROOT / 'src/six_birds_bh/replacement.py', ROOT / 'src/six_birds_bh/circuits.py',
               ROOT / 'certificates/ensemble_v1/manifest.json']
    manifest = dict(sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in sources},
                    artifacts={str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()})
    (out / 'manifest.json').write_text(json.dumps(manifest, sort_keys=True, indent=2) + '\n')
    print('Generated all-time, all-r A.6 cost ledgers for 768 fixed primary trajectories.', flush=True)


if __name__ == '__main__':
    main()
