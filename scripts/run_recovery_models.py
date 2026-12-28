#!/usr/bin/env python3
import hashlib
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.recovery import fixtures,run_fixture


def main():
    results=[run_fixture(spec) for spec in fixtures()]
    base=ROOT/'certificates/recovery_v1';base.mkdir(exist_ok=True)
    path=base/'models.json'
    path.write_text(json.dumps(dict(schema_version=1,
      scope='Actual finite conditioned classical catalog densities, formation averages, exhaustive interior subsets, uniform projective measurement witnesses and descriptive/operational budget minima. No coherent recovery or resource-depth claim.',
      fixtures=results),indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'src/six_birds_bh/recovery.py',ROOT/'src/six_birds_bh/circuits.py',ROOT/'src/six_birds_bh/stabilizer.py']
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
      artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(results)} exact recovery fixtures and {sum(len(c["cuts"]) for f in results for c in f["clocks"])} exhaustive subset cells.',flush=True)


if __name__=='__main__':main()
