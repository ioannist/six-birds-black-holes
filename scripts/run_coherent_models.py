#!/usr/bin/env python3
import hashlib
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.coherent import specs,run_coherent


def main():
    results=[run_coherent(s) for s in specs()]
    base=ROOT/'certificates/coherent_v1';base.mkdir(exist_ok=True)
    path=base/'models.json'
    path.write_text(json.dumps(dict(schema_version=1,
      scope='Actual formation-purified quantum sources with separate Ref/E_F; exhaustive selected cuts, exact decoupling residuals, rectangular complete Kraus channel witnesses and nonzero logical-null obstructions, all three recovery minima/collapse fields on fixed tiny circuits. No decoder resource-depth or ensemble-distribution claim.',
      fixtures=results),indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/n for n in ['coherent.py','recovery.py','circuits.py','stabilizer.py']]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
      artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(results)} coherent source fixtures and {sum(len(t["cuts"]) for f in results for t in f["clocks"])} exhaustive subset cells.',flush=True)


if __name__=='__main__':main()
