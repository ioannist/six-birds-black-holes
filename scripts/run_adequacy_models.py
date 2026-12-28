#!/usr/bin/env python3
import hashlib
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.adequacy import build_models


def main():
    out=ROOT/'certificates/adequacy_v1';out.mkdir(exist_ok=True)
    path=out/'models.json';data=build_models()
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/n for n in ['adequacy.py','coherent.py','recovery.py','circuits.py','stabilizer.py']]
    (out/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
      artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(data["fixtures"])} physical adequacy fixtures and {sum(len(t["cuts"]) for f in data["fixtures"] for t in f["clocks"])} exact Schur cells.',flush=True)


if __name__=='__main__':main()
