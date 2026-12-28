#!/usr/bin/env python3
import hashlib
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.decoders import build_models

def main():
    base=ROOT/'certificates/decoding/first_coherent';base.mkdir(parents=True,exist_ok=True)
    path=base/'models.json';data=build_models()
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/n for n in ['decoders.py','circuits.py','stabilizer.py','recovery.py']]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(data["fixtures"])} decoder fixtures with {data["code_count"]} complete bounded words each.',flush=True)
if __name__=='__main__':main()
