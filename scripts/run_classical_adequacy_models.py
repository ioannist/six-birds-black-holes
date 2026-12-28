#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.classical_adequacy import build_models

def main():
    base=ROOT/'certificates/classical_adequacy_v1';base.mkdir(parents=True,exist_ok=True)
    path=base/'models.json';data=build_models();path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'certificates/adequacy_v1/models.json']+[ROOT/'src/six_birds_bh'/n for n in
        ['classical_adequacy.py','adequacy.py','coherent.py','recovery.py','circuits.py','stabilizer.py']]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(data["fixtures"])} classical physical fixtures and {sum(len(t["cuts"]) for f in data["fixtures"] for t in f["clocks"])} actual diagonal subset cells.',flush=True)
if __name__=='__main__':main()
