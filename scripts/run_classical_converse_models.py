#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.classical_converse import build_models

def main():
    base=ROOT/'certificates/classical_converse_v1';base.mkdir(parents=True,exist_ok=True)
    data=build_models();p=base/'models.json';p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/n for n in
        ['classical_converse.py','coherent.py','adequacy.py','recovery.py','circuits.py','stabilizer.py']]
    (base/'manifest.json').write_text(json.dumps(dict(
        sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        artifacts={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated original averaged-catalog certificates:',sum(len(t['cuts']) for f in data['fixtures'] for t in f['clocks']),'cells.',flush=True)
if __name__=='__main__':main()
