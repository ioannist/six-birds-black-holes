#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.recorded_instruments import build_models

def main():
    base=ROOT/'certificates/recorded_instruments_v1';base.mkdir(parents=True,exist_ok=True)
    p=base/'models.json';data=build_models();p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve(),ROOT/'certificates/classical_adequacy_v1/models.json']+[ROOT/'src/six_birds_bh'/name for name in
        ['recorded_instruments.py','classical_adequacy.py','adequacy.py','coherent.py','recovery.py','circuits.py','stabilizer.py']]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated recorded instruments:',len(data['instruments']),'instruments,',len(data['composition']),'ordered compositions,',
        len(data['programs']['words']),'ZX words,',sum(len(w['codes']) for w in data['programs']['words']),'complete free-readout codes.',flush=True)
if __name__=='__main__':main()
