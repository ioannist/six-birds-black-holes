#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.exterior import build_models

def main():
    base=ROOT/'certificates/exterior_v1';base.mkdir(parents=True,exist_ok=True)
    target=base/'models.json';target.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    names=['exterior.py','predictive.py','tomography.py','multiwire_programs.py','recorded_instruments.py','circuits.py','recovery.py','classical_adequacy.py']
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/s for s in names]
    receipt=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print('Generated exact bounded exterior law profiles, programs and source Bayes rows.',flush=True)
if __name__=='__main__':main()
