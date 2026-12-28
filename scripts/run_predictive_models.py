#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.predictive import build_models

def main():
    base=ROOT/'certificates/predictive_v1';base.mkdir(parents=True,exist_ok=True)
    artifact=base/'models.json';artifact.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/s for s in ['predictive.py','tomography.py','multiwire_programs.py','recorded_instruments.py','circuits.py','recovery.py']]
    receipt=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(artifact.relative_to(ROOT)):hashlib.sha256(artifact.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print('Generated exact original/correlated/mixed future-law and retention certificates.',flush=True)
if __name__=='__main__':main()
