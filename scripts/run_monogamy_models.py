#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.monogamy import build_models

def main():
    data=build_models();base=ROOT/'certificates/monogamy_v1';base.mkdir(parents=True,exist_ok=True)
    p=base/'models.json';p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/s for s in ['monogamy.py','circuits.py','recovery.py','classical_adequacy.py']]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated exact monogamy eigenbasis/Gram/sharpness and six original legal sources.',flush=True)
if __name__=='__main__':main()
