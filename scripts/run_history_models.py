#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.histories import build_models

def main():
    base=ROOT/'certificates/histories_v1';base.mkdir(parents=True,exist_ok=True)
    target=base/'models.json';target.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/name for name in
        ['histories.py','multiwire_programs.py','circuits.py','recovery.py']]
    (base/'manifest.json').write_text(json.dumps(dict(
        sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated actual certain/Bell-partner sampled histories and terminal-Z resource controls.',flush=True)
if __name__=='__main__':main()
