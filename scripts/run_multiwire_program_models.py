#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.multiwire_programs import build_models

def main():
    data=build_models();base=ROOT/'certificates/multiwire_programs_v1';base.mkdir(parents=True,exist_ok=True)
    artifact=base/'models.json';artifact.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/s for s in ['multiwire_programs.py','recorded_instruments.py',
        'recovery.py','classical_adequacy.py','coherent.py','circuits.py','stabilizer.py']]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(artifact.relative_to(ROOT)):hashlib.sha256(artifact.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated multiwire programs:',sum(len(r['words']) for r in data['bounded']),'bounded words,',
        sum(r['code_count'] for r in data['bounded']),'ancilla/program/output/free-readout codes,',
        sum(len(r['runs']) for r in data['terminal']),'original terminal inputs.',flush=True)
if __name__=='__main__':main()
