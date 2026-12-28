#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.quantum_codes import build_models

def main():
    data=build_models();base=ROOT/'certificates/quantum_codes_v1';base.mkdir(parents=True,exist_ok=True)
    artifact=base/'models.json';artifact.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve()]+[ROOT/'src/six_birds_bh'/s for s in ['quantum_codes.py','multiwire_programs.py',
        'recorded_instruments.py','classical_adequacy.py','coherent.py','recovery.py','circuits.py','stabilizer.py']]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(artifact.relative_to(ROOT)):hashlib.sha256(artifact.read_bytes()).hexdigest()})
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated quantum codes:',len(data['codes']),'complete bounded codes,',len(data['profiles']),
        'exact source/resource profiles,',len(data['terminal']),'original purified terminal sources.',flush=True)
if __name__=='__main__':main()
