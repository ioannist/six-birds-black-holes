#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.horizon_dictionary import build_models

def main():
    base=ROOT/'certificates/horizon_dictionary_v1';base.mkdir(parents=True,exist_ok=True)
    target=base/'models.json';target.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    paths=[Path(__file__).resolve(),ROOT/'scripts/check_horizon_dictionary_models.py',ROOT/'tests/test_horizon_dictionary.py']+[
        ROOT/'src/six_birds_bh'/n for n in ['__init__.py','horizon_dictionary.py','circuits.py','stabilizer.py','recovery.py']]+[
        ROOT/'scripts'/n for n in ['check_history_models.py','check_coherent_models.py','check_recovery_models.py',
            'check_multiwire_program_models.py','check_recorded_instrument_models.py']]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated actual legal one-hot horizon catalogs, quotient/entropy returns and scope controls.',flush=True)
if __name__=='__main__':main()
