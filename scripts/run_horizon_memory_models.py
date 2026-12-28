#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.horizon_memory import build_models


def main():
    base=ROOT/'certificates/horizon_memory_v1';base.mkdir(parents=True,exist_ok=True)
    target=base/'models.json';target.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    paths=[ROOT/p for p in ['src/six_birds_bh/horizon_memory.py','scripts/run_horizon_memory_models.py',
        'scripts/check_horizon_memory_models.py','tests/test_horizon_memory.py',
        'src/six_birds_bh/__init__.py','src/six_birds_bh/recovery.py','src/six_birds_bh/circuits.py',
        'src/six_birds_bh/stabilizer.py']]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated five exact open horizon memory interfaces, 56 native source returns and controls.',flush=True)
if __name__=='__main__':main()
