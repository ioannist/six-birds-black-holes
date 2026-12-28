#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.horizon_protocol import build_models


def main():
    base=ROOT/'certificates/horizon_protocol_v1';base.mkdir(parents=True,exist_ok=True)
    target=base/'models.json';target.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    d='review/exploration/P38_PROTOCOL_STANDALONE/'
    names=['src/six_birds_bh/horizon_protocol.py','src/six_birds_bh/__init__.py',
        'scripts/run_horizon_protocol_models.py','scripts/check_horizon_protocol_models.py','tests/test_horizon_protocol.py',
        d+'Main.lean',d+'SOURCE_SELECTION.json']+[
        d+'SixBirds/'+name+'.lean' for name in ['ProtocolTrap','Markov','Entropy','EntropyPositivity',
            'PathEntropy','PathLaw','ExtendedEntropy','PathObservation']]
    paths=[ROOT/p for p in names]
    (base/'manifest.json').write_text(json.dumps(dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()}),indent=2,sort_keys=True)+'\n')
    print('Generated exact autonomous protocol, 4140 observation partitions, ordered histories and hypothesis controls.',flush=True)
if __name__=='__main__':main()
