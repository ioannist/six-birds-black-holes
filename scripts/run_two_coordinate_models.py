#!/usr/bin/env python3
"""Generate the owned finite two-coordinate certificate and immutable manifest."""
import hashlib
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.two_coordinate_repair import produce
from check_two_coordinate_models import SCOPE,required_sources

def main():
    names=sorted(required_sources())
    data={'schema':'finite-two-coordinate-v1','two_coordinate_family':produce(),'scope':{k:False for k in SCOPE}}
    base=ROOT/'certificates/two_coordinate_v1';base.mkdir(parents=True,exist_ok=True)
    artifact=base/'models.json';artifact.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    manifest={'sources':{n:sha(ROOT/n) for n in names},'artifacts':{str(artifact.relative_to(ROOT)):sha(artifact)}}
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated finite two-coordinate certificate with {len(names)} local immutable source bindings.')
if __name__=='__main__':main()
