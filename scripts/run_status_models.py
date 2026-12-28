#!/usr/bin/env python3
"""Generate exact native status certificates and complete frozen-source bindings."""
import hashlib
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.statuses import produce
from check_status_models import SCOPE, required_sources

def main():
    names=sorted(required_sources())
    for n in names:
        if not (ROOT/n).is_file():raise FileNotFoundError(n)
    data={'schema':'finite-native-status-models-v1','status_family':produce(),'scope':{k:False for k in SCOPE}}
    base=ROOT/'certificates/statuses_v1';base.mkdir(parents=True,exist_ok=True)
    artifact=base/'models.json';artifact.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    manifest={'sources':{n:sha(ROOT/n) for n in names},'artifacts':{str(artifact.relative_to(ROOT)):sha(artifact)}}
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated four native exact-classical status fixtures with {len(names)} frozen source bindings.')

if __name__=='__main__':main()
