#!/usr/bin/env python3
"""Generate finite counting certificates with complete proof/source bindings."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.counting import produce
from check_counting_models import SCOPE, required_sources


def main():
    names = sorted(required_sources())
    for name in names:
        if not (ROOT/name).is_file():
            raise FileNotFoundError(name)
    data = {'schema':'finite-common-carrier-counting-v1','counted_family':produce(),
            'scope':{key:False for key in SCOPE}}
    base = ROOT/'certificates/counting_v1'
    base.mkdir(parents=True,exist_ok=True)
    artifact = base/'models.json'
    artifact.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    sha = lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    manifest = {'sources':{name:sha(ROOT/name) for name in names},
                'artifacts':{str(artifact.relative_to(ROOT)):sha(artifact)}}
    (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated finite common-carrier counting certificates with sixty-source binding.')


if __name__ == '__main__':
    main()
