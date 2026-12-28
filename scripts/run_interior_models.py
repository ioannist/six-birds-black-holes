#!/usr/bin/env python3
"""Generate the exact finite T7 instance and its source bindings."""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.interior import build_models

def main():
    base=ROOT/'certificates/interior_v1';base.mkdir(parents=True,exist_ok=True)
    p=base/'models.json';p.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    sources=['src/six_birds_bh/interior.py','scripts/run_interior_models.py','scripts/check_interior_models.py','scripts/check_interior_sources.py','tests/test_interior.py','docs/sources/P41_INTERIOR_SOURCE_SELECTION.json','docs/sources/P41_INTERIOR_PROMOTION.json','docs/sources/P41_INTERIOR_TOY_CONSTRUCTION.json','review/exploration/P40_T7_MODELS.py','review/exploration/P40_T7_AUDIT.py']
    sources+=sorted(str(p.relative_to(ROOT)) for p in (ROOT/'lean/SixBirdsBH/Interior').rglob('*.lean'))
    sources+=sorted(str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/flattening').rglob('*.lean'))
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    (base/'manifest.json').write_text(json.dumps(dict(sources={n:sha(ROOT/n) for n in sources},artifacts={str(p.relative_to(ROOT)):sha(p)}),indent=2,sort_keys=True)+'\n')
    print('Generated actual rational source/channel, complete record and six finite-center models.')
if __name__=='__main__':main()
