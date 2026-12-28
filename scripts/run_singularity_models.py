#!/usr/bin/env python3
"""Construct exact finite T9 source/capacity/limit/crowding certificates."""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.singularity import build_models

def main():
    base=ROOT/'certificates/singularity_v1';base.mkdir(parents=True,exist_ok=True)
    p=base/'models.json';p.write_text(json.dumps(build_models(),indent=2,sort_keys=True)+'\n')
    sources=['src/six_birds_bh/singularity.py','src/six_birds_bh/crowding.py','scripts/run_singularity_models.py',
        'scripts/check_singularity_models.py','scripts/check_t9_sources.py','tests/test_singularity.py',
        'docs/sources/P43_T9_SOURCE_SELECTION.json','docs/sources/P43_T9_PROMOTION.json',
        'docs/sources/P43_T9_TOY_CONSTRUCTION.json','docs/sources/P43_T9_CHECKER_CONSTRUCTION.json',
        'lean/SixBirdsBH/Singularity/Crowding.lean','lean/SixBirdsBH/Singularity/TheoryReturn.lean']
    sources+=sorted(str(p.relative_to(ROOT)) for folder in ['Localization','Completion'] for p in (ROOT/'lean/SixBirdsBH/Singularity'/folder).rglob('*.lean'))
    sources+=sorted(str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/antilocalization').rglob('*.lean'))
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    (base/'manifest.json').write_text(json.dumps(dict(sources={n:sha(ROOT/n) for n in sources},artifacts={str(p.relative_to(ROOT)):sha(p)}),indent=2,sort_keys=True)+'\n')
    print('Generated actual finite projectors, source-coupled F36 traces/repair and independent statistical crowding controls.')
if __name__=='__main__':main()
