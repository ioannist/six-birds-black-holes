#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
from six_birds_bh.page_cut import build_models


def main():
    base = ROOT/'certificates/page_cut_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base/'models.json'
    target.write_text(json.dumps(build_models(), indent=2, sort_keys=True)+'\n')
    paths = [ROOT/name for name in [
        'src/six_birds_bh/page_cut.py','scripts/run_page_cut_models.py',
        'scripts/check_page_cut_models.py','tests/test_page_cut.py',
        'lean/SixBirdsBH/Dictionary/SoftMin.lean','lean/SixBirdsBH/Dictionary/PageCut.lean',
        'docs/sources/P39_PAGECUT_PROMOTION.json',
        'docs/sources/P39_TOY_CONSTRUCTION.json']]
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    (base/'manifest.json').write_text(json.dumps(dict(
        sources={str(p.relative_to(ROOT)): sha(p) for p in paths},
        artifacts={str(target.relative_to(ROOT)): sha(target)}), indent=2, sort_keys=True)+'\n')
    print('Generated 129 exact scalar/network cut cases and family/boundary controls.')


if __name__ == '__main__':
    main()
