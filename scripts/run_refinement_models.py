#!/usr/bin/env python3
"""Generate the new exact tiny P6 refinement examples once, in an owned path."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.refinement import produce

if __name__ == '__main__':
    path = ROOT / 'certificates/refinement_v1/models.json'
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists(), 'retain original artifact; use a new version for a changed model'
    payload = produce()
    sources = ['src/six_birds_bh/refinement.py', 'src/six_birds_bh/circuits.py',
               'src/six_birds_bh/stabilizer.py', 'scripts/run_refinement_models.py']
    payload['source_sha256'] = {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in sources}
    with path.open('x') as stream:
        json.dump(payload, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps(dict(status='GENERATED_EXACT_TINY_REFINEMENTS', path=str(path.relative_to(ROOT)),
                         fixtures=len(payload['fixtures']), bytes=path.stat().st_size)))
