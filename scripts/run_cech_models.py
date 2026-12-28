#!/usr/bin/env python3
"""Generate finite P48 toy data and the complete shared source bindings."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
from six_birds_bh.cech_support import produce as support_model
from six_birds_bh.cech_comparison import produce as comparison_model

COMMON_SOURCE_FILES = (
    'src/six_birds_bh/cech_support.py',
    'src/six_birds_bh/cech_comparison.py',
    'src/six_birds_bh/island_growth.py',
    'scripts/run_cech_models.py',
    'scripts/run_island_growth_models.py',
    'scripts/check_cech_models.py',
    'scripts/check_island_growth_models.py',
    'scripts/check_cech_support_core.py',
    'scripts/check_cech_comparison_core.py',
    'scripts/check_island_growth_core.py',
    'tests/test_t5_models.py',
    'docs/sources/P48_T5_PROMOTION.json',
    'docs/sources/P48_T5_TOY_CONSTRUCTION.json',
    'docs/sources/P48_T5_CHECKER_CONSTRUCTION.json',
    'scripts/check_t5_sources.py',
)


def source_paths():
    proofs = sorted(str(p.relative_to(ROOT))
                    for folder in ('Cech', 'Island')
                    for p in (ROOT/'lean/SixBirdsBH/Access'/folder).rglob('*.lean'))
    proofs += ['lean/SixBirdsBH/Access/Cech.lean',
               'lean/SixBirdsBH/Access/IslandGrowth.lean']
    if len(proofs) != 16:
        raise ValueError(f'Expected exactly 16 P48 proof sources, found {len(proofs)}')
    names = list(COMMON_SOURCE_FILES) + proofs
    if len(names) != 31 or len(set(names)) != 31:
        raise ValueError('P48 source protocol requires 31 distinct paths')
    for name in names:
        if not (ROOT/name).is_file():
            raise FileNotFoundError(f'P48 source dependency is not staged: {name}')
    return names


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    # Validate the complete staged packet before producing any artifact.
    names = source_paths()
    payload = {
        'schema': 'finite-cech-comparison-v1',
        'support_relative': support_model(),
        'signed_comparison': comparison_model(),
        'scope': {
            'certificate_alone_full_T5': False,
            'physical_geometric_patch_recognition': False,
            'quantum_PSD_converse': False,
        },
    }
    base = ROOT/'certificates/cech_v1'
    base.mkdir(parents=True, exist_ok=True)
    target = base/'models.json'
    target.write_text(json.dumps(payload, indent=2, sort_keys=True)+'\n')
    manifest = {
        'sources': {name: sha(ROOT/name) for name in names},
        'artifacts': {str(target.relative_to(ROOT)): sha(target)},
    }
    (base/'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
    print('Generated exact support-relative and signed-comparison finite certificates.', flush=True)


if __name__ == '__main__':
    main()
