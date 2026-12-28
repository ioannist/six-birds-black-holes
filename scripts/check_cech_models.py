#!/usr/bin/env python3
"""Check the exact finite support/comparison bundle and its source manifest.

The arithmetic cores are independent of the producers. The finite certificate
does not by itself establish a Lean result, physical patch geometry or full T5.
"""
import argparse
import hashlib
import json
from pathlib import Path

from check_cech_support_core import audit as audit_support
from check_cech_comparison_core import audit as audit_comparison

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'certificates/cech_v1'
SCOPE = {
    'certificate_alone_full_T5': False,
    'physical_geometric_patch_recognition': False,
    'quantum_PSD_converse': False,
}
SOURCE_PATHS = frozenset({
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
    'scripts/check_t5_sources.py',
    'tests/test_t5_models.py',
    'docs/sources/P48_T5_PROMOTION.json',
    'docs/sources/P48_T5_TOY_CONSTRUCTION.json',
    'docs/sources/P48_T5_CHECKER_CONSTRUCTION.json',
    'lean/SixBirdsBH/Access/Cech/Support/Core.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Positive.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Quantum.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Restrictions.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Law.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Forest.lean',
    'lean/SixBirdsBH/Access/Cech/Support/Endpoints.lean',
    'lean/SixBirdsBH/Access/Cech/Comparison.lean',
    'lean/SixBirdsBH/Access/Cech/Numbers.lean',
    'lean/SixBirdsBH/Access/Cech/Presheaf.lean',
    'lean/SixBirdsBH/Access/Cech/Return.lean',
    'lean/SixBirdsBH/Access/Island/Core.lean',
    'lean/SixBirdsBH/Access/Island/Code.lean',
    'lean/SixBirdsBH/Access/Island/Controls.lean',
    'lean/SixBirdsBH/Access/Cech.lean',
    'lean/SixBirdsBH/Access/IslandGrowth.lean',
})


def require(condition, message):
    if not condition:
        raise ValueError(message)


def closed_record(value, keys, label):
    require(type(value) is dict and set(value) == set(keys), 'exact '+label+' keys')


def check_scope(scope):
    closed_record(scope, SCOPE, 'outer scope')
    for key, expected in SCOPE.items():
        require(type(scope[key]) is bool and scope[key] is expected, 'outer scope flag: '+key)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key: '+key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique_object)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_manifest(manifest, artifact_relative):
    closed_record(manifest, {'sources', 'artifacts'}, 'manifest')
    sources = manifest['sources']
    closed_record(sources, SOURCE_PATHS, 'manifest source coverage')
    artifacts = manifest['artifacts']
    closed_record(artifacts, {artifact_relative}, 'manifest artifact coverage')
    for relative, expected in list(sources.items())+list(artifacts.items()):
        require(type(expected) is str and len(expected) == 64 and
                all(character in '0123456789abcdef' for character in expected),
                'manifest SHA256 type/encoding: '+relative)
        require(digest(ROOT/relative) == expected, 'current manifest hash: '+relative)


def audit(payload):
    closed_record(payload, {'schema', 'support_relative', 'signed_comparison', 'scope'}, 'Cech bundle')
    require(type(payload['schema']) is str and payload['schema'] == 'finite-cech-comparison-v1',
            'Cech outer schema')
    check_scope(payload['scope'])
    return {'support_relative': audit_support(payload['support_relative']),
            'signed_comparison': audit_comparison(payload['signed_comparison'])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--models', type=Path, default=BASE/'models.json')
    parser.add_argument('--manifest', type=Path, default=BASE/'manifest.json')
    args = parser.parse_args()
    counts = audit(read_json(args.models))
    require(args.models.resolve() == (BASE/'models.json').resolve(), 'manifest-bound Cech model path')
    check_manifest(read_json(args.manifest), 'certificates/cech_v1/models.json')
    print('PASS: independently reconstructed finite support and signed comparison models; '
          f'{len(SOURCE_PATHS)} current sources; '+json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
