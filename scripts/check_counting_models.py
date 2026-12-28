#!/usr/bin/env python3
"""Independently check finite common-carrier counting and source bindings."""
import hashlib
from pathlib import Path
from check_counting_core import audit as core_audit, mutation_checks, read_json

ROOT = Path(__file__).resolve().parents[1]
SCOPE = ('certificate_alone_full_C3','asymptotic_complexity','all_label_native_compilation',
         'approximate_counting_theorem','full_goal_complete')
PROOF_NAMES = ('CORE','PERMUTATIONS','ADMISSIBLE','FIDELITY','FORMATION','RUN_BRIDGE',
               'NATIVE_ZERO','NATIVE_SOURCE','NATIVE_COUNT','REFERENCE','NATIVE_CNOT',
               'NATIVE_REDUCTION','NATIVE_READOUT','PROJECTED_CLASSICAL')
TARGETS = ('Core','Permutations','Admissible','Fidelity','Formation','RunBridge',
           'NativeZero','Source','NativeCount','Reference','CNOT','Reduction','Readout')
NONPROOF_SOURCES = (
    'src/six_birds_bh/counting.py','scripts/run_counting_models.py',
    'scripts/check_counting_models.py','scripts/check_counting_core.py',
    'scripts/check_counting_sources.py','tests/test_counting_models.py',
    'docs/sources/P50_PROMOTION.json','docs/sources/P50_COUNT_TOY_CONSTRUCTION.json',
    'docs/sources/P50_COUNT_CHECKER_CONSTRUCTION.json',
    'review/exploration/P50_COUNT_MODELS.py','review/exploration/P50_COUNT_AUDIT.py',
    'review/exploration/P50_COUNT_MODELS.json','review/exploration/P50_COUNT_AUDIT.json',
    'review/exploration/P50_COUNT_PACKET_CHECKPOINT.json',
    'review/exploration/P50_COUNT_ROOT_PROOF_CHECK.py',
    'review/exploration/P50_COUNT_ROOT_PROOF_CHECK.json',
    'review/exploration/P50_COUNT_ACCEPTANCE_CHECKPOINT.json','review/execution/P50_STAGE.py',
)


def expected_pairs():
    return {**{f'review/exploration/P50_COUNT_{name}.lean':
        f'lean/SixBirdsBH/Decoding/Counting/{target}.lean'
        for name,target in zip(PROOF_NAMES[:-1],TARGETS)},
        'review/exploration/P50_COUNT_PROJECTED_CLASSICAL.lean':
        'lean/SixBirdsBH/Decoding/Counting.lean'}


def required_sources():
    promotion = read_json(ROOT/'docs/sources/P50_PROMOTION.json')
    rows = promotion['files']
    if type(rows) is not list or len(rows) != 14:
        raise ValueError('fourteen proof relocations required')
    pairs = expected_pairs()
    if len({r['source'] for r in rows}) != 14 or {r['source']:r['target'] for r in rows} != pairs:
        raise ValueError('exact raw/owned counting proof pairs')
    names = set(NONPROOF_SOURCES)
    names.update(pairs)
    names.update(pairs.values())
    names.update(f'review/exploration/P50_COUNT_{name}_CHECK.json' for name in PROOF_NAMES)
    if len(names) != 60:
        raise ValueError('complete sixty-source protocol')
    return names


def audit(data):
    if type(data) is not dict or set(data) != {'schema','counted_family','scope'}:
        raise ValueError('closed counting outer schema')
    if type(data['schema']) is not str or data['schema'] != 'finite-common-carrier-counting-v1':
        raise ValueError('counting schema version')
    scope = data['scope']
    if type(scope) is not dict or set(scope) != set(SCOPE) or any(type(scope[k]) is not bool or scope[k] for k in SCOPE):
        raise ValueError('finite counting scope overclaim')
    return core_audit(data['counted_family'])


def check_manifest(data, artifact='certificates/counting_v1/models.json'):
    if type(data) is not dict or set(data) != {'sources','artifacts'}:
        raise ValueError('closed counting manifest')
    if type(data['sources']) is not dict or set(data['sources']) != required_sources():
        raise ValueError('exact counting source coverage')
    if type(data['artifacts']) is not dict or set(data['artifacts']) != {artifact}:
        raise ValueError('exact counting artifact coverage')
    for name,digest in {**data['sources'],**data['artifacts']}.items():
        if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != digest:
            raise ValueError('source/artifact hash: '+name)


def main():
    base = ROOT/'certificates/counting_v1'
    data = read_json(base/'models.json')
    audit(data)
    check_manifest(read_json(base/'manifest.json'))
    rejected = mutation_checks(data['counted_family'])
    print(f'PASS: exact common-carrier source/classical/coherent counting; sixty-source manifest; {len(rejected)} corruptions rejected.')


if __name__ == '__main__':
    main()
