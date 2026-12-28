#!/usr/bin/env python3
"""Closed finite status certificate and exact source/artifact protocol."""
import hashlib
import json
from pathlib import Path
from check_status_core import audit as core_audit, corruptions, expected, AuditError

ROOT=Path(__file__).resolve().parents[1]
SCOPE=('certificate_alone_full_C','primary_Clifford_no_code_example',
       'approximate_no_code_exclusion','gate_depth_lower_bound','full_goal_complete')
PROOF_NAMES=('STATUS_CORE','NONORTHOGONAL','READOUT','SOURCE','SOURCE_NATIVE','SOURCE_WORD',
             'NATIVE_LANGUAGE','HIDDEN_SOURCE','HADAMARD_SOURCE','ORIGINAL_HIDDEN','STATUS_ASSEMBLY')
TARGETS=('Status/Core','Status/Nonorthogonal','Status/Readout','Status/Source','Status/SourceNative',
         'Status/SourceWord','Status/NativeLanguage','Status/HiddenSource','Status/HadamardSource',
         'Status/OriginalHidden','Statuses')
NONPROOF_SOURCES=(
 'src/six_birds_bh/statuses.py','scripts/run_status_models.py','scripts/check_status_core.py',
 'scripts/check_status_models.py','scripts/check_status_sources.py','tests/test_status_models.py',
 'docs/sources/P51_STATUS_TOY_CONSTRUCTION.json','docs/sources/P51_STATUS_CHECKER_CONSTRUCTION.json',
 'docs/sources/P51_PROMOTION.json','review/execution/P51_STAGE.py',
 'review/execution/P51_OWNED_BUILD_CHECK.json',
 'review/exploration/P51_STATUS_MODELS.py','review/exploration/P51_STATUS_MODELS.json',
 'review/exploration/P51_STATUS_AUDIT.py','review/exploration/P51_STATUS_AUDIT.json',
 'review/exploration/P51_IMPLEMENTATION_CHECKPOINT.json',
 'review/exploration/P51_STATUS_ACCEPTANCE_CHECKPOINT.json',
 'review/exploration/P51_STATUS_ACCEPTANCE.md',
 'review/exploration/P51_CHANNEL_SOURCE_SELECTION.json','review/exploration/P51_STATUS_BINDINGS.json',
 'review/exploration/P51_ROOT_ACCEPTANCE_CHECK.py','review/exploration/P51_ROOT_ACCEPTANCE_CHECK.json',
 'review/exploration/P51_ROOT_PROOF_CHECK.json',
 'review/P51_STATUS_PROOF_REVIEW.md','review/P51_STATUS_INDEPENDENT_REVIEW.md',
 'review/P51_STATUS_MODEL_REVIEW.md',
)

def read_json(path):
    def object_hook(pairs):
        out={}
        for k,v in pairs:
            if k in out:raise ValueError('duplicate JSON field: '+k)
            out[k]=v
        return out
    def reject(x):raise ValueError('nonfinite JSON constant: '+x)
    return json.loads(Path(path).read_text(),object_pairs_hook=object_hook,parse_constant=reject)

def expected_pairs():
    return {f'review/exploration/P51_{n}.lean':f'lean/SixBirdsBH/Decoding/{t}.lean'
            for n,t in zip(PROOF_NAMES,TARGETS)}

def required_sources():
    p=read_json(ROOT/'docs/sources/P51_PROMOTION.json')
    pairs=expected_pairs()
    if type(p['files']) is not list or len(p['files'])!=11 or {r['source']:r['target'] for r in p['files']}!=pairs:
        raise ValueError('exact eleven raw/owned proof pairs')
    deps=read_json(ROOT/'review/exploration/P51_STATUS_BINDINGS.json')['existing_owned_dependencies']
    if type(deps) is not dict or len(deps)!=9 or any(not n.startswith('lean/') for n in deps):
        raise ValueError('nine original owned dependency bindings')
    names=set(NONPROOF_SOURCES)|set(pairs)|set(pairs.values())|set(deps)
    names.update(f'review/exploration/P51_{n}_CHECK.json' for n in PROOF_NAMES)
    return names

def audit(data):
    if type(data) is not dict or set(data)!={'schema','status_family','scope'}:
        raise ValueError('closed native status wrapper')
    if type(data['schema']) is not str or data['schema']!='finite-native-status-models-v1':
        raise ValueError('native status wrapper version')
    scope=data['scope']
    if type(scope) is not dict or set(scope)!=set(SCOPE) or any(type(scope[k]) is not bool or scope[k] for k in SCOPE):
        raise ValueError('status scope overclaim or untyped flag')
    return core_audit(data['status_family'])

def check_manifest(data,artifact='certificates/statuses_v1/models.json'):
    if type(data) is not dict or set(data)!={'sources','artifacts'}:
        raise ValueError('closed status manifest')
    if type(data['sources']) is not dict or set(data['sources'])!=required_sources():
        raise ValueError('exact status source coverage')
    if type(data['artifacts']) is not dict or set(data['artifacts'])!={artifact}:
        raise ValueError('exact status artifact coverage')
    for name,digest in {**data['sources'],**data['artifacts']}.items():
        if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('source/artifact hash: '+name)

def mutation_checks(model):
    core_audit(model)
    return corruptions(model,expected())

def main():
    base=ROOT/'certificates/statuses_v1'
    data=read_json(base/'models.json');audit(data)
    check_manifest(read_json(base/'manifest.json'))
    tests=mutation_checks(data['status_family'])
    print(f'PASS: four actual native exact-classical statuses; {len(required_sources())} bound sources; {len(tests)} corruptions rejected.')

if __name__=='__main__':main()
