#!/usr/bin/env python3
"""Typed standalone finite two-coordinate certificate and local source protocol."""
import hashlib
import json
from pathlib import Path
from check_two_coordinate_core import (audit as core_audit,mutation_checks,
    parser_and_baseline_guards,strict_load,unique_pairs,reject_float)
ROOT=Path(__file__).resolve().parents[1]
SCOPE=('certificate_alone_proves_two_coordinate_theorem','full_goal_complete',
       'physical_black_hole_identification','cross_criterion_cost_ratio','all_n_proof_from_enumeration')
PROMOTION='docs/sources/P80_TWO_COORD_PROMOTION.json'
BUILD='review/execution/P80_OWNED_BUILD_CHECK.json'
TOY='docs/sources/P83_TWO_COORD_TOY_CONSTRUCTION.json'
CHECKER='docs/sources/P83_TWO_COORD_CHECKER_CONSTRUCTION.json'
EXPECTED_PAIRS={
 'review/exploration/P77_TWO_COORD_PREDICTION.lean':'lean/SixBirdsBH/Recovery/TwoCoordinate/Prediction.lean',
 'review/exploration/P77_TWO_COORD_ADVICE.lean':'lean/SixBirdsBH/Recovery/TwoCoordinate/Advice.lean',
 'review/exploration/P77_TWO_COORD_BUDGETS.lean':'lean/SixBirdsBH/Recovery/TwoCoordinate/Budgets.lean',
 'review/exploration/P77_TWO_COORD_INSTANCE.lean':'lean/SixBirdsBH/Recovery/TwoCoordinate/Instance.lean',
 'review/exploration/P77_TWO_COORD_RETURN.lean':'lean/SixBirdsBH/Recovery/TwoCoordinateRepair.lean',
}
NONPROOF_SOURCES=(
 'src/six_birds_bh/__init__.py','src/six_birds_bh/partial_cut_arithmetic.py','src/six_birds_bh/two_coordinate_repair.py',
 'scripts/run_two_coordinate_models.py','scripts/check_two_coordinate_core.py','scripts/check_two_coordinate_matrix.py',
 'scripts/check_two_coordinate_models.py','scripts/check_two_coordinate_sources.py','tests/test_two_coordinate_models.py',
 TOY,CHECKER,PROMOTION,BUILD,'lean/lean-toolchain','review/execution/P83_STAGE_PYTHON.py',
 'review/execution/P83_FREEZE_PROTOCOL.py',
 'review/exploration/P77_TWO_COORD_NUMERIC_PROTOCOL.json','review/exploration/P77_TWO_COORD_NUMERIC_PRODUCER.py',
 'review/exploration/P77_TWO_COORD_NUMERIC_MODELS.json','review/exploration/P77_TWO_COORD_NUMERIC_RECEIPT.json',
 'review/exploration/P77_TWO_COORD_NUMERIC_VALIDATE.py','review/exploration/P77_TWO_COORD_NUMERIC_VALIDATE_v01.log',
 'review/exploration/P77_TWO_COORD_NUMERIC_PRODUCER_v01.log','review/exploration/P77_TWO_COORD_KERNEL_BUNDLE.json',
 'review/exploration/P79_TWO_COORD_MATRIX_ENGINE.py','review/exploration/P79_TWO_COORD_AUDIT.py',
 'review/exploration/P79_TWO_COORD_AUDIT.json','review/exploration/P79_TWO_COORD_EXPECTED_v01.json',
 'review/execution/P79_AUDIT_REPRODUCE.py','review/execution/P79_AUDIT_REPRODUCE_v01.log',
 'review/execution/P79_AUDIT_REPRODUCE_v01.json','review/exploration/P79_TWO_COORD_AUDIT_regenerated.json',
)

def read_authority_json(path):
    # Measured elapsed times in historical receipts may be finite floats.
    # Scientific payloads always use the stricter integer/rational parser.
    return json.loads(Path(path).read_text(),object_pairs_hook=unique_pairs,parse_constant=reject_float)
read_json=strict_load

def promotion():
    p=read_authority_json(ROOT/PROMOTION)
    if p.get('module_count')!=5 or p.get('curated_root_count')!=35 or {r['source']:r['target'] for r in p['files']}!=EXPECTED_PAIRS:
        raise ValueError('exact five proof owners / thirty-five curated roots')
    if len(p['files'])!=5:raise ValueError('five unique proof leaves')
    return p

def required_sources():
    p=promotion();names=set(NONPROOF_SOURCES)|set(EXPECTED_PAIRS)|set(EXPECTED_PAIRS.values())
    names.add(p['staging_script']);names.update(p['frozen_evidence'])
    for row in p['files']:
        names.update([row['source_receipt'],row['raw_log']]);names.update(row['direct_import_sources'])
    build=read_authority_json(ROOT/BUILD)
    if len(build.get('modules',[]))!=5:raise ValueError('proper five-target build required')
    names.update(r['log'] for r in build['modules'])
    historical=read_authority_json(ROOT/'review/execution/P79_AUDIT_REPRODUCE_v01.json')
    names.update(historical['source_bindings'])
    names.update([historical['log'],historical['original_report'],historical['regenerated_report']])
    # Review/archive evidence is data only; no raw checker or compiler runs.
    for doc in [TOY,CHECKER]:
        d=read_authority_json(ROOT/doc);names.update(d['frozen_review_evidence'])
    for name in names:
        if Path(name).is_absolute() or '..' in Path(name).parts or name.startswith('lean/.lake/'):
            raise ValueError('only immutable repo-relative source evidence')
        if not (ROOT/name).is_file():raise ValueError('missing source '+name)
    return names

def audit(data):
    if type(data) is not dict or set(data)!={'schema','two_coordinate_family','scope'}:raise ValueError('closed two-coordinate wrapper')
    if type(data['schema']) is not str or data['schema']!='finite-two-coordinate-v1':raise ValueError('two-coordinate wrapper version')
    scope=data['scope']
    if type(scope) is not dict or set(scope)!=set(SCOPE) or any(type(scope[k]) is not bool or scope[k] for k in SCOPE):
        raise ValueError('typed false two-coordinate scope flags')
    return core_audit(data['two_coordinate_family'])

def check_manifest(data,artifact='certificates/two_coordinate_v1/models.json'):
    if type(data) is not dict or set(data)!={'sources','artifacts'}:raise ValueError('closed two-coordinate manifest')
    if type(data['sources']) is not dict or set(data['sources'])!=required_sources():raise ValueError('complete exact two-coordinate source protocol')
    if type(data['artifacts']) is not dict or set(data['artifacts'])!={artifact}:raise ValueError('exact two-coordinate artifact set')
    for name,digest in {**data['sources'],**data['artifacts']}.items():
        if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('source/artifact SHA: '+name)

def main():
    base=ROOT/'certificates/two_coordinate_v1';data=read_json(base/'models.json')
    audit(data);check_manifest(read_json(base/'manifest.json'))
    n=len(mutation_checks(data['two_coordinate_family']));g=len(parser_and_baseline_guards(data['two_coordinate_family']))
    print(f'PASS: finite two-coordinate construction; {len(required_sources())} sources; {n} scientific +{g} parser/baseline guards; generic proof separate.')
if __name__=='__main__':main()
