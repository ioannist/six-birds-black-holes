"""Exact native status mathematics, access/resource boundaries and provenance."""
import ast
import copy
import importlib
import sys
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
C=importlib.import_module('check_status_models')
S=importlib.import_module('check_status_sources')
BASE=ROOT/'certificates/statuses_v1'
def payload():return C.read_json(BASE/'models.json')
def manifest():return C.read_json(BASE/'manifest.json')

def test_actual_status_source_channel_returns():C.audit(payload())
def test_complete_source_and_artifact_manifest():C.check_manifest(manifest())
def test_exact_owned_proof_relocations_and_numerical_provenance():
    S.verify_promotion();S.verify_numerical()
def test_valid_baseline_then_scientific_corruptions():
    m=payload()['status_family'];C.core_audit(m)
    assert len(C.mutation_checks(m))==16

def test_mutation_api_rejects_corrupt_baseline_before_testing_variants():
    # No mutation repairs this source binding; otherwise every variant would
    # fail for the same unrelated baseline error and mimic sixteen successes.
    model=payload()['status_family']
    model['metadata']['producer_sha256']='0'*64
    with pytest.raises(ValueError,match='producer_sha256'):
        C.mutation_checks(model)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_scope_overclaim_rejected(flag):
    d=payload();d['scope'][flag]=True
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_scope_integer_is_not_boolean(flag):
    d=payload();d['scope'][flag]=0
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('source',[
 'lean/SixBirdsBH/Decoding/Statuses.lean','lean/SixBirdsBH/Decoding/Status/Readout.lean',
 'review/exploration/P51_SOURCE_WORD.lean','review/exploration/P51_SOURCE_WORD_CHECK.json',
 'scripts/check_status_core.py','review/P51_STATUS_MODEL_REVIEW.md',
 'review/exploration/P51_ROOT_ACCEPTANCE_CHECK.json','review/execution/P51_OWNED_BUILD_CHECK.json',
 'docs/sources/P51_STATUS_CHECKER_CONSTRUCTION.json'])
def test_required_source_cannot_be_omitted(source):
    m=manifest();del m['sources'][source]
    with pytest.raises(ValueError):C.check_manifest(m)

def test_manifest_hash_corruption_rejected():
    m=manifest();m['sources']['scripts/check_status_core.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(m)

def test_manifest_extra_source_rejected():
    m=manifest();m['sources']['invented_source.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(m)

def test_duplicate_json_fields_rejected(tmp_path):
    p=tmp_path/'duplicate.json';p.write_text('{"scope":false,"scope":true}')
    with pytest.raises(ValueError):C.read_json(p)

@pytest.mark.parametrize('number',['NaN','Infinity','-Infinity'])
def test_nonfinite_json_rejected(tmp_path,number):
    p=tmp_path/'nonfinite.json';p.write_text('{"x":'+number+'}')
    with pytest.raises(ValueError):C.read_json(p)

def test_closed_wrapper_rejects_extra_conclusion():
    d=payload();d['general_Theorem_C']=True
    with pytest.raises(ValueError):C.audit(d)

def test_exact_rational_and_boolean_types():
    d=payload();d['status_family']['sources'][0]['qubits']=True
    with pytest.raises(ValueError):C.audit(d)
    d=payload();d['status_family']['x_decoder']['measurement_effects'][0][0][0][0]='2/4'
    with pytest.raises(ValueError):C.audit(d)

def test_no_quantum_density_description_read_access():
    d=payload();d['status_family']['scope']['zero_instruction_free_handler_can_read_quantum_density_description']=True
    with pytest.raises(ValueError):C.audit(d)

def test_nonorthogonal_source_is_secondary_ct_extension():
    m=payload()['status_family']
    assert m['sources'][1]['primary_Clifford_LegalSchedule'] is False
    assert m['sources'][1]['source_bill']['T_or_Tdg']==2

def test_x_measurement_one_instruction_zero_gate_depth():
    b=payload()['status_family']['x_decoder']['actual_bill']
    assert b=={'fresh_ancillas':0,'instructions':1,'gate_layers':0,'measurement_rounds':1,'T_count':0}

def test_actual_typed_complete_readout_keeps_zero_operators():
    ops=payload()['status_family']['x_decoder']['complete_readout_operators']
    zero=[[['0']*4 for _ in range(2)] for _ in range(2)]
    assert len(ops)==16 and sum(r['operator']==zero for r in ops)==12

def test_unknown_is_evidence_status_not_fifth_mathematical_status():
    m=payload()['status_family']
    assert len(m['mathematical_statuses'])==4
    assert m['epistemic_bounded_failure_control'][0]['same_limited_report']==m['epistemic_bounded_failure_control'][1]['same_limited_report']
    assert {r['actual_mathematical_status'] for r in m['epistemic_bounded_failure_control']}=={'overBudget','noCode'}

def test_independent_core_has_no_producer_or_symbolic_import():
    for n in ast.walk(ast.parse((ROOT/'scripts/check_status_core.py').read_text())):
        names=[a.name for a in n.names] if isinstance(n,ast.Import) else [n.module or ''] if isinstance(n,ast.ImportFrom) else []
        assert all('sympy' not in s and 'six_birds_bh' not in s and 'P51_STATUS_MODELS' not in s for s in names)
