"""Synthesis oracle actual-source correctness, currencies, and provenance."""
import ast
import importlib
import sys
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
C=importlib.import_module('check_synthesis_oracle_models')
S=importlib.import_module('check_synthesis_oracle_sources')
CORE=importlib.import_module('check_synthesis_oracle_core')
BASE=ROOT/'certificates/synthesis_oracle_v1'
def payload():return C.read_json(BASE/'models.json')
def manifest():return C.read_json(BASE/'manifest.json')

def test_actual_sources_oracle_and_sharp_protocols():C.audit(payload())
def test_complete_source_artifact_manifest():C.check_manifest(manifest())
def test_actual_proof_relocation_and_numerical_provenance():
    S.verify_promotion();S.verify_numerical()
def test_valid_baseline_before_all_scientific_corruptions():
    m=payload()['oracle_family'];CORE.audit(m)
    assert len(C.mutation_checks(m))==40
    assert len(C.parser_and_baseline_controls(m))==9

def test_mutation_API_refuses_stale_baseline():
    m=payload()['oracle_family'];m['metadata']['producer_sha256']='0'*64
    with pytest.raises(ValueError,match='producer_sha256'):C.mutation_checks(m)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_scope_overclaims_rejected(flag):
    d=payload();d['scope'][flag]=True
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_scope_zero_is_not_boolean_false(flag):
    d=payload();d['scope'][flag]=0
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('source',[
 'review/exploration/P53_SOURCE/ResourceAccessibility/Oracle/DecisionTree.lean',
 'review/exploration/P53_SOURCE/ResourceAccessibility/Search/OR.lean',
 'review/exploration/P53_ORACLE_NATIVE.lean','review/exploration/P53_ORACLE_TREE_CHECK.json',
 'lean/SixBirdsBH/Decoding/OracleSource/Oracle/DecisionTree.lean',
 'lean/SixBirdsBH/Decoding/SynthesisOracle.lean','lean/SixBirdsBH/Decoding/OracleQueries.lean',
 'lean/SixBirdsBH/Decoding/Counting.lean','review/exploration/P53_SOURCE/PRIMARY_RGAT5.tex',
 'review/execution/P53_OWNED_BUILD_CHECK.json','review/exploration/P53_SOURCE_CHECK.json',
 'review/exploration/P53_ROOT_PROOF_CHECK.json','review/P53_ORACLE_MODEL_REVIEW.md',
 'scripts/check_synthesis_oracle_core.py','docs/sources/P53_ORACLE_CHECKER_CONSTRUCTION.json'])
def test_any_necessary_source_omission_is_rejected(source):
    d=manifest();del d['sources'][source]
    with pytest.raises(ValueError):C.check_manifest(d)

def test_altered_source_digest_rejected():
    d=manifest();d['sources']['scripts/check_synthesis_oracle_core.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)

def test_extra_source_not_accepted_as_metadata():
    d=manifest();d['sources']['invented_source.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)

def test_wrong_artifact_protocol_rejected():
    d=manifest();d['artifacts']={}
    with pytest.raises(ValueError):C.check_manifest(d)

def test_duplicate_json_rejected(tmp_path):
    p=tmp_path/'duplicate.json';p.write_text('{"oracle_family":false,"oracle_family":true}')
    with pytest.raises(ValueError):C.read_json(p)

@pytest.mark.parametrize('constant',['NaN','Infinity','-Infinity'])
def test_nonfinite_json_rejected(tmp_path,constant):
    p=tmp_path/'bad.json';p.write_text('{"x":'+constant+'}')
    with pytest.raises(ValueError):C.read_json(p)

def test_bool_query_index_not_Fin_coordinate():
    t={'tag':'oracle','coordinate':False,'on_false':{'tag':'leaf','value':False},'on_true':{'tag':'leaf','value':True}}
    with pytest.raises(ValueError):CORE.parse_tree(t,2)

def test_bool_finder_output_not_Fin_index():
    with pytest.raises(ValueError):CORE.parse_tree({'tag':'leaf','value':True},2,True)

def test_noncanonical_rational_source_entry_rejected():
    d=payload();d['oracle_family']['actual_sources'][0]['source_gram'][0][0]='2/2'
    with pytest.raises(ValueError):C.audit(d)

def test_unknown_outer_scientific_conclusion_rejected():
    d=payload();d['quantum_runtime_lower_bound']=True
    with pytest.raises(ValueError):C.audit(d)

def test_actual_source_masks_are_supported_not_arbitrary():
    rows=payload()['oracle_family']['actual_mask_distribution']
    assert {tuple(r['mask']):r['source_count'] for r in rows}=={(False,False):16,(True,False):4,(False,True):4,(True,True):0}

def test_native_execution_still_has_one_final_measurement():
    c=payload()['oracle_family']['actual_counted_code_class']
    assert c['gate_prefix_budget']==0 and c['charged_postprocessor_budget']==0
    assert c['native_total_instructions']==c['measurement_rounds']==1

def test_repeated_two_queries_do_not_cover_two_coordinates():
    c=payload()['oracle_family']['controls']['repeated_query_does_not_cover']
    assert c['zero_run']['oracle_queries']==2 and c['distinct_queried_coordinates']==[0]
    assert c['zero_run']['transcript']==c['one_hot_run']['transcript']
    assert c['one_hot_run']['specification_satisfied'] is False

def test_zero_membership_mask_does_not_mean_no_larger_decoder():
    c=payload()['oracle_family']['controls']['zero_mask_is_not_unbounded_no_code']
    assert c['charged_postprocessor_cost']==5 and c['belongs_to_zero_postprocessor_budget_class'] is False
    assert all(r['handler_output']==r['original_diary'] for r in c['actual_original_rows'])

def test_empty_catalogue_has_no_positive_index_certificate():
    c=payload()['oracle_family']['generic_finite_scan_examples'][0]
    assert c['positive_certificate_type_empty'] is True and not c['supplied_positive_candidate_checks']
    assert all(s['worst_oracle_queries']==0 for s in c['scans'])

def test_finite_vocabulary_is_not_unbounded_authority():
    c=payload()['oracle_family']['finite_tree_vocabulary']
    assert [(v['tree_count'],v['exact_correct_count']) for v in c]==[(202,8),(885,12)]
    assert all(v['finite_depth_enumeration_proves_unbounded_lower_bound'] is False for v in c)

def test_producer_reads_only_frozen_local_files(monkeypatch):
    sys.path.insert(0,str(ROOT/'src'))
    producer=importlib.import_module('six_birds_bh.synthesis_oracle')
    original=Path.read_bytes
    def local_read(path):
        assert path.resolve().is_relative_to(ROOT),'unexpected live sibling read'
        return original(path)
    monkeypatch.setattr(Path,'read_bytes',local_read)
    assert producer.produce()==payload()['oracle_family']

def test_independent_core_never_imports_producer_or_SymPy():
    for node in ast.walk(ast.parse((ROOT/'scripts/check_synthesis_oracle_core.py').read_text())):
        names=[x.name for x in node.names] if isinstance(node,ast.Import) else [node.module or ''] if isinstance(node,ast.ImportFrom) else []
        assert all('sympy' not in name and 'six_birds_bh' not in name and 'P53_ORACLE_MODELS' not in name for name in names)
