"""Focused owned partial-cut certificate, provenance and baseline-API guards."""
import ast
import copy
import importlib
import json
import sys
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
C=importlib.import_module('check_partial_cut_decoder_models')
CORE=importlib.import_module('check_partial_cut_decoder_core')
S=importlib.import_module('check_partial_cut_decoder_sources')
BASE=ROOT/'certificates/partial_cut_decoders_v1'
def payload():return C.read_json(BASE/'models.json')
def manifest():return C.read_json(BASE/'manifest.json')

def test_owned_numerical_payload_and_frozen_science():
    d=payload();C.audit(d)
    raw=C.read_json(ROOT/'review/exploration/P62_MULTI_ANCILLA_MODELS.json')
    CORE.compare_typed(d['decoder_family']['cases'],raw['cases'],'$.cases')
    CORE.compare_typed(d['decoder_family']['controls'],raw['controls'],'$.controls')
    CORE.compare_typed(d['decoder_family']['scope'],raw['scope'],'$.scope')

def test_byte_engine_and_all_original_function_bodies():S.verify_numerical(require_protocol=False)
def test_all_41_source_relocations_without_build_or_private_exports():S.verify_promotion(require_build=False)

def test_original_scientific_corruptions_and_parser_baseline_guards():
    m=payload()['decoder_family']
    assert len(C.mutation_checks(m))==37
    assert len(C.parser_and_baseline_guards(m))==9

def test_public_mutation_api_rejects_bad_baseline_before_experiments():
    m=payload()['decoder_family'];m['metadata']['source_clock']='bad baseline no mutation repairs'
    with pytest.raises(ValueError,match=r'^\$\.metadata\.source_clock:'):C.mutation_checks(m)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_outer_overclaim_rejected(flag):
    d=payload();d['scope'][flag]=True
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('flag',C.SCOPE)
def test_outer_integer_zero_is_not_boolean_false(flag):
    d=payload();d['scope'][flag]=0
    with pytest.raises(ValueError):C.audit(d)

def test_owned_independent_engine_has_no_producer_import_or_dynamic_execution():
    tree=ast.parse((ROOT/'scripts/check_partial_cut_decoder_core.py').read_text())
    imported=[]
    for n in ast.walk(tree):
        if isinstance(n,ast.Import):imported.extend(a.name for a in n.names)
        elif isinstance(n,ast.ImportFrom):imported.append(n.module or '')
        elif isinstance(n,ast.Call) and isinstance(n.func,ast.Name):assert n.func.id not in {'exec','eval','compile','__import__'}
    assert 'sympy' in imported
    assert not any(any(tag in name for tag in ('six_birds_bh','P54','P58','P62')) for name in imported)

def test_owned_producer_uses_owned_package_not_dynamic_raw_loader():
    tree=ast.parse((ROOT/'src/six_birds_bh/partial_cut_decoders.py').read_text())
    imports=[(n.module,[a.name for a in n.names]) for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    assert ('six_birds_bh',['partial_cut_arithmetic']) in imports
    assert not any(isinstance(n,ast.Import) and any(a.name.startswith('importlib') for a in n.names) for n in ast.walk(tree))

def test_source_validation_reopens_no_private_or_sibling_data(monkeypatch):
    opened=[];original=Path.open
    def guarded(path,*args,**kwargs):
        resolved=path.resolve()
        assert resolved.is_relative_to(ROOT),resolved
        opened.append(str(resolved.relative_to(ROOT)))
        return original(path,*args,**kwargs)
    monkeypatch.setattr(Path,'open',guarded)
    complete=(ROOT/C.BUILD).is_file()
    S.verify_promotion(require_build=complete);S.verify_numerical(require_protocol=complete)
    assert opened and not any(p.startswith('/tmp') for p in opened)

def test_finite_empty_diary_boundary_is_explicit():
    cases=payload()['decoder_family']['cases'];empty=cases[0]
    assert empty['diary_wires']==0 and empty['radiation_order']==[]
    assert empty['classical']['measurement_rounds']==0
    assert all(c['diary_wires']>0 for c in cases[1:])
    assert payload()['scope']['generic_empty_diary_measurement_price_claim'] is False

# These checks require the separately completed actual proper owned terminals.
def test_final_owned_build_source_and_exact_manifest():
    S.verify_promotion();S.verify_numerical();C.check_manifest(manifest())

@pytest.mark.parametrize('source',[
 'scripts/check_partial_cut_decoder_core.py','src/six_birds_bh/partial_cut_arithmetic.py',
 'review/exploration/P69_MULTI_ANCILLA_REVIEW.md','review/execution/P71_OWNED_BUILD_CHECK.json',
 'lean/SixBirdsBH/Decoding/PartialCutCoherentCompiler.lean',
 'lean/SixBirdsBH/Decoding/NativeClassicalOutput/Return.lean'])
def test_final_missing_necessary_source_rejected(source):
    d=manifest();del d['sources'][source]
    with pytest.raises(ValueError):C.check_manifest(d)

def test_final_changed_bound_source_digest_rejected():
    d=manifest();d['sources']['scripts/check_partial_cut_decoder_core.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)

def test_final_unknown_source_or_missing_artifact_rejected():
    d=manifest();d['sources']['invented.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)
    d=manifest();d['artifacts']={}
    with pytest.raises(ValueError):C.check_manifest(d)
