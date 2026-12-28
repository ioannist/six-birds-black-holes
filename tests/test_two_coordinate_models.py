"""Meaningful wrapper/provenance/type and supplied-baseline regressions."""
import ast
import copy
import importlib
import json
import sys
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
C=importlib.import_module('check_two_coordinate_models')
CORE=importlib.import_module('check_two_coordinate_core')
S=importlib.import_module('check_two_coordinate_sources')
BASE=ROOT/'certificates/two_coordinate_v1'
def payload():return C.read_json(BASE/'models.json')
def manifest():return C.read_json(BASE/'manifest.json')

def test_owned_payload_preserves_frozen_sources_science_and_controls():
    value=payload();C.audit(value)
    raw=C.read_json(ROOT/'review/exploration/P77_TWO_COORD_NUMERIC_MODELS.json')
    for name in ['schema','conventions','fixtures','controls']:
        CORE.compare(value['two_coordinate_family'][name],raw[name],'$.'+name)
    owned_meta=copy.deepcopy(value['two_coordinate_family']['metadata'])
    owned_meta['producer_sha256']=raw['metadata']['producer_sha256']
    CORE.compare(owned_meta,raw['metadata'],'$.metadata')

def test_exact_five_proof_owners_and_actual_proper_terminals():S.verify_promotion()
def test_original_scientific_function_bodies_and_independent_engine():S.verify_numerical()

def test_all_45_scientific_corruptions_and_10_parser_baseline_guards():
    m=payload()['two_coordinate_family']
    assert len(C.mutation_checks(m))==45
    assert len(C.parser_and_baseline_guards(m))==10

def test_public_mutation_api_checks_supplied_baseline_before_experiments():
    m=payload()['two_coordinate_family'];m['metadata']['producer_sha256']='0'*64
    with pytest.raises(ValueError,match=r'^\$\.metadata\.producer_sha256:'):C.mutation_checks(m)

@pytest.mark.parametrize('flag',C.SCOPE)
@pytest.mark.parametrize('value',[True,0,None])
def test_scope_overclaim_and_nonboolean_false_rejected(flag,value):
    d=payload();d['scope'][flag]=value
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('change',[
 lambda d:d.update(extra=True),lambda d:d.pop('two_coordinate_family'),
 lambda d:d.update(schema='finite-partial-cut-decoders-v1'),
 lambda d:d['scope'].update(extra_scope=False)])
def test_outer_closed_schema_and_wrong_family_rejected(change):
    d=payload();change(d)
    with pytest.raises(ValueError):C.audit(d)

@pytest.mark.parametrize('text',['{"schema":0,"schema":1}','{"value":1.0}','{"value":Infinity}'])
def test_outer_parser_retains_strict_json_guards(text):
    with pytest.raises(ValueError):CORE.strict_parse(text)

def test_source_validation_needs_no_private_exports_or_sibling_paths(monkeypatch):
    original=Path.open;opened=[]
    def guarded(path,*args,**kwargs):
        resolved=path.resolve();assert resolved.is_relative_to(ROOT),resolved
        assert not resolved.is_relative_to(ROOT/'lean/.lake'),resolved
        opened.append(str(resolved.relative_to(ROOT)))
        return original(path,*args,**kwargs)
    monkeypatch.setattr(Path,'open',guarded)
    S.verify_promotion();S.verify_numerical()
    assert opened

def test_independent_matrix_and_core_import_boundary():
    for path in ['scripts/check_two_coordinate_matrix.py','scripts/check_two_coordinate_core.py']:
        tree=ast.parse((ROOT/path).read_text());names=[]
        for n in ast.walk(tree):
            if isinstance(n,ast.Import):names.extend(a.name for a in n.names)
            elif isinstance(n,ast.ImportFrom):names.append(n.module or '')
            elif isinstance(n,ast.Call) and isinstance(n.func,ast.Name):assert n.func.id not in {'exec','eval','compile','__import__'}
        assert 'sympy' in names
        assert not any(any(tag in name for tag in ['six_birds_bh','P77','P79']) for name in names)

def test_producer_uses_owned_arithmetic_package_and_only_declared_primitives():
    tree=ast.parse((ROOT/'src/six_birds_bh/two_coordinate_repair.py').read_text())
    imports=[(n.module,[a.name for a in n.names]) for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    assert ('six_birds_bh',['partial_cut_arithmetic']) in imports
    assert not any(isinstance(n,ast.Import) and any(a.name.startswith('importlib') for a in n.names) for n in ast.walk(tree))
    assert {n.attr for n in ast.walk(tree) if isinstance(n,ast.Attribute) and isinstance(n.value,ast.Name) and n.value.id=='a'}<={'ZERO','ONE','add','mul','neg','conj','apply_word','reduced'}

def test_manifest_full_source_and_artifact_bindings():C.check_manifest(manifest())

@pytest.mark.parametrize('source',[
 'scripts/check_two_coordinate_core.py','scripts/check_two_coordinate_matrix.py',
 'review/exploration/P77_TWO_COORD_NUMERIC_PROTOCOL.json',
 'review/execution/P80_OWNED_BUILD_CHECK.json',
 'lean/SixBirdsBH/Recovery/TwoCoordinateRepair.lean',
 'lean/SixBirdsBH/Recovery/TwoCoordinate/Advice.lean'])
def test_manifest_missing_necessary_source_rejected(source):
    d=manifest();del d['sources'][source]
    with pytest.raises(ValueError):C.check_manifest(d)

def test_manifest_changed_digest_unknown_source_or_missing_artifact_rejected():
    d=manifest();d['sources']['scripts/check_two_coordinate_matrix.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)
    d=manifest();d['sources']['invented.py']='0'*64
    with pytest.raises(ValueError):C.check_manifest(d)
    d=manifest();d['artifacts']={}
    with pytest.raises(ValueError):C.check_manifest(d)
