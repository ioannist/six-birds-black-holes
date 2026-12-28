"""Focused canonical ownership, exact-small-matrix and source-contract controls."""
from pathlib import Path
import ast
import copy
import sys
import pytest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from primary_clifford import audit,controls,dynamics,gaussian,producer,provenance,source_protocol,source_reference,sources
from six_birds_bh.stabilizer import Pauli


def test_arithmetic_body_ownership_matches_frozen_origins():
    names=source_protocol.numerical_sources()
    assert 'scripts/primary_clifford/dynamics.py' in names
    assert not any('_EXPECTED.json' in name for name in names)


def test_historical_metadata_adapter_changes_only_metadata():
    header=provenance.historical_header()
    science={'schema':header['schema'],'scope':header['scope'],'metadata':{'producer':provenance.PRODUCER},
             'groups':[],'fixtures':[],'matrix_pool':{},'access_pool':{},'controls':{}}
    adapted=provenance.historical_recipe_view(science)
    assert adapted['metadata']==header['metadata']
    assert science['metadata']=={'producer':provenance.PRODUCER}
    assert adapted['metadata']['producer']!=provenance.PRODUCER
    assert all(adapted[name] is science[name] for name in science if name!='metadata')


def test_historical_adapter_does_not_hide_expanded_scope():
    header=provenance.historical_header()
    payload=dict(header,groups=[],fixtures=[],matrix_pool={},access_pool={},controls={})
    payload['scope']=dict(payload['scope'],all_n_uniform_sampler=True)
    with pytest.raises(ValueError,match='scope'):provenance.historical_recipe_view(payload)


@pytest.mark.parametrize('text',['{"x":1,"x":2}','{"p":{"x":1,"x":2}}',
                                  '{"x":1.25}','{"x":NaN}','{"x":Infinity}'])
def test_real_scientific_parser_rejects_ambiguous_scalars(text):
    with pytest.raises(audit.g.AuditError):audit.parse(text)


@pytest.mark.parametrize('actual,expected',[(True,1),({'x':1,'extra':2},{'x':1}),
                                             ({'x':[1]},{'x':[1,2]})])
def test_real_comparator_enforces_types_and_closed_fields(actual,expected):
    with pytest.raises(audit.g.AuditError):audit.g.compare(actual,expected,'$test')


def test_empty_hole_is_one_actual_channel():
    group=producer.make_group(0)
    native=source_reference.class_matrices(0)
    assert group['classes']==[{'frame':[],'word':[]}]
    assert group['transitions']==[[]] and group['uniform_class_weight']=='1'
    assert native==[((),(((1,0),),),1)]


def test_one_wire_packed_census_matches_independent_native_matrices():
    packed=producer.make_group(1)
    actual=source_reference.class_matrices(1)
    dense_frames=[[{'x':x,'z':z,'phase':p} for x,z,p in frame] for frame,_,_ in actual]
    assert [row['frame'] for row in packed['classes']]==dense_frames
    assert len(actual)==24 and packed['uniform_class_weight']=='1/24'


@pytest.mark.parametrize('gate',['h','s'])
def test_signed_Y_conjugation_uses_actual_complex_matrix(gate):
    native=gaussian.left_gate(dynamics.identity_matrix(1),(gate,0))
    raw_image=gaussian.image(native,1,1,gaussian.normalization(native))
    expected=tuple(tuple(gaussian.mul((0,1),entry) for entry in row) for row in raw_image)
    image=Pauli(1,1,1).conjugate(gate,[0])
    assert gaussian.pauli(1,image.x,image.z,image.phase)==expected


def test_literal_phase_control_keeps_eighth_root_scalar():
    result=controls.phase_control({1:source_reference.class_matrices(1)},[])
    assert result['central_phase_power8']==1
    assert result['word']==[0,1]*3 and result['omitted_from_uniform_class_multiplicity'] is True


def test_formation_environment_is_part_of_the_actual_complement():
    native=controls.native_word(2,[('h',1),('cx',0,1),('h',1)])
    ket,norm=sources.source(2,1,native,gaussian.normalization(native),quantum=True,purified=True)
    ref=sources.reduced(ket,norm,(2,))
    hole=sources.reduced(ket,norm,(1,));hole_ef=sources.reduced(ket,norm,(1,3))
    assert sources.reduced(ket,norm,(2,1))==sources.little_tensor(ref,hole)
    assert sources.reduced(ket,norm,(2,1,3))!=sources.little_tensor(ref,hole_ef)


@pytest.mark.parametrize('quantum',[False,True])
def test_total_terminal_kernel_preserves_current_entropy(quantum):
    assert dynamics.successor(2,2,2,quantum,False)==2
    assert dynamics.successor(2,2,2,quantum,True)==2


def test_hidden_schedule_entropy_is_computed_from_counts():
    law=dynamics.entropy_law([[0,0,0],[0,1,0]],3,2,0,False)
    assert law['hidden_schedule_cd_nats'][0]['loss_nats']=={'unit':'nats','prime_coefficients':{'2':'1'}}
    assert law['known_instance_cd_nats'][0]['loss_nats']['prime_coefficients']=={}
    assert law['integer_process']['denominator']==6
    assert law['supported_rows'][-1]['next']==[{'value':0,'probability':'1'}]


def test_fresh_default_requires_independent_source_construction(monkeypatch):
    class FreshSourceReached(Exception):pass
    def fresh():raise FreshSourceReached
    def deny_raw_answers(path,*args,**kwargs):
        if '_EXPECTED.json' in str(path) or str(path).endswith('P92_UNIFORM_CLIFFORD_MODELS.json'):
            raise AssertionError('raw answer file used as numerical authority')
        return original_open(path,*args,**kwargs)
    original_open=Path.open
    monkeypatch.setattr(Path,'open',deny_raw_answers)
    monkeypatch.setattr(source_reference,'construct_sources',fresh)
    audit.expected.cache_clear()
    with pytest.raises(FreshSourceReached):audit.expected()
    audit.expected.cache_clear()


def test_missing_proper_report_never_passes_default_gate(monkeypatch):
    for name in ['PROMOTION','SELECTION','BUILD']:
        monkeypatch.setattr(source_protocol,name,'docs/sources/P116_INTENTIONALLY_ABSENT_'+name+'.json')
    with pytest.raises(ValueError,match='pending'):source_protocol.proper_sources(True)
    assert source_protocol.proper_sources(False)==(set(),False)


def test_checker_import_boundary_excludes_producer_and_packed_helpers():
    base=ROOT/'scripts/primary_clifford'
    for path in base.glob('*.py'):
        if path.name=='producer.py':continue
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node,ast.ImportFrom):
                assert node.module is None or not node.module.startswith(('P92_','P93_','P106_','P107_','P109_','six_birds_bh'))
                assert not any(alias.name=='producer' for alias in node.names)
            elif isinstance(node,ast.Import):
                assert not any(alias.name.startswith(('P92_','P93_','P106_','P107_','P109_','six_birds_bh')) for alias in node.names)


def test_source_paths_reject_resolved_symlink_escape(tmp_path,monkeypatch):
    directory=tmp_path/'repository';directory.mkdir()
    outside=tmp_path/'outside.py';outside.write_text('x=1\n')
    (directory/'escape.py').symlink_to(outside)
    monkeypatch.setattr(source_protocol,'ROOT',directory)
    with pytest.raises(ValueError,match='resolved'):source_protocol.safe('escape.py')
