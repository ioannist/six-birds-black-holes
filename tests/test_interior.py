"""Check the physical/description distinction and reject false T7 certificates."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import ast
import importlib.util
import json
import pytest
from six_birds_bh.interior import build_models

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/interior_v1'
spec=importlib.util.spec_from_file_location('interior_checker',ROOT/'scripts/check_interior_models.py')
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((BASE/'models.json').read_text())


def test_exact_reproduction_and_independent_checker(data):
    assert build_models()==data
    result=checker.check_payload(data)
    assert result['all_matrix_unit_returns']==16
    assert result['finite_center_packages']==6
    assert result['classical_complete_images']==4
    tree=ast.parse((ROOT/'scripts/check_interior_models.py').read_text())
    imports=[n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    imports += [a.name for n in ast.walk(tree) if isinstance(n,ast.Import) for a in n.names]
    assert not any(n and (n.startswith('six_birds_bh') or n.startswith('sympy')) for n in imports)
    checker.check_manifest(data)


def test_distinct_cptp_and_raw_linear_views(data):
    packages=data['center_packages']
    assert packages[3]['coarse']==['e0','e1','e0','e0']
    assert packages[4]['coarse']==['e0','e1','collision','collision']
    assert packages[3]['radius']==packages[4]['radius']=='24/25'
    assert packages[3]['diameter']=='24/25' and packages[3]['representative_gate']
    assert packages[4]['diameter']=='3/5' and not packages[4]['representative_gate']


def test_allowed_centers_change_minimax_and_global_optimizer_product(data):
    pair,midpoint,*_,full=data['center_packages']
    assert pair['radius']=='3/5' and pair['diameter']=='3/5'
    assert midpoint['radius']=='3/10'
    assert len(pair['all_optimal_factors'])==2 and len(midpoint['all_optimal_factors'])==1
    assert len(full['all_optimal_factors'])==4
    assert ['1','1/5','1/25'] in full['all_optimal_factors']
    loose=full['fibers'][1]
    assert loose['radius']=='0' and loose['center_errors']==['0','1/5']
    assert Q(loose['center_errors'][1])<Q(full['radius'])


def test_descriptions_read_source_without_quantum_discrimination_claim(data):
    six=data['classical_six_lane']
    assert six['hilbert_code_dimension']==2 and six['history_count']==4
    assert six['pairwise_quantum_transition_probabilities'][0][2]=='9/25'
    assert six['Mcap']==114681 and six['Ncap']==22
    assert 2**17>six['Mcap']
    assert six['arbitrary_quantum_readfaithful_decoder'] is False
    for row in six['rows']:
        assert row['loaded']==row['endpoint']
        assert row['handler_reads']==row['history']
        assert [len(lane) for lane in row['six_lane_image']]==[13,2,0,0,0,0]


MUTATIONS=[
    (('linear','V',0,2),'4/5'),
    (('linear','normalized_u',0),'2/5'),
    (('linear','rank'),3),
    (('linear','kernel_basis'),[]),
    (('linear','kernel_basis',1),['-3/5','-4/5','1','0']),
    (('linear','common_raw_linear_image'),['0','0']),
    (('linear','distinct_four_basis_columns'),[]),
    (('linear','kernel_difference',0),'0'),
    (('linear','rawV_is_quantum_channel'),True),
    (('physical_channel','equivalent_rational_kraus',0,0,0),'0'),
    (('physical_channel','kraus',0,0,0),'sqrt(2)'),
    (('physical_channel','O',0,0),'0'),
    (('physical_channel','u_density',0,0),'1'),
    (('physical_channel','common_output',0,0),'16/25'),
    (('physical_channel','all_16_matrix_unit_returns',0,'output',0,0),'0'),
    (('physical_channel','native_Clifford_compiler'),True),
    (('actual_source_preparations',0,'output',0),'1'),
    (('actual_source_preparations',0,'unitary',0,0),'0'),
    (('low_transport','W',0,0),'2'),
    (('low_transport','O_low',0,0),'0'),
    (('low_transport','low_density_all_operator_basis_returns',1,'channel_output',0,1),'0'),
    (('center_packages',0,'radius'),'3/10'),
    (('center_packages',0,'independent_catalogs'),False),
    (('center_packages',0,'fibers',0,'allowed_centers',0),'17/50'),
    (('center_packages',0,'critical_certificate'),[]),
    (('center_packages',1,'all_optimal_factors'),[['1/25']]),
    (('center_packages',3,'coarse',2),'collision'),
    (('center_packages',4,'representative_gate'),True),
    (('center_packages',4,'actual_coarse_outputs',2,0,0),'1'),
    (('center_packages',5,'all_factors',0,'error'),'0'),
    (('center_packages',5,'threshold_product_laws',0,'count'),4),
    (('center_packages',5,'fibers',1,'local_minimizers'),['1/5']),
    (('classical_six_lane','rows',0,'six_lane_image',1,0),True),
    (('classical_six_lane','rows',0,'six_lane_image',0,0),False),
    (('classical_six_lane','rows',0,'six_lane_image',2),[True]),
    (('classical_six_lane','rows',0,'actual_uniform_acquisition_trace',1,'event','key'),[9,1]),
    (('classical_six_lane','rows',0,'actual_uniform_acquisition_trace',1,'reply'),True),
    (('classical_six_lane','rows',0,'handler_reads'),[True,False]),
    (('classical_six_lane','rows',0,'endpoint','account'),[]),
    (('classical_six_lane','rows',0,'loaded','code_density',0,0),'0'),
    (('classical_six_lane','Ncap'),2),
    (('classical_six_lane','Mcap'),2),
    (('classical_six_lane','pairwise_quantum_transition_probabilities',0,2),'0'),
    (('classical_six_lane','arbitrary_quantum_readfaithful_decoder'),True),
    (('classical_six_lane','representation_carrier'),'unknown quantum state with a perfect measurement decoder'),
    (('classical_six_lane','omitted_working_lane_control','complete_roundtrip'),True),
    (('scope','full_T7'),True),
    (('scope','arbitrary_normalized_kernel_translate'),True),
    (('scope','Hilbert_dimension_equals_Mcap'),True),
    (('scope','physical_old_black_hole_realization'),True),
    (('scope','channel'),'V is a deterministic trace-preserving quantum channel'),
]


@pytest.mark.parametrize('path,value',MUTATIONS,ids=lambda x:str(x))
def test_reject_false_source_channel_resource_and_radius_returns(data,path,value):
    bad=deepcopy(data);where=bad
    for key in path[:-1]:where=where[key]
    where[path[-1]]=value
    with pytest.raises((ValueError,StopIteration,IndexError,KeyError)):
        checker.check_payload(bad)


@pytest.mark.parametrize('path',[
    ('physical_channel','all_16_matrix_unit_returns'),
    ('low_transport','low_density_all_operator_basis_returns'),
    ('actual_source_preparations',),('center_packages',),
    ('center_packages',0,'fibers',0,'critical_candidates'),
    ('center_packages',5,'all_factors'),
    ('center_packages',5,'threshold_product_laws'),
    ('classical_six_lane','rows'),
])
def test_reject_incomplete_coverage(data,path):
    bad=deepcopy(data);where=bad
    for key in path:where=where[key]
    where.pop()
    with pytest.raises((ValueError,StopIteration,IndexError,KeyError)):
        checker.check_payload(bad)


def test_reject_historical_handler_and_account_attacks(data):
    assert len(checker.adversarial_checks(data))==7


def test_reject_collision_outside_actual_source_and_read_language(data):
    bad=deepcopy(data);tiny=bad['classical_six_lane']['too_small_control']
    tiny['collision_histories']=[[False,False,False],[False,False,True]]
    tiny['differing_read']=2
    with pytest.raises(ValueError,match='two-bit source'):checker.check_payload(bad)


def test_reject_coherently_forged_panel_readout(data):
    bad=deepcopy(data);row=bad['center_packages'][0]
    row['fibers'][0]['critical_candidates'][0]['readout']='99'
    row['critical_certificate'][0]['readout']='99'
    with pytest.raises(ValueError,match='readout return'):checker.check_payload(bad)


def test_reject_extra_unsupported_physical_claim(data):
    bad=deepcopy(data);bad['unsupported_physical_completion_claim']=True
    with pytest.raises(ValueError,match='top-level schema'):checker.check_payload(bad)


@pytest.mark.parametrize('field',['sources','artifacts'])
def test_reject_missing_manifest_coverage(data,field):
    manifest=json.loads((BASE/'manifest.json').read_text())
    manifest[field]={}
    with pytest.raises(ValueError,match='coverage'):checker.check_manifest(data,manifest)
