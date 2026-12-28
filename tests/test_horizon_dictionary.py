"""Adversarial finite T1 source, algebra, continuation and entropy controls."""
import copy,importlib.util,json
from pathlib import Path
import pytest
from six_birds_bh.horizon_dictionary import entropy,logs
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('horizon_checker',ROOT/'scripts/check_horizon_dictionary_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/horizon_dictionary_v1/models.json').read_text())


def test_actual_source_code_current_predictive_and_entropy_return(data):
    assert checker.check_payload(data)==dict(fixtures=2,original_sources=6,common_legal_schedules=2,
        actual_code_catalog_returns=6,exterior_matrix_unit_compressions=32,terminal_Z_laws=6,
        current_predictive_split_pairs=3,identity_only_controls=2,zero_resolution_controls=2,
        nonuniform_prior_controls=1,coherent_phase_sources=2,nonrectangular_reach_controls=1,physical_area_law=False,gravitational_closure=False)


def test_prime_log_entropy_has_exact_independent_rational_return():
    from fractions import Fraction
    prior=[Fraction(1,4)]*4
    assert entropy(prior)==checker.H(prior)==[[2,'2']]
    assert logs([(Fraction(3,4),3)])==checker.logsum([(Fraction(3,4),3)])==[[3,'3/4']]
    with pytest.raises(ValueError):logs([(1,0)])


@pytest.mark.parametrize('field',list(checker.SCOPE))
def test_rejects_unearned_scope_and_entropy_identifications(data,field):
    d=copy.deepcopy(data);value=d['scope'][field]
    d['scope'][field]=not value if type(value) is bool else 'unrestricted full quantum state'
    with pytest.raises(ValueError):checker.check_payload(d)


PATHS=[
 ('name',), ('spec','n'),('spec','m'),('spec','k'),('spec','purify_formation'),('spec','quantum_diary'),
 ('spec','emission_order',0),('spec','schedule',0,'gates',0,'name'),
 ('spec','schedule',0,'gates',0,'wires',0),('spec','schedule',0,'emitted'),
 ('sector',1),('sector_count',),('current_cut',),('current_radiation',0),('current_hole',0),
 ('catalog',0,'label'),('catalog',0,'diary'),('catalog',0,'initial','shape',0),
 ('catalog',0,'initial','entries',0,0),('catalog',0,'prepared','entries',0,0),
 ('catalog',0,'current','entries',0,0),('catalog',0,'terminal_density','entries',0,0),
 ('catalog',0,'terminal_Z',5),('catalog',0,'zero_cut','entries',0,2,0),
 ('code','logical_dimension'),('code','sector_dimensions',0),('code','exterior_sector_dimension'),
 ('code','sector_encoding','entries',0,0),('code','one_hot_embedding','entries',0,0),
 ('code','physical_encoding','entries',0,0),
 ('code','full_exterior_matrix_unit_compressions',5,'logical','entries',0,2,0),
 ('current_partition',1,0),('predictive_partition',0,0),('forget_map',1),
 ('same_current_different_future',0,1),
 ('terminal_readout','wires',0),('terminal_readout','axes',0),('terminal_readout','record'),
 ('terminal_readout','decode',5),('terminal_readout','decoded_laws',0,0),
 ('terminal_readout','resources','gate_depth'),('terminal_readout','resources','measurement_rounds'),
 ('terminal_readout','resources','instruction_depth'),('terminal_readout','resources','ancillas'),
 ('terminal_readout','resources','measured_qubits'),('terminal_readout','resources','free_classical_processing'),
 ('statistics','prior',0),('statistics','sector_probabilities',0),('statistics','current_mean','entries',0,2,0),
 ('statistics','catalog_shannon',0,1),('statistics','current_shannon',0,1),
 ('statistics','hidden_conditional_shannon',0,1),('statistics','current_fiber_volume',0,1),
 ('statistics','mixing',0,1),('statistics','declared_area_expectation',0,1),
 ('statistics','radiation_purity'),('statistics','radiation_renyi2_nats',0,1),('statistics','current_spectrum',0),
 ('controls','identity_only','cut'),('controls','identity_only','continuations',0),
 ('controls','identity_only','partition',1,0),('controls','identity_only','separates_catalog'),
 ('controls','zero_resolution','cut'),('controls','zero_resolution','partition',0,0),
 ('controls','zero_resolution','fiber_volume',0,1),('controls','singleton_fibers'),
 ('controls','nonuniform_within_fiber','prior',1),
 ('controls','nonuniform_within_fiber','current_mean','entries',0,2,0),
 ('controls','nonuniform_within_fiber','actual_conditional_shannon',0,1),
 ('controls','nonuniform_within_fiber','weighted_log_fiber',0,1),
 ('controls','nonuniform_within_fiber','uniform_logfiber_formula_gap',0,1),
 ('controls','nonuniform_within_fiber','uniform_conditional_on_each_sector')]


@pytest.mark.parametrize('path',PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_false_original_source_code_fiber_entropy_and_currency(data,path):
    r=copy.deepcopy(data['fixtures'][0]);target=r
    for key in path[:-1]:target=target[key]
    v=target[path[-1]]
    target[path[-1]]=not v if type(v) is bool else v+1 if type(v) is int else 'unsupported'
    with pytest.raises(ValueError):checker.check_fixture(r,0)


@pytest.mark.parametrize('field',['catalog','current_partition','predictive_partition','same_current_different_future'])
def test_rejects_missing_source_and_witness_coverage(data,field):
    r=copy.deepcopy(data['fixtures'][0]);r[field].pop()
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_wiring_old_radiation_into_later_gate(data):
    r=copy.deepcopy(data['fixtures'][0]);r['spec']['schedule'][2]['gates']=[dict(name='cx',wires=[4,0])]
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_dishonest_hidden_wire_current_access(data):
    r=copy.deepcopy(data['fixtures'][0]);r['current_radiation'].append(0);r['current_hole'].remove(0)
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_identity_only_predicted_as_separating(data):
    r=copy.deepcopy(data['fixtures'][0]);r['predictive_partition']=r['controls']['identity_only']['partition']
    with pytest.raises(ValueError):checker.check_fixture(r,0)


@pytest.mark.parametrize('substitution',['hidden_conditional_shannon','current_fiber_volume','radiation_renyi2_nats'])
def test_rejects_shannon_fiber_Renyi_conflation(data,substitution):
    r=copy.deepcopy(data['fixtures'][0]);r['statistics']['current_shannon']=r['statistics'][substitution]
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_nonuniform_prior_formula_even_with_same_current_density(data):
    r=copy.deepcopy(data['fixtures'][0]);c=r['controls']['nonuniform_within_fiber']
    assert c['current_mean']==r['statistics']['current_mean']
    c['actual_conditional_shannon']=c['weighted_log_fiber'];c['uniform_logfiber_formula_gap']=[]
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_singleton_fibers_have_no_hidden_volume(data):
    r=data['fixtures'][1]
    assert r['current_partition']==r['predictive_partition']==[[0],[1]]
    assert r['statistics']['current_fiber_volume']==[]
    assert r['controls']['identity_only']['separates_catalog'] is True


@pytest.mark.parametrize('path',[('sector_dimensions',0),('catalog_scope',),('current_equal',),('full_states_distinct',),
 ('dimension_only_full_density_claim',),('rows',1,'full','entries',1,2,0),
 ('rows',0,'terminal_decoded_Z',0),('terminal_decoder',0,'name')])
def test_rejects_coherent_phase_control_suppression(data,path):
    d=copy.deepcopy(data);target=d['intersector_coherence']
    for key in path[:-1]:target=target[key]
    v=target[path[-1]];target[path[-1]]=not v if type(v) is bool else v+1 if type(v) is int else 'unsupported'
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',['joint_image','cartesian_product','missing_pairs','is_cartesian_product'])
def test_rejects_nonrectangular_reach_mislabeled_as_product(data,field):
    d=copy.deepcopy(data);value=d['reached_image_control'][field]
    d['reached_image_control'][field]=not value if type(value) is bool else []
    with pytest.raises(ValueError):checker.check_payload(d)
