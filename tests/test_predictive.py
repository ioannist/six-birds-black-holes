import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('predictive_checker',ROOT/'scripts/check_predictive_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['9','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/predictive_v1/models.json').read_text())

def test_original_future_laws_retention_and_false_target_controls(data):
    out=checker.check_payload(data)
    assert {k:out[k] for k in ['fixtures','sources','cuts','advances','terminal_tests','probabilities','nonproduct_environment_sources']}==dict(
        fixtures=7,sources=10,cuts=36,advances=174,terminal_tests=193,probabilities=1249,nonproduct_environment_sources=5)
    assert out['native_strictness'] and out['known_schedule_control'] and out['joint_correlation_control']
    assert not out['finite_sample_state_oracle'] and not out['semiclassical_formed_layer']

@pytest.mark.parametrize('mutation',['source','source_count','initial_joint','terminal_chart','terminal_raw',
    'terminal_physical','prefix','prefix_unitary','joint','physical','radiation','radiation_wires',
    'cut_count','advance_count','advance_word','advance_unitary','advance_joint','frozen_overshoot',
    'backward_inverse_omitted','terminal_reconstruction','test_count','test_word','test_cost',
    'test_probability','test_expectation','probability_coverage'])
def test_rejects_false_correlated_source_and_future_returns(data,mutation):
    fixture=copy.deepcopy(data['fixtures'][2]);row=fixture['sources'][0];cut=row['cuts'][1];advance=cut['advances'][1]
    if mutation=='source':row['source']['diary']=1
    elif mutation=='source_count':fixture['sources'].pop()
    elif mutation=='initial_joint':row['initial_joint'][0][0]=BAD
    elif mutation=='terminal_chart':fixture['terminal_chart'][0][0]=BAD
    elif mutation=='terminal_raw':row['terminal_raw_radiation'][0][0]=BAD
    elif mutation=='terminal_physical':row['terminal_physical'][0][0]=BAD
    elif mutation=='prefix':cut['prefix'].reverse()
    elif mutation=='prefix_unitary':cut['prefix_unitary'][0][0]=BAD
    elif mutation=='joint':cut['joint'][0][0]=BAD
    elif mutation=='physical':cut['physical'][0][0]=BAD
    elif mutation=='radiation':cut['radiation'][0][0]=BAD
    elif mutation=='radiation_wires':cut['radiation_wires']=[0]
    elif mutation=='cut_count':row['cuts'].pop()
    elif mutation=='advance_count':cut['advances'].pop()
    elif mutation=='advance_word':advance['word'].reverse()
    elif mutation=='advance_unitary':advance['unitary'][0][0]=BAD
    elif mutation=='advance_joint':advance['joint_return'][0][0]=BAD
    elif mutation=='frozen_overshoot':row['cuts'][-1]['advances'][-1]['word']=[dict(name='h',wires=[0])]
    elif mutation=='backward_inverse_omitted':cut['reconstructed_current']=row['terminal_physical']
    elif mutation=='terminal_reconstruction':row['reconstructed_terminal']=row['cuts'][0]['physical']
    elif mutation=='test_count':row['tests'].pop()
    elif mutation=='test_word':row['tests'][2]['word'].pop(0)
    elif mutation=='test_cost':row['tests'][2]['costs']['depth']=1
    elif mutation=='test_probability':row['tests'][0]['probabilities'][0]=BAD
    elif mutation=='test_expectation':row['tests'][0]['expectation']=BAD
    elif mutation=='probability_coverage':row['tests'][0]['probabilities'].pop()
    with pytest.raises(ValueError):checker.check_fixture(fixture,checker.expected_specs()[2])

@pytest.mark.parametrize('mutation',['old_radiation_gate','environment_gate','future_order','source_kind'])
def test_rejects_illegal_or_substituted_source_specs(data,mutation):
    fixture=copy.deepcopy(data['fixtures'][2])
    if mutation=='old_radiation_gate':fixture['spec']['schedule'][1]['gates'][0]['wires']=[1]
    elif mutation=='environment_gate':fixture['spec']['schedule'][1]['gates'][0]['wires']=[2]
    elif mutation=='future_order':fixture['spec']['schedule'][1]['gates'].reverse()
    elif mutation=='source_kind':fixture['spec']['sources'][0]['kind']='arbitrary_density'
    with pytest.raises(ValueError):checker.check_fixture(fixture,checker.expected_specs()[2])

@pytest.mark.parametrize('field',['probability_laws','finite_sample_state_oracle','fixed_known_schedule',
    'external_correlations_reconstructed','semiclassical_formed_layer','continuation_cost_separate'])
def test_rejects_unpaid_scope_changes(data,field):
    payload=copy.deepcopy(data);payload['scope'][field]=not payload['scope'][field]
    with pytest.raises(ValueError):checker.check_payload(payload)

def test_complex_mixed_source_is_not_replaced_by_a_pure_or_diagonal_surrogate(data):
    fixture=copy.deepcopy(data['fixtures'][6]);fixture['sources'][0]['initial_joint'][0][1]=['0','0','0','0']
    with pytest.raises(ValueError):checker.check_fixture(fixture,checker.expected_specs()[6])

def test_empty_and_post_terminal_cases_are_charged_as_actual_empty_programs(data):
    row=data['fixtures'][0]['sources'][0]
    assert row['tests'][0]['word']==[] and row['tests'][0]['costs']['depth']==0
    assert all(a['word']==[] for c in row['cuts'] for a in c['advances'])
    fixture=copy.deepcopy(data['fixtures'][0]);fixture['sources'][0]['cuts'][0]['advances'][1]['joint_return'][0][0]=BAD
    with pytest.raises(ValueError):checker.check_fixture(fixture,checker.expected_specs()[0])
