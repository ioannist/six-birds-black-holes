import copy,importlib.util,json
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('process_checker',ROOT/'scripts/check_process_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['7/8','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/process_v1/models.json').read_text())


def test_positive_preparations_return_original_process_and_choi(data):
    found=checker.check_payload(data)
    assert {k:found[k] for k in ['fixtures','cuts','preparations','preparation_gates','kraus_operators',
        'output_test_laws','probabilities','pauli_responses','matrix_unit_responses','source_choi_returns']}==dict(
        fixtures=5,cuts=12,preparations=157,preparation_gates=396,kraus_operators=39,
        output_test_laws=1039,probabilities=3559,pauli_responses=81,matrix_unit_responses=81,source_choi_returns=12)
    assert found['native_basis_blindness'] and found['native_process_strictness']
    assert found['original_hidden_formation'] and found['inaccessible_reference_unmeasured']
    assert not found['semiclassical_formed_layer']


@pytest.mark.parametrize('mutation',['clock','radiation','query_count','axes','sign','word','input','output',
    'preparation_bill','test_count','test_label','test_word','test_cost','probability_count','probability',
    'expectation','output_reconstruction','pauli_count','pauli_label','pauli_response','unit_count','unit_row',
    'unit_column','offdiagonal_response','original_choi','choi_reconstruction','choi_normalization'])
def test_rejects_false_preparation_law_channel_and_choi_returns(data,mutation):
    cut=copy.deepcopy(data['fixtures'][1]['cuts'][1]);query=cut['queries'][0];test=query['tests'][2]
    if mutation=='clock':cut['clock']=0
    elif mutation=='radiation':cut['radiation']=[1]
    elif mutation=='query_count':cut['queries'].pop()
    elif mutation=='axes':query['axes']=[1]
    elif mutation=='sign':query['bits']=[1]
    elif mutation=='word':query['preparation_word'][0]['name']='s'
    elif mutation=='input':query['input'][0][1]=BAD
    elif mutation=='output':query['output'][0][1]=BAD
    elif mutation=='preparation_bill':query['preparation_gates']=0
    elif mutation=='test_count':query['tests'].pop()
    elif mutation=='test_label':test['labels']=[1]
    elif mutation=='test_word':test['word'].pop(0)
    elif mutation=='test_cost':test['costs']['depth']=1
    elif mutation=='probability_count':test['probabilities'].pop()
    elif mutation=='probability':test['probabilities'][0]=BAD
    elif mutation=='expectation':test['expectation']=BAD
    elif mutation=='output_reconstruction':query['reconstructed_output'][0][1]=BAD
    elif mutation=='pauli_count':cut['pauli_responses'].pop()
    elif mutation=='pauli_label':cut['pauli_responses'][0]['labels']=[1]
    elif mutation=='pauli_response':cut['pauli_responses'][2]['response'][0][1]=BAD
    elif mutation=='unit_count':cut['matrix_units'].pop()
    elif mutation=='unit_row':cut['matrix_units'][0]['row']=1
    elif mutation=='unit_column':cut['matrix_units'][0]['column']=1
    elif mutation=='offdiagonal_response':cut['matrix_units'][1]['response'][0][1]=['0','0','0','0']
    elif mutation=='original_choi':cut['original_choi'][0][3]=BAD
    elif mutation=='choi_reconstruction':cut['reconstructed_choi'][0][3]=BAD
    elif mutation=='choi_normalization':cut['reconstructed_choi'][0][0]=['1','0','0','0']
    with pytest.raises(ValueError):checker.check_cut(cut,checker.expected_specs()[1],1)


@pytest.mark.parametrize('mutation',['illegal_old_radiation','external_gate','wrong_source','cut_count'])
def test_rejects_substituted_original_evaporation_sources(data,mutation):
    f=copy.deepcopy(data['fixtures'][2])
    if mutation=='illegal_old_radiation':f['spec']['schedule'][1]['gates']=[dict(name='h',wires=[0])]
    elif mutation=='external_gate':f['spec']['schedule'][0]['gates'][0]['wires']=[0,2]
    elif mutation=='wrong_source':f['spec']['k']=0
    elif mutation=='cut_count':f['cuts'].pop()
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[2])


@pytest.mark.parametrize('field',['actual_positive_preparations','preparation_bill_separate','output_test_depth',
    'probability_laws','reference_measured','formation_label_visible','environment_dilation_reconstructed',
    'unknown_diary_preparation_oracle','semiclassical_formed_layer','gravitational_closure'])
def test_rejects_unpaid_process_scope_changes(data,field):
    changed=copy.deepcopy(data)
    changed['scope'][field]=1 if field=='output_test_depth' else not changed['scope'][field]
    with pytest.raises(ValueError):checker.check_payload(changed)


def test_y_preparation_phase_cannot_be_reversed(data):
    cut=copy.deepcopy(data['fixtures'][1]['cuts'][1]);query=cut['queries'][2]
    assert query['axes']==[1] and query['preparation_word'][-1]['name']=='s'
    query['preparation_word'][-1]['name']='sdg'
    with pytest.raises(ValueError):checker.check_cut(cut,checker.expected_specs()[1],1)


def test_formation_average_cannot_be_replaced_by_one_visible_branch(data):
    cut=copy.deepcopy(data['fixtures'][2]['cuts'][1])
    # On an X input a fixed formation branch is a coherent pure state; the
    # actual discarded, uniformly hidden formation source dephases the output.
    cut['queries'][0]['output']=[[["1/2","0","0","0"],["1/2","0","0","0"]],
        [["1/2","0","0","0"],["1/2","0","0","0"]]]
    with pytest.raises(ValueError):checker.check_cut(cut,checker.expected_specs()[2],1)


def test_two_diary_nonprefix_output_chart_and_complex_response_are_retained(data):
    cut=copy.deepcopy(data['fixtures'][-1]['cuts'][2]);assert cut['radiation']==[1,0]
    cut['matrix_units'][1]['response']=cut['matrix_units'][4]['response']
    with pytest.raises(ValueError):checker.check_cut(cut,checker.expected_specs()[-1],2)
