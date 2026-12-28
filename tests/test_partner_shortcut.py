import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('shortcut_checker',ROOT/'scripts/check_partner_shortcut_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['7/8','0','0','0']
@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/partner_shortcut_v1/models.json').read_text())


def test_actual_partner_shortcut_and_free_maps(data):
    assert checker.check_payload(data)==dict(fixtures=4,history_probabilities=64,full_branch_returns=16,
        free_record_maps=1024,erased_record_maps=64,original_joint_law_returns=8,supported_histories=28,
        successful_free_maps=10,formation_environment_unmeasured=True,full_C5_class_coverage=False)


@pytest.mark.parametrize('field',['actual_original_sources','measured_partner_target','exterior_includes_outgoing',
    'unrestricted_record_maps','source_label_recorded','fixed_supported_quantum_history',
    'full_source_globally_unchanged','general_one_qubit_unitary_lean_return','early_inverse_optimal',
    'full_C5_class_coverage','semiclassical_formed_layer','gravitational_closure'])
def test_rejects_unpaid_shortcut_scope(data,field):
    d=copy.deepcopy(data);d['scope'][field]='diary' if field=='measured_partner_target' else not d['scope'][field]
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('mutation',['source','cut','early','outgoing','interior','environment','full',
    'pair','decoded_pair','inverse','inverse_cost','optimal','program','gate_depth','rounds','instruction_depth',
    'ancillas','target','target_count','history','ext_law','target_law','infall_law','post_outgoing','matched',
    'map_count','map_index','map_error','erased_count','erased_error','wrong_target'])
def test_rejects_false_source_history_target_and_resource_returns(data,mutation):
    r=copy.deepcopy(data['fixtures'][0])
    if mutation=='source':r['spec']['schedule'][0]['gates'].pop()
    elif mutation=='cut':r['cut']=1
    elif mutation=='early':r['early']=1
    elif mutation=='outgoing':r['outgoing']=2
    elif mutation=='interior':r['interior']=1
    elif mutation=='environment':r['environment']=[3]
    elif mutation=='full':r['full'][0][0]=BAD
    elif mutation=='pair':r['pair'][0][0]=BAD
    elif mutation=='decoded_pair':r['decoded_pair'][0][3]=BAD
    elif mutation=='inverse':r['early_inverse'][0]['name']='s'
    elif mutation=='inverse_cost':r['early_inverse_gate_depth']=1
    elif mutation=='optimal':r['early_inverse_optimal']=True
    elif mutation=='program':r['exterior_program']=[]
    elif mutation=='gate_depth':r['exterior_gate_depth']=1
    elif mutation=='rounds':r['exterior_measurement_rounds']=0
    elif mutation=='instruction_depth':r['exterior_instruction_depth']=0
    elif mutation=='ancillas':r['ancillas']=1
    elif mutation=='target':r['target_local'][0][0][1]=BAD
    elif mutation=='target_count':r['target_local'].pop()
    elif mutation=='history':r['history_law'][0]=BAD
    elif mutation=='ext_law':r['exterior_infall_law'][0]=BAD
    elif mutation=='target_law':r['target_infall_law'][0]=BAD
    elif mutation=='infall_law':r['infall_law'][0]=BAD
    elif mutation=='post_outgoing':r['post_outgoing'][0][0][0]=BAD
    elif mutation=='matched':r['matched_branch_residuals'][0]=BAD
    elif mutation=='map_count':r['free_record_maps'].pop()
    elif mutation=='map_index':r['free_record_maps'][0]['mask']=1
    elif mutation=='map_error':r['free_record_maps'][0]['error']=BAD
    elif mutation=='erased_count':r['without_outgoing_maps'].pop()
    elif mutation=='erased_error':r['without_outgoing_maps'][0]['error']=['0','0','0','0']
    elif mutation=='wrong_target':r['wrong_Z_target_mismatch']=['0','0','0','0']
    with pytest.raises(ValueError):checker.check_fixture(r,checker.expected()[0])


def test_formation_environment_remains_inaccessible(data):
    r=copy.deepcopy(data['fixtures'][3]);r['spec']['schedule'][1]['gates']=[dict(name='h',wires=[4])]
    with pytest.raises(ValueError):checker.check_fixture(r,checker.expected()[3])
