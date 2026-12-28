import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('history_checker',ROOT/'scripts/check_history_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['7/8','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/histories_v1/models.json').read_text())


def test_original_quantum_histories_and_gate_currency(data):
    assert checker.check_payload(data)==dict(certain_sources=2,full_source_returns=4,history_probabilities=16,
        free_continuation_maps=32,native_partner_sources=1,bell_joint_probabilities=12,backaction_controls=2,
        bell_diary_sources=2,bell_diary_probabilities=8,terminal_prefixes=74,terminal_binary_maps=1088,
        terminal_probabilities=560)


@pytest.mark.parametrize('field',['actual_quantum_histories','formation_environment_measured','free_classical_processing',
    'terminal_adapter','binary_bell_distinct_from_full_refinement','diary_is_early_partner',
    'universal_C5_exclusion','semiclassical_formed_layer','gravitational_closure'])
def test_rejects_unpaid_scope(data,field):
    changed=copy.deepcopy(data)
    changed['scope'][field]='wrong' if field=='terminal_adapter' else not changed['scope'][field]
    with pytest.raises(ValueError):checker.check_payload(changed)


@pytest.mark.parametrize('mutation',['source','old_radiation_gate','purifier_gate','cut','access','environment',
    'full','selected','effect_count','effect','branch','continuation','original_law','history','returned',
    'free_map_count','free_map','source_index_mixture','uncertain_full','uncertain_forgotten','uncertain_local'])
def test_rejects_false_full_source_history_returns(data,mutation):
    c=copy.deepcopy(data['certain']);r=c['rows'][0]
    if mutation=='source':r['spec']['diary']=1
    elif mutation=='old_radiation_gate':r['spec']['schedule'][1]['gates']=[dict(name='h',wires=[0])]
    elif mutation=='purifier_gate':r['spec']['schedule'][0]['gates'][0]['wires']=[3,0]
    elif mutation=='cut':r['cut']=1
    elif mutation=='access':r['access']=[0]
    elif mutation=='environment':r['environment']=[]
    elif mutation=='full':r['full'][0][0]=BAD
    elif mutation=='selected':r['selected'][0][0]=BAD
    elif mutation=='effect_count':r['record_effects'].pop()
    elif mutation=='effect':r['record_effects'][0][0][0]=BAD
    elif mutation=='branch':r['branches'][0][0][0]=BAD
    elif mutation=='continuation':r['continuation'][0][0][0]=BAD
    elif mutation=='original_law':r['original_law'][0]=BAD
    elif mutation=='history':r['history_law'][0]=BAD
    elif mutation=='returned':r['returned_law'][0]=BAD
    elif mutation=='free_map_count':r['free_maps'].pop()
    elif mutation=='free_map':r['free_maps'][0]['after_record']=BAD
    elif mutation=='source_index_mixture':c['mixture_history_law'][0]=BAD
    elif mutation=='uncertain_full':c['uncertain']['full'][0][3]=BAD
    elif mutation=='uncertain_forgotten':c['uncertain']['forgotten']=c['uncertain']['full']
    elif mutation=='uncertain_local':c['uncertain']['local_after'][0][0]=BAD
    with pytest.raises(ValueError):checker.check_certain(c)


@pytest.mark.parametrize('mutation',['source','early','outgoing','interior','cut','full','bc','effects',
    'full_law','binary_law','binary_backaction','refinement_backaction','gate_depth','measurement_rounds',
    'overlap_source','overlap_backaction','overlap_bell'])
def test_rejects_false_partner_and_compatibility_returns(data,mutation):
    r=copy.deepcopy(data['partner'])
    if mutation=='source':r['spec']['emission_order']=[1,2,0]
    elif mutation=='early':r['early']=[1]
    elif mutation=='outgoing':r['outgoing']=2
    elif mutation=='interior':r['interior']=1
    elif mutation=='cut':r['cut']=1
    elif mutation=='full':r['full'][0][0]=BAD
    elif mutation=='bc':r['bc'][0][3]=BAD
    elif mutation=='effects':r['bell_effects'].pop()
    elif mutation=='full_law':r['full_joint_law'][0]=BAD
    elif mutation=='binary_law':r['binary_joint_law'][0]=BAD
    elif mutation=='binary_backaction':r['binary_false_branch']=r['refined_false_branch']
    elif mutation=='refinement_backaction':r['refined_false_branch']=r['binary_false_branch']
    elif mutation=='gate_depth':r['partner_gate_depth']=1
    elif mutation=='measurement_rounds':r['partner_measurement_rounds']=0
    elif mutation=='overlap_source':r['overlap']['source'][0][0]=BAD
    elif mutation=='overlap_backaction':r['overlap']['after_z']=r['overlap']['source']
    elif mutation=='overlap_bell':r['overlap']['bell_after']=['1','0','0','0']
    with pytest.raises(ValueError):checker.check_partner(r)


@pytest.mark.parametrize('mutation',['target','decode','source','cut','full','bc','joint'])
def test_rejects_false_bell_diary_identifications(data,mutation):
    r=copy.deepcopy(data['diary'])
    if mutation=='target':r['target']='early partner'
    elif mutation=='decode':r['decode']=[0,1,1,0]
    elif mutation=='source':r['rows'][0]['spec']['schedule'][0]['gates'].pop()
    elif mutation=='cut':r['rows'][0]['cut']=1
    elif mutation=='full':r['rows'][0]['full'][0][0]=BAD
    elif mutation=='bc':r['rows'][0]['bc'][0][0]=BAD
    elif mutation=='joint':r['rows'][0]['joint_law'][0]=BAD
    with pytest.raises(ValueError):checker.check_diary(r)


@pytest.mark.parametrize('mutation',['scope','ancillas','width','prefix_count','prefix','program','cost',
    'runs','input','evolved','probability','map_count','map_probability','decode','empty'])
def test_rejects_false_terminal_class_and_currency(data,mutation):
    t=copy.deepcopy(data['terminal']);group=t['rows'][0];r=group['cases'][0]
    if mutation=='scope':t['scope']='all adaptive instruments'
    elif mutation=='ancillas':group['ancillas']=1
    elif mutation=='width':group['width']=0
    elif mutation=='prefix_count':group['cases'].pop()
    elif mutation=='prefix':r['prefix']=[dict(kind='gates',gates=[dict(name='h',wires=[0])])]
    elif mutation=='program':r['program']=[]
    elif mutation=='cost':r['costs']['depth']=0
    elif mutation=='runs':r['runs'].pop()
    elif mutation=='input':r['runs'][0]['prepared'][0][0]=BAD
    elif mutation=='evolved':r['runs'][0]['evolved'][0][0]=BAD
    elif mutation=='probability':r['runs'][0]['probabilities'][0]=BAD
    elif mutation=='map_count':r['free_maps'].pop()
    elif mutation=='map_probability':r['free_maps'][0]['probability_one'][0]=BAD
    elif mutation=='decode':r['free_maps'][0]['decodes']=True
    elif mutation=='empty':t['empty']['measurement_rounds']=1
    with pytest.raises(ValueError):checker.check_terminal(t)
