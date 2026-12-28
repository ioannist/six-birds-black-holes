import copy,importlib.util,json
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('exterior_checker',ROOT/'scripts/check_exterior_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['7/8','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/exterior_v1/models.json').read_text())


def test_exact_exterior_profiles_and_actual_source_kernel(data):
    found=checker.check_payload(data)
    assert {k:found[k] for k in ['fixtures','sources','cuts','local_densities','local_test_laws','probabilities',
        'profiles','quantized_coordinates','equal_profile_pairs','entry_pair_bounds','description_maps',
        'description_executions','kernel_rows','unsupported_kernel_rows']}==dict(fixtures=6,sources=10,cuts=23,
        local_densities=44,local_test_laws=155,probabilities=415,profiles=160,quantized_coordinates=1984,
        equal_profile_pairs=62,entry_pair_bounds=164,description_maps=16,description_executions=64,
        kernel_rows=16,unsupported_kernel_rows=5)
    assert found['native_full_spectrum_strictness'] and found['body_order_control'] and found['precision_control']
    assert found['source_kernel_return'] and not found['semiclassical_formed_layer']


@pytest.mark.parametrize('mutation',['source','source_count','schedule','cut_count','clock','radiation_order',
    'radiation','subset_count','subset','marginal','test_count','labels','word','quantum_cost','probabilities',
    'probability_count','profile_count','precision','body_order','clock_field','spectral_key','hidden_diary_key',
    'missing_coordinate','bin','endpoint','rounding_error','dimension_factor','coarse_bound','extra_input'])
def test_rejects_false_source_probability_precision_and_profile_returns(data,mutation):
    f=copy.deepcopy(data['fixtures'][4]);cut=f['sources'][0]['cuts'][2]
    local=cut['locals'][-1];test=local['tests'][2]
    profile=next(p for p in cut['profiles'] if p['body_order']==2 and p['cells']==4)
    if mutation=='source':f['sources'][0]['source']['diary']=1
    elif mutation=='source_count':f['sources'].pop()
    elif mutation=='schedule':f['spec']['schedule'][1]['gates'][0]['wires']=[1]
    elif mutation=='cut_count':f['sources'][0]['cuts'].pop()
    elif mutation=='clock':cut['clock']=1
    elif mutation=='radiation_order':cut['radiation_wires'].reverse()
    elif mutation=='radiation':cut['radiation'][0][0]=BAD
    elif mutation=='subset_count':cut['locals'].pop()
    elif mutation=='subset':local['subset']=[1,0]
    elif mutation=='marginal':local['density'][0][0]=BAD
    elif mutation=='test_count':local['tests'].pop()
    elif mutation=='labels':test['labels']=[2,1]
    elif mutation=='word':test['word'].pop(0)
    elif mutation=='quantum_cost':test['costs']['depth']=1
    elif mutation=='probabilities':test['probabilities'][0]=BAD
    elif mutation=='probability_count':test['probabilities'].pop()
    elif mutation=='profile_count':cut['profiles'].pop()
    elif mutation=='precision':profile['cells']=8
    elif mutation=='body_order':profile['body_order']=1
    elif mutation=='clock_field':profile['tape'][0][1]=1
    elif mutation=='spectral_key':profile['tape'][1][1][1]=BAD
    elif mutation=='hidden_diary_key':profile['tape'][1].append(f['sources'][0]['source']['diary'])
    elif mutation=='missing_coordinate':profile['tape'].pop()
    elif mutation=='bin':profile['tape'][3][1]+=1
    elif mutation=='endpoint':profile['tape'][2][1]=3
    elif mutation=='rounding_error':profile['max_probability_error']=BAD
    elif mutation=='dimension_factor':profile['fiber_entry_bounds'][-1]['bound']=['1/4','0','0','0']
    elif mutation=='coarse_bound':cut['profiles'][0]['fiber_entry_bounds']=[]
    elif mutation=='extra_input':profile['interior']=f['sources'][0]['source']
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[4])


@pytest.mark.parametrize('mutation',['wrong_table','missing_map','unknown_instruction','source_input',
    'invalid_slot','wrong_return','size','steps'])
def test_rejects_false_executable_description_returns(data,mutation):
    census=copy.deepcopy(data['description_census']);row=census['programs'][-1]
    if mutation=='wrong_table':row['values'][0]=False
    elif mutation=='missing_map':census['programs'].pop()
    elif mutation=='unknown_instruction':row['code']['op']='read_diary'
    elif mutation=='source_input':row['code']['diary']=True
    elif mutation=='invalid_slot':row['code']['slot']=2
    elif mutation=='wrong_return':row['code']['yes']['yes']['value']=False
    elif mutation=='size':row['size']-=1
    elif mutation=='steps':row['steps'][0]-=1
    with pytest.raises(ValueError):checker.check_census(census)


@pytest.mark.parametrize('mutation',['prior','observation','hidden_initial_diary','next_clock','terminal_row',
    'start_row','unsupported_fallback','support','deficit','entropy','misspecification','coverage'])
def test_rejects_false_native_source_bayes_kernel_returns(data,mutation):
    rows=copy.deepcopy(data['native_kernels']);row=rows[1]
    if mutation=='prior':row['prior'][0]=BAD
    elif mutation=='observation':row['observations'][2][1]=True
    elif mutation=='hidden_initial_diary':row['observations'][1][1]=True
    elif mutation=='next_clock':row['next_host'][0][0]=0
    elif mutation=='terminal_row':row['rows'][2]['future_probabilities'][2]=BAD
    elif mutation=='start_row':row['rows'][0]['future_probabilities'][2]=BAD
    elif mutation=='unsupported_fallback':row['rows'][1]['future_probabilities'][3]=BAD
    elif mutation=='support':row['rows'][0]['support_mass']=BAD
    elif mutation=='deficit':row['intrinsic_deficit_log2_coefficient']=['0','0','0','0']
    elif mutation=='entropy':row['conditional_entropy_log2_coefficient']=BAD
    elif mutation=='misspecification':row['misspecification']=BAD
    elif mutation=='coverage':rows.pop()
    native=data['fixtures'][1];_,decoded=checker.check_fixture(native,checker.expected_specs()[1])
    with pytest.raises(ValueError):checker.check_kernels(rows,decoded)


@pytest.mark.parametrize('field',['probability_laws','sampled_c5_records','current_radiation_only',
    'spectral_code_faithful','free_classical_processing','polynomial_compiler','semiclassical_formed_layer','gravitational_closure'])
def test_rejects_unpaid_exterior_scope_claims(data,field):
    changed=copy.deepcopy(data);changed['scope'][field]=not changed['scope'][field]
    with pytest.raises(ValueError):checker.check_payload(changed)


def test_native_projection_is_uniform_and_not_a_diary_argument(data):
    _,native=checker.check_fixture(data['fixtures'][1],checker.expected_specs()[1])
    changed=copy.deepcopy(data['native_decoder']);changed[0]['code']['slot']=1
    with pytest.raises(ValueError):checker.check_native_decoder(changed,native)


def test_complex_mixed_control_keeps_offdiagonal_phase(data):
    f=copy.deepcopy(data['fixtures'][-1]);f['sources'][0]['cuts'][1]['radiation'][0][1]=['1/6','0','0','0']
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[-1])
