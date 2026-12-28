import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('quantum_code_checker',ROOT/'scripts/check_quantum_code_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
ZERO=['0','0','0','0'];ONE=['1','0','0','0'];HALF=['1/2','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/quantum_codes_v1/models.json').read_text())

@pytest.fixture(scope='module')
def results(data):return [[(checker.scalar(r['squared_bell_fidelity']),r['exact']) for r in c['runs']] for c in data['codes']]


def original_expected(row):
    parts=row['id'].split('/')
    return int(parts[0][1:]),int(parts[1][1:]),copy.deepcopy(row['word']),int(parts[2][1:])


def test_complete_quantum_code_class_and_changed_zero_boundary(data,results):
    assert len(data['codes'])==158 and sum(not c['word'] for c in data['codes'])==3
    checker.check_profiles(data['profiles'],data['codes'],results,checker.fixed_sources())
    p={(r['source'],r['ancilla_cap'],r['depth']):r for r in data['profiles']}
    assert checker.scalar(p['h',0,0]['maximum_fidelity'])==0
    assert checker.scalar(p['h',1,0]['maximum_fidelity'])==checker.sp.Rational(1,4)
    assert not p['h',1,0]['exact'] and p['h',1,1]['exact']


def test_charged_basis_flip_and_classical_measurement_have_different_targets(data):
    checker.check_controls(data['controls'],checker.fixed_sources())
    assert checker.scalar(data['controls']['basis_flip']['fidelity'])==checker.sp.Rational(1,2)
    assert checker.scalar(data['controls']['classical_x_measurement']['fidelity'])==checker.sp.Rational(1,4)
    assert data['controls']['classical_x_measurement']['exact'] is False


def test_original_two_diary_quantum_code_restores_whole_formation_purification(data):
    row=data['terminal'][-1]
    assert row['spec']['m']==2 and row['formation_environment']==[5]
    assert checker.check_terminal(row,checker.expected_specs()[-1])==2


@pytest.mark.parametrize('mutation',['id','ancillas','width','word','cost','output','chart','classical',
    'history','kraus_coverage','postselection','operator','source','output_density','fidelity','exact'])
def test_rejects_unlawful_or_false_quantum_code_outputs(data,mutation):
    original=next(c for c in data['codes'] if c['id']=='a0/w1/q0')
    expected=original_expected(original);row=copy.deepcopy(original);run=row['runs'][1]
    if mutation=='id':row['id']='a0/w0/q0'
    elif mutation=='ancillas':row['ancillas']=1
    elif mutation=='width':row['width']=2
    elif mutation=='word':row['word'][0]['gates'][0]['name']='x'
    elif mutation=='cost':row['costs']['depth']=0
    elif mutation=='output':row['output']=[]
    elif mutation=='chart':row['wire_chart']='free output basis flip'
    elif mutation=='classical':row['classical_readout']='select only outcome zero'
    elif mutation=='history':row['histories'].append([[1]])
    elif mutation=='kraus_coverage':row['kraus'].pop()
    elif mutation=='postselection':row['kraus'][0]=[[ONE,ZERO],[ZERO,ONE]]
    elif mutation=='operator':row['kraus'][0][0][0]=ZERO
    elif mutation=='source':run['source']='s'
    elif mutation=='output_density':run['output'][0][3]=ZERO
    elif mutation=='fidelity':run['squared_bell_fidelity']=ZERO
    elif mutation=='exact':run['exact']=False
    with pytest.raises(ValueError):checker.check_code(row,expected,checker.fixed_sources())


def test_full_reference_state_is_checked_even_when_fidelity_is_unchanged(data):
    row=copy.deepcopy(next(c for c in data['codes'] if c['id']=='a1/w0/q1'))
    expected=original_expected(row);P=checker.read_matrix(row['runs'][1]['output'],4,4)
    permutation=[0,2,1,3];swapped=P.extract(permutation,permutation)
    assert checker.bell_fidelity(P)==checker.bell_fidelity(swapped)==checker.sp.Rational(1,4)
    row['runs'][1]['output']=[[row['runs'][1]['output'][i][j] for j in permutation] for i in permutation]
    with pytest.raises(ValueError):checker.check_code(row,expected,checker.fixed_sources())


def test_forgetting_all_measurement_branches_is_required(data):
    original=next(c for c in data['codes'] if c['ancillas']==0 and c['word']==[dict(kind='measure',axes=['x'])])
    row=copy.deepcopy(original);row['kraus'].pop()
    with pytest.raises(ValueError):checker.check_code(row,original_expected(original),checker.fixed_sources())


@pytest.mark.parametrize('mutation',['coverage','binding','candidates','maximum','witness','exact','tolerances','threshold'])
def test_rejects_false_bounded_optima_and_tolerance_profiles(data,results,mutation):
    rows=copy.deepcopy(data['profiles']);row=next(r for r in rows if (r['source'],r['ancilla_cap'],r['depth'])==('h',1,0))
    if mutation=='coverage':rows.pop()
    elif mutation=='binding':row['depth']=1
    elif mutation=='candidates':row['code_indices'].pop()
    elif mutation=='maximum':row['maximum_fidelity']=ONE
    elif mutation=='witness':row['witness']=0
    elif mutation=='exact':row['exact']=True
    elif mutation=='tolerances':row['tolerances'].pop()
    elif mutation=='threshold':row['tolerances'][3]['success']=False
    with pytest.raises(ValueError):checker.check_profiles(rows,data['codes'],results,checker.fixed_sources())


@pytest.mark.parametrize('mutation',['compiled','inverse','program','cost','ancillas','physical_output','reference',
    'formation_environment','histories','operator','kraus','initial','source','restored','ef_output','ref_output',
    'fidelity','formation_coverage','formation_label','formation_source','formation_output','formation_fidelity'])
def test_rejects_false_original_purified_compiler_returns(data,mutation):
    row=copy.deepcopy(data['terminal'][1])
    if mutation=='compiled':row['compiled_word'].pop()
    elif mutation=='inverse':row['inverse'][0]['name']='x'
    elif mutation=='program':row['program'].append(dict(kind='measure',axes=['z','z']))
    elif mutation=='cost':row['costs']['measurement_rounds']=1
    elif mutation=='ancillas':row['ancillas']=1
    elif mutation=='physical_output':row['physical_output']=[]
    elif mutation=='reference':row['reference']=[3]
    elif mutation=='formation_environment':row['formation_environment']=[]
    elif mutation=='histories':row['histories'].append([])
    elif mutation=='operator':row['inverse_operator'][0][0]=ZERO
    elif mutation=='kraus':row['kraus'].pop()
    elif mutation=='initial':row['initial_purified'][0][0]=ZERO
    elif mutation=='source':row['original_purified'][0][0]=ZERO
    elif mutation=='restored':row['restored'][0][0]=ZERO
    elif mutation=='ef_output':row['reference_environment_output'][0][-1]=ONE
    elif mutation=='ref_output':row['reference_output'][0][0]=ZERO
    elif mutation=='fidelity':row['fidelity']=HALF
    elif mutation=='formation_coverage':row['conditioned'].pop()
    elif mutation=='formation_label':row['conditioned'][0]['formation']=1
    elif mutation=='formation_source':row['conditioned'][0]['source'][0][0]=ZERO
    elif mutation=='formation_output':row['conditioned'][0]['output'][0][0]=ZERO
    elif mutation=='formation_fidelity':row['conditioned'][0]['fidelity']=HALF
    with pytest.raises(ValueError):checker.check_terminal(row,checker.expected_specs()[1])


def test_rejects_wrong_diary_wire_chart_with_the_right_output_dimension(data):
    row=copy.deepcopy(data['terminal'][-1]);row['logical_wire_order'].reverse()
    with pytest.raises(ValueError):checker.check_terminal(row,checker.expected_specs()[-1])


@pytest.mark.parametrize('mutation',['basis_price','basis_fidelity','basis_output','measurement_output','measurement_exact'])
def test_rejects_target_or_resource_conflations(data,mutation):
    row=copy.deepcopy(data['controls'])
    if mutation=='basis_price':row['basis_flip']['actual_gate_cost']=0
    elif mutation=='basis_fidelity':row['basis_flip']['fidelity']=ONE
    elif mutation=='basis_output':row['basis_flip']['output'][0][0]=ZERO
    elif mutation=='measurement_output':row['classical_x_measurement']['output'][0][1]=ZERO
    elif mutation=='measurement_exact':row['classical_x_measurement']['exact']=True
    with pytest.raises(ValueError):checker.check_controls(row,checker.fixed_sources())


@pytest.mark.parametrize('mutation',['adaptive','output_dimension','chart','postselection','code_coverage','source'])
def test_rejects_silent_changes_of_the_coherent_language(data,mutation):
    row=copy.deepcopy(data)
    if mutation=='adaptive':row['convention']['fixed_in_advance']=False
    elif mutation=='output_dimension':row['convention']['outputs']='all wire subsets regardless of logical dimension'
    elif mutation=='chart':row['convention']['charts']='arbitrary basis permutations'
    elif mutation=='postselection':row['convention']['classical_history']='postselect successful outcome'
    elif mutation=='code_coverage':row['codes'].pop()
    elif mutation=='source':row['sources'][1]['density'][0][0]=ZERO
    with pytest.raises(ValueError):checker.check_payload(row)
