import copy
import importlib.util
import json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('recorded_checker',ROOT/'scripts/check_recorded_instrument_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
ZERO=['0','0','0','0'];ONE=['1','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/recorded_instruments_v1/models.json').read_text())


def test_hidden_private_branches_and_rectangular_recorded_output(data):
    inputs=checker.fixed_inputs();ops=checker.fixed_instruments()
    for name in ('hidden','read_z','y'):
        row=next(r for r in data['instruments'] if r['name']==name)
        checker.check_instrument(row,ops[name],inputs)
    hidden=next(r for r in data['instruments'] if r['name']=='hidden')
    assert hidden['hidden']==2 and hidden['outcomes']==2 and len(hidden['cases'][0]['recorded'])==4
    read=next(r for r in data['instruments'] if r['name']=='read_z')
    assert read['output']==1 and len(read['cases'][0]['recorded'])==2


def test_static_effect_equality_does_not_identify_continuations(data):
    rows={r['name']:r for r in data['instruments']}
    assert [r['probabilities'] for r in rows['z']['cases']]==[r['probabilities'] for r in rows['reset_z']['cases']]
    seq={(r['first'],r['second']):r for r in data['composition']}
    z=seq['z','z']['cases'][1]['probabilities']
    reset=seq['reset_z','z']['cases'][1]['probabilities']
    assert z!=reset and z[-1]==ONE and reset[2]==ONE


def test_joint_instrument_defeats_separate_record_factorization(data):
    checker.check_xor(data['xor'])
    assert data['xor']['joint_decode']==[0,1,1,0]


@pytest.mark.parametrize('mutation',['hidden','operator','omit_outcome','branch','probability','zero_branch',
    'record_coherence','forgotten','reference','rectangular','complex_adjoint'])
def test_rejects_wrong_recorded_channel_semantics(data,mutation):
    name='hidden' if mutation=='hidden' else 'read_z' if mutation=='rectangular' else 'y' if mutation=='complex_adjoint' else 'z'
    row=copy.deepcopy(next(r for r in data['instruments'] if r['name']==name))
    c=row['cases'][0]
    if mutation=='hidden':row['operators'][0].pop()
    elif mutation=='operator':row['operators'][0][0][0][0]=ZERO
    elif mutation=='omit_outcome':c['branches'].pop()
    elif mutation=='branch':c['branches'][0][0][0]=ZERO
    elif mutation=='probability':c['probabilities'][0]=ZERO
    elif mutation=='zero_branch':c['branches'][1][0][0]=ONE
    elif mutation=='record_coherence':c['recorded'][0][-1]=ONE
    elif mutation=='forgotten':c['forgotten'][0][0]=ZERO
    elif mutation=='reference':row['reference_recorded'][0][0]=ZERO
    elif mutation=='rectangular':row['output']=2
    elif mutation=='complex_adjoint':row['cases'][4]['branches'][0][0][1]=['0','0','1/2','0']
    with pytest.raises(ValueError):checker.check_instrument(row,checker.fixed_instruments()[name],checker.fixed_inputs())


@pytest.mark.parametrize('mutation',['reverse_order','first_record','sequential','joint_probability','source'])
def test_rejects_wrong_physical_continuation(data,mutation):
    row=copy.deepcopy(next(r for r in data['composition'] if (r['first'],r['second'])==('z','x')))
    c=row['cases'][0];M=checker.fixed_instruments()['z'];N=checker.fixed_instruments()['x']
    if mutation=='reverse_order':M,N=N,M
    elif mutation=='first_record':c['recorded']=c['recorded'][:4]
    elif mutation=='sequential':c['sequential'][0][0]=ONE
    elif mutation=='joint_probability':c['probabilities'][2]=ONE
    elif mutation=='source':c['source']='one'
    with pytest.raises(ValueError):checker.check_composition(row,M,N,checker.fixed_inputs())


@pytest.mark.parametrize('mutation',['word','rounds','histories','operator','branch','law','record','omit_map','mask','pushforward','success'])
def test_rejects_incomplete_or_false_program_returns(data,mutation):
    row=copy.deepcopy(next(r for r in data['programs']['words'] if r['word']==['z','x']))
    if mutation=='word':row['word'].reverse()
    elif mutation=='rounds':row['rounds']=0
    elif mutation=='histories':row['histories'].pop()
    elif mutation=='operator':row['operators'][0][0][1]=ONE
    elif mutation=='branch':row['runs'][0]['branches'][0][0][0]=ONE
    elif mutation=='law':row['runs'][0]['probabilities'][0]=ONE
    elif mutation=='record':row['runs'][0]['recorded'][0][-1]=ONE
    elif mutation=='omit_map':row['codes'].pop()
    elif mutation=='mask':row['codes'][0]['mask']=1
    elif mutation=='pushforward':row['codes'][0]['probability_one'][0]=ONE
    elif mutation=='success':row['codes'][0]['success']=True
    with pytest.raises(ValueError):checker.check_word(row,('z','x'),checker.program_sources(data['programs']['source']),checker.fixed_instruments())


@pytest.mark.parametrize('mutation',['adaptive','ancillas','alphabet','processing','currency','retention','bound','coverage','minimum','source'])
def test_rejects_changed_language_or_false_minimum(data,mutation):
    p=copy.deepcopy(data['programs'])
    if mutation=='adaptive':p['convention']['adaptive']=True
    elif mutation=='ancillas':p['convention']['ancillas']=1
    elif mutation=='alphabet':p['convention']['alphabet'].append('y')
    elif mutation=='processing':p['convention']['classical_postprocessing']='affine maps only'
    elif mutation=='currency':p['convention']['currency']='gate depth'
    elif mutation=='retention':p['convention']['retain_full_history']=False
    elif mutation=='bound':p['convention']['exhaustive_bound']=4
    elif mutation=='coverage':p['words'].pop()
    elif mutation=='minimum':p['minimum_rounds']=0
    elif mutation=='source':p['source']['schedule'][0]['gates']=[]
    with pytest.raises(ValueError):checker.check_programs(p)


@pytest.mark.parametrize('mutation',['coverage','time','cut','effect','none','formation','source_state','probability','source'])
def test_rejects_unpaid_original_source_nondisturbance(data,mutation):
    row=copy.deepcopy(data['primary'][0]);cell=row['cells'][0];run=cell['runs'][0]
    if mutation=='coverage':row['cells'].pop()
    elif mutation=='time':cell['time']=99
    elif mutation=='cut':cell['access']=[]
    elif mutation=='effect':cell['effects'][0][0][0]=ZERO
    elif mutation=='none':cell['outcomes'].pop()
    elif mutation=='formation':run['formation']=2
    elif mutation=='source_state':run['branches'][0][0][0]=ZERO
    elif mutation=='probability':run['probabilities'][0]=ZERO
    elif mutation=='source':row['spec']['schedule'][0]['gates']=[dict(name='x',wires=[0])]
    prior=json.loads((ROOT/'certificates/classical_adequacy_v1/models.json').read_text())['fixtures'][0]
    with pytest.raises(ValueError):checker.check_primary(row,checker.expected_specs()[0],prior)


@pytest.mark.parametrize('mutation',['compatibility','joint_law','first_split','second_split','readout'])
def test_rejects_false_joint_access_controls(data,mutation):
    row=copy.deepcopy(data['xor'])
    if mutation=='compatibility':row['second'][0][0][0]=ZERO
    elif mutation=='joint_law':row['rows'][0]['joint_probabilities'][0]=ZERO
    elif mutation=='first_split':row['first_split']=[[0,0],[1,0]]
    elif mutation=='second_split':row['second_split']=[[0,0],[0,1]]
    elif mutation=='readout':row['joint_decode']=[0,0,0,0]
    with pytest.raises(ValueError):checker.check_xor(row)
