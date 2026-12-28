import importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('classical_converse_checker',ROOT/'scripts/check_classical_converse_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)

def payload():return json.loads((ROOT/'certificates/classical_converse_v1/models.json').read_text())

def test_original_formation_cz_retains_classical_return_with_coherent_phase_loss():
    f=payload()['fixtures'][1];cell=f['clocks'][1]['cuts'][0]
    assert f['common_preparation']==[dict(name='h',wires=[1]),dict(name='cx',wires=[1,2])]
    assert cell['success'] and cell['pairs'][0]['orthogonal'] and cell['formation_environment']==[2]
    old=json.loads((ROOT/'certificates/coherent_v1/models.json').read_text())
    assert not old['fixtures'][1]['clocks'][1]['cuts'][0]['decoupled']

def test_common_word_keeps_both_diary_bits_and_all_averaged_pairs():
    f=payload()['fixtures'][-1]
    assert f['basis_inputs']==[0,1,2,3]
    assert f['common_preparation']==[dict(name='h',wires=[2]),dict(name='cx',wires=[2,3])]
    assert len(f['clocks'][0]['purified_densities'])==4
    cell=f['clocks'][-1]['cuts'][0]
    assert len(cell['pairs'])==6 and all(p['orthogonal'] for p in cell['pairs'])
    assert cell['success'] and cell['rank']==3

def test_equal_or_orthogonal_conditioned_catalog_does_not_imply_averaged_pair_law():
    c=payload()['mixture_control'];checker.check_control(c)
    assert not c['equal'] and not c['orthogonal'] and c['diagonal_injective'] and not c['operational']

@pytest.mark.parametrize('mutation',['word','diary_word','purifier_wire','reference','missing_ef',
    'purified_phase','physical_average','gram','omit_pair','pair_label','pair_flag','overlap',
    'response','residual','rank','logical','formation','conditioned','coverage','source'])
def test_checker_rejects_false_averaged_primary_converses(mutation):
    f=payload()['fixtures'][0];row=f['clocks'][0];c=row['cuts'][0]
    zero=['0','0','0','0'];one=['1','0','0','0']
    if mutation=='word':f['common_preparation'].pop()
    elif mutation=='diary_word':f['common_preparation'].insert(0,dict(name='x',wires=[0]))
    elif mutation=='purifier_wire':f['common_preparation'][1]['wires'][1]=0
    elif mutation=='reference':c['reference']=[0]
    elif mutation=='missing_ef':c['formation_environment']=[];c['complement'].remove(2)
    elif mutation=='purified_phase':row['purified_densities'][0][0][6]=['-1/2','0','0','0']
    elif mutation=='physical_average':row['physical_averages'][0][0][0]=one
    elif mutation=='gram':row['audit_gram'][0][0]=one
    elif mutation=='omit_pair':c['pairs'].pop()
    elif mutation=='pair_label':c['pairs'][0]['right']=0
    elif mutation=='pair_flag':c['pairs'][0]['orthogonal']=True
    elif mutation=='overlap':c['pairs'][0]['overlap']=zero
    elif mutation=='response':c['diagonal_response'][0][0]=one
    elif mutation=='residual':c['diagonal_residual'][0][0]=zero
    elif mutation=='rank':c['rank']=1
    elif mutation=='logical':c['collision']['logical_difference'][0][0]=zero
    elif mutation=='formation':c['collision']['left_formation']=2
    elif mutation=='conditioned':c['collision']['conditioned_density'][0][0]=zero
    elif mutation=='coverage':row['cuts'].pop()
    elif mutation=='source':f['spec']['schedule'][0]['gates']=[dict(name='x',wires=[0])]
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[0])

@pytest.mark.parametrize('mutation',['branches','average','overlap','operational'])
def test_checker_rejects_mixture_converse_conflation(mutation):
    c=payload()['mixture_control']
    if mutation=='branches':c['conditioned_bits'][0]=[0,0,0,0]
    elif mutation=='average':c['averages'][0][0][0]=['1','0','0','0']
    elif mutation=='overlap':c['overlap']=['0','0','0','0']
    else:c['operational']=True
    with pytest.raises(ValueError):checker.check_control(c)
