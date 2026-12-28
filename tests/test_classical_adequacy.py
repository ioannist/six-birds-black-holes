import copy
import importlib.util
import json
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('classical_adequacy_checker',ROOT/'scripts/check_classical_adequacy_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def payload():return json.loads((ROOT/'certificates/classical_adequacy_v1/models.json').read_text())


def test_primary_unknown_formation_separates_actual_diagonal_and_coherent_targets():
    data=payload()
    for index in [1,2]:
        cell=data['fixtures'][index]['clocks'][1]['cuts'][0]
        assert cell['operational'] and cell['adequate']
        assert checker.read_matrix(cell['target_residual'],3,3)==checker.sp.zeros(3)
        assert checker.read_matrix(cell['coherent_residual'],3,3)!=checker.sp.zeros(3)
        assert checker.read_matrix(cell['decoder']['factor_return'],3,1)==checker.sp.Matrix([1,0,0])
    cz=data['fixtures'][1]
    assert checker.read_matrix(cz['clocks'][1]['audit_gram'],1,1)==checker.sp.eye(1)/2
    assert len(cz['clocks'][1]['cuts'][0]['decoder']['uniform_outputs'])==4


def test_two_diary_classical_target_retains_all_three_diagonal_directions():
    f=payload()['fixtures'][-1]
    assert f['logical_labels']==[[0,1],[0,2],[0,3]]
    D=checker.read_matrix(f['target_embedding'],15,3)
    assert D.rank()==3 and D.T*D==checker.sp.eye(3)
    assert checker.read_matrix(f['clocks'][0]['audit_gram'],3,3)==checker.sp.eye(3)/2
    assert f['clocks'][-1]['cuts'][0]['operational']


def test_total_decoder_keeps_a_positive_completion_off_source_support():
    proof=payload()['fixtures'][2]['clocks'][-1]['cuts'][0]['decoder']
    E=checker.read_matrix(proof['failure'],4,4)
    assert E[1,1]==1
    rho=checker.sp.diag(0,1,0,0)
    ops=[checker.read_matrix(K,2,4) for K in proof['kraus']]
    output=sum((K*rho*K.conjugate().T for K in ops),checker.sp.zeros(2))
    assert output==checker.sp.diag(1,0)
    assert sum((K.conjugate().T*K for K in ops),checker.sp.zeros(4))==checker.sp.eye(4)


def test_general_biased_bitflip_linear_inverse_is_not_a_physical_classical_decoder():
    c=payload()['converse'];checker.check_converse(c)
    assert checker.read_matrix(c['linear_residual'],1,1)==checker.sp.zeros(1)
    assert not c['operational_recovery']
    assert checker.read_matrix(c['forced_inverse_basis_zero'],2,2)[1,1]<0


@pytest.mark.parametrize('mutation',['physical_direction','gram','probe','diagonal_residual','target_embedding',
    'target_residual','coherent_residual','rank','base','epsilon','coverage','kraus','linear_map','factor',
    'uniform','none','fallback'])
def test_checker_rejects_false_classical_physical_bridges(mutation):
    f=payload()['fixtures'][1];row=f['clocks'][1];cell=row['cuts'][0]
    zero=['0','0','0','0'];one=['1','0','0','0']
    if mutation=='physical_direction':row['physical_directions'][0][0][0]=one
    elif mutation=='gram':row['audit_gram'][0][0]=one
    elif mutation=='probe':cell['observation'][0][0]=one
    elif mutation=='diagonal_residual':cell['diagonal_residual'][0][0]=one
    elif mutation=='target_embedding':f['target_embedding'][1][0]=one
    elif mutation=='target_residual':cell['target_residual'][1][1]=one
    elif mutation=='coherent_residual':cell['coherent_residual'][1][1]=zero
    elif mutation=='rank':cell['rank']=0
    elif mutation=='base':f['logical_base'][0][0]=['1/2','0','0','0']
    elif mutation=='epsilon':f['path_epsilon']=zero
    elif mutation=='coverage':row['cuts'].pop()
    elif mutation=='kraus':cell['decoder']['kraus'].pop()
    elif mutation=='linear_map':cell['decoder']['linear_map'][0][0]=zero
    elif mutation=='factor':cell['decoder']['factor_return'][0][0]=zero
    elif mutation=='uniform':cell['decoder']['uniform_outputs'][1]['output'][0][0]=zero
    elif mutation=='none':cell['decoder']['none_probabilities'][0]=one
    elif mutation=='fallback':cell['decoder']['fallback']=1
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[1])


@pytest.mark.parametrize('field',['classical_states','linear_scale','forced_inverse_basis_zero','operational_recovery'])
def test_checker_rejects_classical_converse_conflation(field):
    c=payload()['converse']
    if field=='classical_states':c[field][0][0][0]=['1','0','0','0']
    elif field=='linear_scale':c[field]=['1','0','0','0']
    elif field=='forced_inverse_basis_zero':c[field][1][1]=['1/2','0','0','0']
    else:c[field]=True
    with pytest.raises(ValueError):checker.check_converse(c)
