import copy
import importlib.util
import json
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('adequacy_checker',ROOT/'scripts/check_adequacy_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def payload():return json.loads((ROOT/'certificates/adequacy_v1/models.json').read_text())


def test_unknown_formation_cz_has_actual_phase_hidden_currency():
    f=payload()['fixtures'][1];row=f['clocks'][1];cell=row['cuts'][0]
    assert checker.read_matrix(row['audit_gram'],3,3)==checker.sp.eye(3)/2
    Xi=checker.read_matrix(cell['residual'],3,3)
    labels=f['logical_labels']
    assert Xi[labels.index([0,1]),labels.index([0,1])]==0
    assert Xi[labels.index([1,0]),labels.index([1,0])]==2
    assert Xi[labels.index([1,1]),labels.index([1,1])]==2
    assert not cell['adequate']
    assert all(c['adequate'] for c in f['clocks'][-1]['cuts'])


def test_two_diary_physical_tangent_keeps_all_fifteen_directions():
    f=payload()['fixtures'][-1]
    assert len(f['logical_labels'])==15
    assert checker.read_matrix(f['clocks'][0]['audit_gram'],15,15)==checker.sp.eye(15)/2
    assert len(set(checker.read_matrix(f['logical_base'],4,4).diagonal()))==4
    assert f['clocks'][-1]['cuts'][0]['adequate']


def test_invertible_linear_noisy_phase_map_has_no_positive_inverse():
    c=payload()['converse'];L=checker.read_matrix(c['response'],3,3)
    assert checker.read_matrix(c['linear_inverse'],3,3)*L==checker.sp.eye(3)
    assert checker.read_matrix(c['residual'],3,3)==checker.sp.zeros(3)
    assert not c['coherent_recovery']
    assert checker.sp.Matrix([[checker.sp.Rational(1,2),checker.sp.Rational(3,2)],
        [checker.sp.Rational(3,2),checker.sp.Rational(1,2)]]).det()<0
    checker.check_converse(c)


@pytest.mark.parametrize('mutation',['source_direction','audit_metric','probe','residual','rank',
    'symmetric_base','margin','epsilon','selected_wires','coverage','minimum_repair','repair_rows','repair_probe','repair_residual'])
def test_adequacy_checker_rejects_false_physical_bridge_certificates(mutation):
    data=payload();f=copy.deepcopy(data['fixtures'][1]);row=f['clocks'][1];cell=row['cuts'][0]
    zero=['0','0','0','0']
    if mutation=='source_direction':row['physical_directions'][0][0][0]=['1','0','0','0']
    elif mutation=='audit_metric':row['audit_gram'][0][0]=zero
    elif mutation=='probe':cell['observation'][0][0]=['1','0','0','0']
    elif mutation=='residual':cell['residual'][1][1]=zero
    elif mutation=='rank':cell['rank']=3
    elif mutation=='symmetric_base':f['logical_base'][0][0]=['1/2','0','0','0']
    elif mutation=='margin':f['logical_margin']=['1','0','0','0']
    elif mutation=='epsilon':f['basis_path_epsilon']=zero
    elif mutation=='selected_wires':cell['access']=[]
    elif mutation=='coverage':row['cuts'].pop()
    elif mutation=='minimum_repair':cell['minimum_scalar_repair']=0
    elif mutation=='repair_rows':cell['repair_rows']=[0,0]
    elif mutation=='repair_probe':cell['repair_probe'][0][1]=zero
    elif mutation=='repair_residual':cell['repaired_residual'][0][0]=['1','0','0','0']
    prior=json.loads((ROOT/'certificates/coherent_v1/models.json').read_text())['fixtures'][1]
    with pytest.raises(ValueError):checker.check_fixture(f,checker.expected_specs()[1],prior)


@pytest.mark.parametrize('mutation',['choi','inverse','phase','physical_success'])
def test_adequacy_checker_rejects_converse_conflation(mutation):
    c=copy.deepcopy(payload()['converse'])
    if mutation=='choi':c['choi'][0][3]=['1/2','0','0','0']
    elif mutation=='inverse':c['linear_inverse'][0][0]=['1','0','0','0']
    elif mutation=='phase':c['phase_bell_offdiagonal']=['1/2','0','0','0']
    else:c['coherent_recovery']=True
    with pytest.raises(ValueError):checker.check_converse(c)


def test_degenerate_pure_base_has_zero_full_spectral_margin():
    c=payload()['degenerate_base']
    checker.check_degenerate(c)
    assert checker.read_matrix(c['perturbed'],2,2)[1,1]<0


@pytest.mark.parametrize('field',['support_margin','perturbed'])
def test_adequacy_checker_rejects_degenerate_base_forgery(field):
    c=copy.deepcopy(payload()['degenerate_base'])
    if field=='support_margin':c[field]=['1/4','0','0','0']
    else:c[field][1][1]=['1/4','0','0','0']
    with pytest.raises(ValueError):checker.check_degenerate(c)


def test_actual_residual_rows_repair_the_two_hidden_phase_directions():
    c=payload()['fixtures'][1]['clocks'][1]['cuts'][0]
    assert c['minimum_scalar_repair']==2
    L=checker.read_matrix(c['observation'],4,3)
    M=checker.read_matrix(c['repair_probe'],2,3)
    assert L.col_join(M).rank()==3
    assert checker.read_matrix(c['repaired_residual'],3,3)==checker.sp.zeros(3)
