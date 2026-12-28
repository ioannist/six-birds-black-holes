import copy
import importlib.util
import json
from fractions import Fraction
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('coherent_checker',ROOT/'scripts/check_coherent_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def payload():return json.loads((ROOT/'certificates/coherent_v1/models.json').read_text())


def test_unknown_formation_cz_requires_the_full_inaccessible_environment():
    f=payload()['fixtures'][1];cell=f['clocks'][1]['cuts'][0]
    assert cell['wrong_complement_decoupled'] and not cell['decoupled']
    assert checker.scalar(cell['decoupling_gap'])>0
    assert f['collapse_times']=={'descriptive':1,'operational':1,'coherent':2}
    # Different formation-specific phase corrections cannot be supplied as
    # one unknown-formation channel. The original conditioned states differ.
    _,conditioned,_=checker.initial_sources(f['spec'])
    for g in f['spec']['schedule'][0]['gates']:
        for s in conditioned.values():s.gate(g['name'],*g['wires'])
    plus=checker.reduced(checker.full_stabilizer_density(conditioned[0]),[0,2],3)
    minus=checker.reduced(checker.full_stabilizer_density(conditioned[1]),[0,2],3)
    assert plus==checker.bell_target(2) and minus!=plus
    Z=checker.sp.kronecker_product(checker.sp.eye(2),checker.sp.diag(1,-1))
    assert Z*minus*Z==plus and Z*plus*Z!=plus


def test_classical_copy_is_available_before_coherent_recovery():
    f=payload()['fixtures'][2];row=f['clocks'][1];cell=row['cuts'][0]
    assert row['classical_budgets']['operational']['minimum']==0
    assert row['coherent_budget']['minimum']==1
    assert not cell['decoupled'] and 'no_recovery' in cell
    assert cell['no_recovery']['pauli_x']==1
    assert checker.read_matrix(cell['reference_access'],4,4)==checker.sp.diag(checker.sp.Rational(1,2),0,0,checker.sp.Rational(1,2))


def test_off_source_completion_is_needed_for_a_physical_channel():
    f=payload()['fixtures'][3];cell=f['clocks'][0]['cuts'][-1];proof=cell['channel']
    dr,da=2,8;ops=[checker.read_matrix(K,dr,da) for K in proof['kraus']]
    good=ops[:proof['good_count']]
    P=sum((K.conjugate().T*K for K in good),checker.sp.zeros(da))
    assert P!=checker.sp.eye(da) and P*P==P
    assert sum((K.conjugate().T*K for K in ops),checker.sp.zeros(da))==checker.sp.eye(da)
    RA=checker.read_matrix(cell['reference_access'],dr*da,dr*da)
    L=[checker.sp.kronecker_product(checker.sp.eye(dr),K) for K in good]
    assert sum((K*RA*K.conjugate().T for K in L),checker.sp.zeros(4))==checker.bell_target(2)


def test_two_diary_recovery_returns_all_bell_coherences():
    f=payload()['fixtures'][-1];cell=f['clocks'][-1]['cuts'][0]
    target=checker.read_matrix(cell['channel']['output'],16,16)
    assert target==checker.bell_target(4)
    assert target[0,15]==checker.sp.Rational(1,4)
    assert f['clocks'][0]['coherent_budget']['minimum']==2


@pytest.mark.parametrize('mutation',['source','environment','off_source_completion','wrong_channel',
    'wrong_output','zero_null','false_null','minimum','exclusions','subset'])
def test_coherent_checker_rejects_false_physical_certificates(mutation):
    index=3 if mutation=='off_source_completion' else 1 if mutation in ('source','environment','zero_null','false_null') else 0
    f=copy.deepcopy(payload()['fixtures'][index]);expected=checker.expected_specs()[index]
    initial=f['clocks'][0];success=initial['cuts'][-1];failed=f['clocks'][1]['cuts'][0]
    if mutation=='source':failed['reference_access'][0][0]=['0','0','0','0']
    elif mutation=='environment':failed['formation_environment']=[]
    elif mutation=='off_source_completion':
        proof=success['channel']
        for K in proof['kraus'][proof['good_count']:]:
            for row in K:
                for i in range(len(row)):row[i]=['0','0','0','0']
    elif mutation=='wrong_channel':
        for K in success['channel']['kraus']:
            for i,value in enumerate(K[1]):K[1][i]=[str(-Fraction(q)) for q in value]
    elif mutation=='wrong_output':success['channel']['output'][0][3]=['0','0','0','0']
    elif mutation=='zero_null':failed['no_recovery']['input_operator']=[[['0','0','0','0'] for _ in range(2)] for _ in range(2)]
    elif mutation=='false_null':
        proof=failed['no_recovery'];proof['pauli_x']=0;proof['pauli_z']=1
        proof['input_operator']=[[['1','0','0','0'],['0','0','0','0']],[['0','0','0','0'],['-1','0','0','0']]]
    elif mutation=='minimum':initial['coherent_budget']['minimum']=0
    elif mutation=='exclusions':initial['coherent_budget']['excluded']=[]
    elif mutation=='subset':initial['cuts'].pop()
    with pytest.raises(ValueError):checker.check_fixture(f,expected)
