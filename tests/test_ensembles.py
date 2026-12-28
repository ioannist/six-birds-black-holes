import copy
import importlib.util
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp

from six_birds_bh.circuits import DenseState,initial_state

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
spec=importlib.util.spec_from_file_location('ensemble_checker',ROOT/'scripts/check_ensemble_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
from check_small_models import pauli_matrix,unitary


def payload():return json.loads((ROOT/'certificates/ensemble_v1/models.json').read_text())


def test_three_wire_tropical_distribution_and_conditional_island_discrepancy():
    data=payload();orbit=data['orbit'];summary=orbit['summary']
    assert len(orbit['states'])==1080
    assert summary['tropical_count']==576 and summary['tropical_fraction']=='8/15'
    first=summary['conditional_rows'][0]
    assert first['rows'][0]['probabilities']=={'0':'1/3','1':'2/3'}
    second=summary['conditional_rows'][1]['rows']
    assert second[0]['probabilities']=={'0':'3/5','1':'2/5'}
    assert second[1]['probabilities']=={'0':'1/5','1':'4/5'}
    assert second[1]['island_tv']=='1/5'
    checker.check_summary(summary,orbit['trajectories'],3,0)


def test_operator_image_checker_matches_full_two_wire_matrices():
    for gate in checker.alphabet(2):
        U=unitary(gate[0],tuple(gate[1:]))
        for x,z in itertools.product(range(4),repeat=2):
            phase=(x&z).bit_count()%4
            row=(tuple((x>>q)&1 for q in range(2)),tuple((z>>q)&1 for q in range(2)),phase)
            u,v,p=checker.image_row(row,gate)
            packed=(sum(b<<q for q,b in enumerate(u)),sum(b<<q for q,b in enumerate(v)),p)
            actual=(U*pauli_matrix((x,z,phase))*U.conjugate().T).applyfunc(sp.simplify)
            assert actual==pauli_matrix(packed)


def test_large_checker_source_algorithm_has_small_dense_ref_controls():
    gates=checker.alphabet(3)
    word=[0,3,6,2,5,11,1,8]
    for quantum in (False,True):
        state=initial_state(DenseState,n=3,m=1,k=1,quantum_diary=quantum)
        for letter in word:state.gate(gates[letter][0],*gates[letter][1:])
        actual=[state.stabilizer_entropy_bits(range(t)) for t in range(4)]
        assert checker.word_trajectory(3,word,gates,quantum)==actual


@pytest.mark.parametrize('mutation',['tropical','conditional','entropy','support_loss','mixedness'])
def test_summary_checker_rejects_false_ensemble_claims(mutation):
    orbit=payload()['orbit'];summary=copy.deepcopy(orbit['summary'])
    if mutation=='tropical':summary['tropical_count']=1080
    elif mutation=='conditional':summary['conditional_rows'][1]['rows'][1]['probabilities']={'1':'1'}
    elif mutation=='entropy':summary['conditional_rows'][0]['conditional_entropy']={'infinite':False,'log_prime_coefficients':{}}
    elif mutation=='support_loss':summary['conditional_rows'][0]['island_misspecification_infinite']=False
    else:summary['maximal_mixed_counts'][1]=1080
    with pytest.raises(ValueError):checker.check_summary(summary,orbit['trajectories'],3,0)


@pytest.mark.parametrize('mutation',['ignore_unseen','shrink_radius','false_confidence','wrong_exponent'])
def test_sampling_contract_rejects_unsupported_certainty(mutation):
    data=payload();contract=copy.deepcopy(data['confidence'])
    if mutation=='ignore_unseen':contract['event_count']=1
    elif mutation=='shrink_radius':contract['additive_radius']='1/128'
    elif mutation=='false_confidence':contract['simultaneous_failure_upper']='0'
    else:contract['exponential_argument']='128'
    with pytest.raises(ValueError):checker.check_confidence(contract,data['experiments'])


def test_conditional_interval_requires_denominator_margin():
    data=payload();summary=copy.deepcopy(data['experiments'][0]['branches'][0]['summary'])
    checker.check_intervals(summary,8)
    summary['sampling_intervals']['conditional_probabilities'][0]['rows'][0]['intervals'][0]=['0','0']
    with pytest.raises(ValueError):checker.check_intervals(summary,8)


def test_dense_orbit_checker_rejects_wrong_signed_source():
    orbit=copy.deepcopy(payload()['orbit']);orbit['states'][0][0][2]=2
    with pytest.raises(ValueError,match='physical source projector'):checker.check_orbit(orbit)
