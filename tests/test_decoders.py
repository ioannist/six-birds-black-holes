import copy
import importlib.util
import json
from pathlib import Path
import pytest
from six_birds_bh.decoders import words_at_most,word_matrix

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('decoder_checker',ROOT/'scripts/check_decoder_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def payload():return json.loads((ROOT/'certificates/decoding/first_coherent/models.json').read_text())


def test_actual_hadamard_source_has_a_same_language_nonzero_minimum():
    f=payload()['fixtures'][1]
    assert f['minimum_exact_depth']==1 and f['exact_witness']==['h']
    assert f['excluded_smaller']==[[]]
    assert checker.scalar(f['codes'][0]['squared_bell_fidelity'])==checker.Z
    assert not f['codes'][0]['exact']
    assert next(c for c in f['codes'] if c['word']==['h'])['exact']


def test_approximate_recovery_precedes_the_exact_phase_boundary():
    f=payload()['fixtures'][2]
    assert f['minimum_exact_depth']==1 and f['exact_witness']==['sdg']
    assert f['profile'][0]['maximum_squared_bell_fidelity']==['1/2','0','0','0']
    assert [v['success'] for v in f['profile'][0]['epsilon_success']]==[False,False,True,True]
    assert f['profile'][1]['maximum_squared_bell_fidelity']==['1','0','0','0']


def test_idle_control_recovers_at_zero_and_declared_inverse_words_are_lawful():
    f=payload()['fixtures'][0]
    assert f['minimum_exact_depth']==0 and f['exact_witness']==[]
    assert len(words_at_most(3))==400
    import sympy as sp
    assert word_matrix(['t','tdg'])==sp.eye(2)
    assert word_matrix(['s','h'])!=word_matrix(['h','s'])
    with pytest.raises(ValueError):word_matrix(['cx'])


def test_rational_field_and_exact_real_order_keep_small_radical_signs():
    F=checker.F
    assert checker.mul(checker.R,checker.R)==(F(1,2),F(0),F(0),F(0))
    assert checker.mul(checker.I,checker.I)==checker.neg(checker.O)
    assert checker.nonnegative((F(-7,5),F(1),F(0),F(0)))
    assert not checker.nonnegative((F(-10,7),F(1),F(0),F(0)))
    assert checker.nonnegative((F(10,7),F(-1),F(0),F(0)))
    assert not checker.nonnegative((F(7,5),F(-1),F(0),F(0)))


@pytest.mark.parametrize('mutation',['width','ancilla','output','free_gate','postprocessor','coverage',
    'word_order','denotation','depth','t_currency','source','reference','fidelity','coherent_flag',
    'witness','minimum','exclusions','tolerance','inverse'])
def test_independent_checker_rejects_false_resource_and_recovery_certificates(mutation):
    d=payload();f=d['fixtures'][0];row=f['codes'][0]
    zero=['0','0','0','0']
    if mutation=='width':d['language']['width']=2
    elif mutation=='ancilla':d['language']['fresh_ancillas']=1
    elif mutation=='output':d['language']['output_wires']=[1]
    elif mutation=='free_gate':d['language']['free_gates']=['h']
    elif mutation=='postprocessor':d['language']['classical_postprocessing']=True
    elif mutation=='coverage':f['codes'].pop()
    elif mutation=='word_order':next(c for c in f['codes'] if c['word']==['h','s'])['word']=['s','h']
    elif mutation=='denotation':row['matrix'][0][0]=zero
    elif mutation=='depth':row['depth']=1
    elif mutation=='t_currency':next(c for c in f['codes'] if c['word']==['t'])['t_count']=0
    elif mutation=='source':f['source'][0][0]=zero
    elif mutation=='reference':f['reference']=[]
    elif mutation=='fidelity':row['squared_bell_fidelity']=zero
    elif mutation=='coherent_flag':row['exact']=False
    elif mutation=='witness':f['exact_witness']=['h']
    elif mutation=='minimum':f['minimum_exact_depth']=1
    elif mutation=='exclusions':f['excluded_smaller']=[[]]
    elif mutation=='tolerance':f['profile'][0]['epsilon_success'][0]['success']=False
    elif mutation=='inverse':d['language']['inverses']['t']='t'
    with pytest.raises(ValueError):checker.check_payload(d)
