"""Adversarial semantic mutation tests for the exact channel/readout return."""
import copy,importlib.util,json
from pathlib import Path
import pytest
import sympy as sp
from six_birds_bh.channel_partner import decoder,local_instrument
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('channel_partner_checker',ROOT/'scripts/check_channel_partner_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
BAD=['7/8','0','0','0']
ZERO=['0','0','0','0']


@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/channel_partner_v1/models.json').read_text())


def test_original_CPTP_full_recorded_and_continuation_return(data):
    assert checker.check_payload(data)==dict(fixtures=3,rectangular_kraus_operators=20,
        globally_nonprojective_effects=6,full_recorded_returns=6,whole_continuation_returns=12,
        negative_controls=12,inaccessible_correlated_complement=True,
        quantum_decoder_output_replaced=False,exhaustive_CPTP_enumeration=False,full_C5_class_coverage=False)


@pytest.mark.parametrize('junk',[False,True])
def test_producer_global_channel_and_positive_canonical_instrument(junk):
    Ks=decoder(junk);Ms,roots=local_instrument(junk);dim=8 if junk else 4
    assert len(Ks)==(10 if junk else 5)
    assert sum((K.conjugate().T*K for K in Ks),sp.zeros(dim)).applyfunc(sp.simplify)==sp.eye(dim)
    assert Ms[0]+Ms[1]==sp.eye(dim)
    for t,(M,K) in enumerate(zip(Ms,roots,strict=True)):
        Z=sp.zeros(2);Z[t,t]=1
        pulled=sum((A.conjugate().T*Z*A for A in Ks),sp.zeros(dim)).applyfunc(sp.simplify)
        assert pulled==M and (K*K).applyfunc(sp.simplify)==M
        assert M*M!=M and all(e>=0 for e in K.eigenvals())


@pytest.mark.parametrize('field',list(checker.SCOPE))
def test_rejects_scope_strengthening_and_unpaid_quantum_return(data,field):
    d=copy.deepcopy(data);v=d['scope'][field]
    d['scope'][field]=not v if type(v) is bool else 'arbitrary quantum output'
    with pytest.raises(ValueError):checker.check_payload(d)


# These change actual mathematical factors, states, operators, or paid resources.
# Cached expected reconstruction never reads the supplied payload, so internally
# consistent probability-only lies also fail against the original source.
MUTATIONS=[
 ('spec','n'),('spec','diary'),('spec','emission_order',0),('spec','schedule',0,'gates',0,'name'),
 ('cut',),('interior',),('outgoing',),('early',0),('environment',),('discarded_junk',),
 ('full',0,0),('local_BE',0,0),('channel','input_dimension'),('channel','output_dimension'),
 ('channel','kraus',0,0,0),('channel','decoded_BE',0,3),
 ('effects',0,0,0),('positive_square_roots',0,0,0),('nonprojectivity',0),
 ('target_recorded',0,0,0),('outgoing_recorded',0,0,0),('full_recorded_gaps',0),
 ('forgotten_disturbance',),('complement_correlation_gap',),
 ('exterior_program',0,'kind'),('exterior_program',0,'wires',0),('exterior_program',0,'axes',0),
 ('resources','gate_depth'),('resources','measurement_rounds'),('resources','instruction_depth'),
 ('resources','ancillas'),('resources','measured_qubits'),('resources','free_classical_processing'),
 ('continuation','gates',0,'name'),('continuation','measurement','wires',0),
 ('continuation','target_law',0),('continuation','outgoing_law',0),('continuation','full_recorded_gaps',0),
 ('controls','flag_one','spec','schedule',0,'gates',-1,'name'),
 ('controls','flag_one','full',0,0),('controls','flag_one','decoded_BE',0,0),
 ('controls','flag_one','bell_gap'),('controls','flag_one','recorded_gaps',0),
 ('controls','all_Z_BC','measured_wires',1),('controls','all_Z_BC','retained_record'),
 ('controls','all_Z_BC','retained_probabilities',0),('controls','all_Z_BC','full_recorded_gaps',0),
 ('controls','all_Z_BC','Y_C_zero_before',0),('controls','all_Z_BC','Y_C_zero_after',0),
 ('controls','nonpositive_backaction','post_unitary','name'),
 ('controls','nonpositive_backaction','probabilities',0),('controls','nonpositive_backaction','full_recorded_gaps',0),
 ('controls','coherent_quantum_output','decoded_BE',0,3),
 ('controls','coherent_quantum_output','after_outgoing_Z',0,3),('controls','coherent_quantum_output','gap')]


@pytest.mark.parametrize('path',MUTATIONS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_false_source_Bell_readout_full_state_and_resources(data,path):
    r=copy.deepcopy(data['fixtures'][0]);obj=r
    for key in path[:-1]:obj=obj[key]
    old=obj[path[-1]]
    if type(old) is bool:changed=not old
    elif type(old) is int:changed=old+1
    elif type(old) is str:changed='unsupported'
    elif type(old) is list and len(old)==4 and all(type(v) is str for v in old):
        changed=BAD if old!=BAD else ZERO
    else:changed=['unsupported']
    obj[path[-1]]=changed
    with pytest.raises(ValueError):checker.check_fixture(r,0)


@pytest.mark.parametrize('field',['kraus','effects','positive_square_roots','target_recorded','outgoing_recorded'])
def test_rejects_missing_channel_and_branch_coverage(data,field):
    r=copy.deepcopy(data['fixtures'][0]);target=r['channel'] if field=='kraus' else r
    target[field].pop()
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_probability_consistent_extra_measurement(data):
    r=copy.deepcopy(data['fixtures'][0])
    # Overmeasure C in Z while retaining only B. All B probabilities remain 1/2.
    r['exterior_program'][0]['wires'].append(2);r['exterior_program'][0]['axes'].append('z')
    r['resources']['measured_qubits']=2
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_correlated_purifier_measurement_and_erasure(data):
    r=copy.deepcopy(data['fixtures'][2]);r['early'].append(5);r['environment']=[]
    with pytest.raises(ValueError):checker.check_fixture(r,2)


def test_rejects_equal_POVM_but_nonpositive_square_root(data):
    r=copy.deepcopy(data['fixtures'][2]);K=checker.reconstruct(2)['positive_square_roots'][0]
    # A sign change preserves K†K and outcome probabilities exactly, but the
    # claimed operator ceases to be the canonical positive square root.
    r['positive_square_roots'][0]=[[checker.pack(-checker.sp.sympify(v[0])-checker.sp.sympify(v[1])*sp.sqrt(2)
        -sp.I*checker.sp.sympify(v[2])-sp.I*checker.sp.sympify(v[3])*sp.sqrt(2)) for v in row] for row in K]
    with pytest.raises(ValueError):checker.check_fixture(r,2)


def test_rejects_wrong_source_even_with_declared_Bell_success(data):
    r=copy.deepcopy(data['fixtures'][0]);r['spec']=copy.deepcopy(r['controls']['flag_one']['spec'])
    r['full']=r['controls']['flag_one']['full']
    with pytest.raises(ValueError):checker.check_fixture(r,0)


def test_rejects_extra_unsupported_payload_claim(data):
    r=copy.deepcopy(data['fixtures'][0]);r['optimal_decoder_cost']=0
    with pytest.raises(ValueError):checker.check_fixture(r,0)
