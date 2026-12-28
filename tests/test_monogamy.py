import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('monogamy_checker',ROOT/'scripts/check_monogamy_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
ZERO=['0','0','0','0'];ONE=['1','0','0','0'];NEG=['-1/2','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/monogamy_v1/models.json').read_text())


def test_exact_universal_matrix_and_original_sources(data):
    out=checker.check_payload(data)
    assert out['sharp_bound']=='3/2' and out['gap_rank']==6
    assert out['original_single_patch_split_pairs']==2
    assert out['universal_budgeted_f37_complete'] is False


def test_opposite_bell_scalar_does_not_determine_the_full_marginal(data):
    for family in ['infall','exterior']:
        rows=[r for r in data['sources'] if r['family']==family]
        opposite='exterior' if family=='infall' else 'infall'
        assert rows[0][opposite]!=rows[1][opposite]
        assert checker.scalar(rows[0][opposite+'_overlap'])==checker.scalar(rows[1][opposite+'_overlap'])==checker.sp.Rational(1,4)


def test_fixed_original_phase_schedule_has_conditional_joint_leakage(data):
    rows=data['sources'][-2:]
    assert rows[0]['spec']['schedule']==rows[1]['spec']['schedule']
    assert rows[0]['exterior']==rows[1]['exterior']
    assert rows[0]['a']==rows[1]['a'] and rows[0]['b']==rows[1]['b']
    assert [r['parity_probabilities'] for r in data['phase_joint']]==[[ONE,ZERO],[ZERO,ONE]]
    assert all(r['state_preserved'] is False for r in data['phase_joint'])


@pytest.mark.parametrize('mutation',['left','right','sum','eigenvalue','eigen_multiplicity','eigenbasis','inverse',
    'charpoly','gram_negative','gram_value','gap','sharp_density','sharp_overlap','linear_coverage','linear_coordinate','linear_coefficient'])
def test_rejects_false_universal_operator_certificates(data,mutation):
    row=copy.deepcopy(data['spectrum'])
    if mutation=='left':row['infall'][0][0]=ZERO
    elif mutation=='right':row['exterior'][0][0]=ZERO
    elif mutation=='sum':row['sum'][0][0]=ZERO
    elif mutation=='eigenvalue':row['eigenvalues'][0]=ONE
    elif mutation=='eigen_multiplicity':row['eigenvalues'].pop()
    elif mutation=='eigenbasis':row['eigenbasis'][0][0]=ZERO
    elif mutation=='inverse':row['inverse'][0][0]=ZERO
    elif mutation=='charpoly':row['charpoly_coefficients'][0]=ZERO
    elif mutation=='gram_negative':row['gap_diagonal'][2]=NEG
    elif mutation=='gram_value':row['gap_diagonal'][2]=ONE
    elif mutation=='gap':row['gap'][0][0]=ZERO
    elif mutation=='sharp_density':row['sharp_density'][0][0]=ZERO
    elif mutation=='sharp_overlap':row['sharp_overlap']=ONE
    elif mutation=='linear_coverage':row['product_linear_coefficients'].pop()
    elif mutation=='linear_coordinate':row['product_linear_coefficients'][0]['row']=1
    elif mutation=='linear_coefficient':row['product_linear_coefficients'][0]['opposite_overlap']=ONE
    with pytest.raises(ValueError):checker.check_spectrum(row)


@pytest.mark.parametrize('mutation',['coverage','family','bit','initial','density','infall','exterior','a','b',
    'infall_overlap','exterior_overlap','chart','diary','gate','emission','formation'])
def test_rejects_false_original_source_returns(data,mutation):
    rows=copy.deepcopy(data['sources']);row=rows[0]
    if mutation=='coverage':rows.pop()
    elif mutation=='family':row['family']='phase'
    elif mutation=='bit':row['bit']=1
    elif mutation in ['initial','density','infall','exterior','a','b']:row[mutation][0][0]=ZERO
    elif mutation in ['infall_overlap','exterior_overlap']:row[mutation]=ZERO
    elif mutation=='chart':row['matrix_order']=[0,1,2]
    elif mutation=='diary':row['spec']['diary']=1
    elif mutation=='gate':row['spec']['schedule'][0]['gates'][0]['wires']=[2]
    elif mutation=='emission':row['spec']['schedule'][0]['emitted']=2
    elif mutation=='formation':row['spec']['k']=1
    with pytest.raises(ValueError):checker.check_sources(rows)


@pytest.mark.parametrize('mutation',['coverage','branch_coverage','bit','outcome','parity','operator','branch','probability',
    'left','right','readout','unconditional','preserved','depth','rounds','processing'])
def test_rejects_unlawful_joint_carriers_and_false_readouts(data,mutation):
    rows=copy.deepcopy(data['phase_joint']);costs=copy.deepcopy(data['joint_costs']);row=rows[0];b=row['branches'][0]
    if mutation=='coverage':rows.pop()
    elif mutation=='branch_coverage':row['branches'].pop()
    elif mutation=='bit':row['bit']=1
    elif mutation=='outcome':b['a']=1
    elif mutation=='parity':b['parity']=1
    elif mutation=='operator':b['operator'][0][0]=ZERO
    elif mutation=='branch':b['branch'][0][0]=ZERO
    elif mutation=='probability':b['probability']=ONE
    elif mutation=='left':row['left_probabilities'][0]=ONE
    elif mutation=='right':row['right_probabilities'][0]=ONE
    elif mutation=='readout':row['parity_probabilities'][0]=ZERO
    elif mutation=='unconditional':row['unconditional_output'][0][0]=ZERO
    elif mutation=='preserved':row['state_preserved']=True
    elif mutation=='depth':costs['total_instruction_depth']=0
    elif mutation=='rounds':costs['measurement_rounds']=0
    elif mutation=='processing':costs['classical_parity_free']=False
    with pytest.raises(ValueError):checker.check_joint(rows,checker.check_sources(data['sources']),costs)


@pytest.mark.parametrize('mutation',['schema','targets','basis','scope'])
def test_rejects_silent_target_or_scope_changes(data,mutation):
    row=copy.deepcopy(data)
    if mutation=='schema':row['schema_version']=2
    elif mutation=='targets':row['convention']['targets']='two unrelated Bell pairs'
    elif mutation=='basis':row['convention']['basis']='A least significant'
    elif mutation=='scope':row['convention']['access_scope']='all quantum joint instruments excluded by classical F37'
    with pytest.raises(ValueError):checker.check_payload(row)
