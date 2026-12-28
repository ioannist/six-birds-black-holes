"""Adversarial exact protocol, support-sensitive KL and observation audits."""
import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('protocol_checker',ROOT/'scripts/check_horizon_protocol_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/horizon_protocol_v1/models.json').read_text())


def alter(obj,path):
    target=obj
    for key in path[:-1]:target=target[key]
    value=target[path[-1]]
    target[path[-1]]=not value if type(value) is bool else value+1 if type(value) is int else 'unsupported'


def test_complete_independent_finite_process_observation_audit(data):
    stats=checker.check_payload(data)
    assert stats['autonomous_positive_paths']==504 and stats['all_finite_partitions']==4140
    assert stats['partition_horizon_laws']==24840


PROCESS_PATHS=[('name',),('state_labels',0),('initial',0),('kernel',0,0),('row_sums',0),('stationary_step',0),
 ('stationary',),('detailed_balance',),('reciprocal_support',),('transition_flux',0,0),('stationary_EPR',),
 ('horizons',0,'horizon'),('horizons',0,'full_path_carrier_size'),('horizons',0,'positive_paths',0,'states',0),
 ('horizons',0,'positive_paths',0,'probability'),('horizons',0,'positive_paths',0,'reverse_probability'),
 ('horizons',0,'support_count'),('horizons',0,'normalization'),('horizons',0,'reversal_equal'),
 ('horizons',0,'extended_KL'),('horizons',0,'one_way_witness'),
 ('horizons',5,'positive_paths',0,'states',5),('horizons',5,'positive_paths',0,'probability'),
 ('horizons',5,'positive_paths',0,'reverse_probability'),('horizons',5,'support_count'),('horizons',5,'extended_KL')]


@pytest.mark.parametrize('which',['autonomous','strobe','point_start'])
@pytest.mark.parametrize('path',PROCESS_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_false_kernel_initial_support_path_mass_and_reversal(data,which,path):
    row=copy.deepcopy(data[which]);alter(row,path)
    with pytest.raises(ValueError):checker.check_process(row,which)


@pytest.mark.parametrize('which',['autonomous','strobe','point_start'])
@pytest.mark.parametrize('field',['horizons','initial','kernel'])
def test_rejects_missing_process_coverage(data,which,field):
    row=copy.deepcopy(data[which]);row[field].pop()
    with pytest.raises(ValueError):checker.check_process(row,which)


@pytest.mark.parametrize('which',['autonomous','strobe','point_start'])
def test_rejects_missing_positive_recorded_path(data,which):
    row=copy.deepcopy(data[which]);row['horizons'][5]['positive_paths'].pop()
    with pytest.raises(ValueError):checker.check_process(row,which)


ORDER_PATHS=[('phase_A',1),('phase_B',2),('kernel_A',1,2),('kernel_B',2,3),('AB',1,3),('BA',1,3),
 ('commutator',1,3),('P3','row'),('P3','column'),('P3','signed_entry'),('P3','absolute_entry'),('P3','positive'),
 ('histories',0,'order'),('histories',0,'initial_system'),('histories',0,'initial_phase'),('histories',0,'coins',0),
 ('histories',0,'states',1),('histories',0,'initial_mass'),('histories',0,'probability_given_initial'),
 ('histories',0,'event_mass'),('histories',0,'same_process_reverse_mass'),('histories',0,'endpoint_system'),
 ('histories',0,'endpoint_phase'),('histories',0,'endpoint_given_record',3),('histories',1,'states',3),
 ('uniform_one_time','initial',0),('uniform_one_time','after_A',0),('uniform_one_time','after_B',0),
 ('uniform_one_time','after_AB',0),('uniform_one_time','after_BA',0),('uniform_one_time','separates'),
 ('route','order_records',0),('route','endpoint_systems',0),('route','current_sectors',0),('route','current_equal'),
 ('route','endpoints_equal'),('route','endpoint_descends_to_current')]


@pytest.mark.parametrize('path',ORDER_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_conditional_order_commutator_and_descent_fraud(data,path):
    row=copy.deepcopy(data['ordered_histories']);alter(row,path)
    with pytest.raises(ValueError):checker.check_ordered(row)


NAMED_PATHS=[('name',),('record_map',0),('horizons',0,'horizon'),('horizons',0,'full_path_carrier_size'),
 ('horizons',1,'positive_paths',0,'states',0),('horizons',1,'positive_paths',0,'probability'),
 ('horizons',1,'positive_paths',0,'reverse_probability'),('horizons',5,'support_count'),
 ('horizons',5,'normalization'),('horizons',5,'reversal_equal'),('horizons',5,'extended_KL')]


@pytest.mark.parametrize('path',NAMED_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_hidden_clock_forgetting_and_observed_law_fraud(data,path):
    row=copy.deepcopy(data['named_observations'][1]);alter(row,path)
    with pytest.raises(ValueError):checker.check_named(row,1)


PARTITION_PATHS=[('record_map',0),('block_count',),('horizon_audits',0,'horizon'),('horizon_audits',0,'support_count'),
 ('horizon_audits',0,'normalization'),('horizon_audits',0,'reversal_equal'),('horizon_audits',0,'extended_KL'),
 ('horizon_audits',0,'law_sha256'),('horizon_audits',5,'law_sha256'),('horizon_audits',5,'support_count')]


@pytest.mark.parametrize('index',[0,123,4139])
@pytest.mark.parametrize('path',PARTITION_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_finite_partition_law_coverage_or_digest_fraud(data,index,path):
    row=copy.deepcopy(data['all_finite_partitions'][index]);alter(row,path)
    with pytest.raises(ValueError):checker.check_partition(row,index)


@pytest.mark.parametrize('field',list(checker.SCOPE))
def test_rejects_scope_promotions(data,field):
    # Shallow copies keep the large immutable path/partition arrays shared.
    d=dict(data);d['scope']=dict(data['scope']);alter(d['scope'],(field,))
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',['all_finite_partitions','named_observations'])
def test_rejects_incomplete_observation_family(data,field):
    d=dict(data);d[field]=data[field][:-1]
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('path',[('coin_values',0),('coin_probabilities',0),('move_table',0,0)])
def test_rejects_changed_random_scan_mechanism(data,path):
    d=dict(data);d['scan_mechanism']=copy.deepcopy(data['scan_mechanism']);alter(d['scan_mechanism'],path)
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',list(['strobe_one_way_path','strobe_forward','strobe_reverse','point_one_way_path','point_forward',
 'point_reverse','stationary_lift_KL','strobe_positive_horizon_KL','point_horizon_one_KL','same_process_kernel_for_point_start',
 'same_process_kernel_for_strobe','stationary_one_time_uniform_does_not_imply_reversibility']))
def test_rejects_hypothesis_control_fraud(data,field):
    row=copy.deepcopy(data['controls']);alter(row,(field,))
    with pytest.raises(ValueError):checker.check_controls(row)


def test_same_process_order_witnesses_reverse_with_positive_equal_mass(data):
    rows=data['ordered_histories']['histories']
    assert [r['endpoint_system'] for r in rows]==[3,2]
    assert all(r['event_mass']==r['same_process_reverse_mass']=='1/64' for r in rows)
    assert data['ordered_histories']['P3']['absolute_entry']=='1'
    assert all(h['extended_KL']=='0' for h in data['autonomous']['horizons'])


def test_no_one_time_stationary_order_separation(data):
    row=data['ordered_histories']['uniform_one_time']
    assert row['after_AB']==row['after_BA']==row['initial']==['1/4']*4 and not row['separates']


def test_rejects_positive_finite_KL_for_forward_positive_reverse_zero(data):
    row=copy.deepcopy(data['strobe']);row['horizons'][1]['extended_KL']='1/4'
    with pytest.raises(ValueError):checker.check_process(row,'strobe')


def test_rejects_kernel_equality_used_to_ignore_nonstationary_boundary(data):
    row=copy.deepcopy(data['point_start']);row['stationary']=True
    row['stationary_EPR']='0'
    for h in row['horizons']:h['extended_KL']='0';h['reversal_equal']=True
    with pytest.raises(ValueError):checker.check_process(row,'point_start')


def test_rejects_replacing_literal_reverse_by_external_BA_protocol(data):
    row=copy.deepcopy(data['autonomous']);row['horizons'][3]['positive_paths'][0]['reverse_probability']='0'
    with pytest.raises(ValueError):checker.check_process(row,'autonomous')


def test_rejects_non_markov_observation_claim_masquerading_as_recording(data):
    row=copy.deepcopy(data['named_observations'][1]);row['observed_markov_kernel']=data['autonomous']['kernel']
    with pytest.raises(ValueError):checker.check_named(row,1)


def test_rejects_repeated_partition_even_when_its_own_audits_are_valid(data):
    row=copy.deepcopy(data['all_finite_partitions'][0])
    with pytest.raises(ValueError):checker.check_partition(row,1)


@pytest.mark.parametrize('fraud',['missing_source','missing_artifact','wrong_source_digest','wrong_artifact_digest','extra_field'])
def test_complete_source_and_artifact_provenance(fraud):
    manifest=json.loads((ROOT/'certificates/horizon_protocol_v1/manifest.json').read_text())
    if fraud=='missing_source':manifest['sources'].pop(checker.LEAN_DIR+'Main.lean')
    elif fraud=='missing_artifact':manifest['artifacts'].clear()
    elif fraud=='wrong_source_digest':manifest['sources']['src/six_birds_bh/horizon_protocol.py']='0'*64
    elif fraud=='wrong_artifact_digest':manifest['artifacts']['certificates/horizon_protocol_v1/models.json']='0'*64
    else:manifest['unproved_quantum_compiler']=True
    with pytest.raises(ValueError):checker.check_manifest(manifest)


def test_strobe_returning_endpoints_do_not_remove_full_path_asymmetry(data):
    row=data['strobe']['horizons'][3]
    assert all(p['states'][0]==p['states'][-1] for p in row['positive_paths'])
    assert row['extended_KL']=='infinity' and not row['reversal_equal']


def test_rejects_endpoint_only_reversal_substituted_for_full_recording(data):
    row=copy.deepcopy(data['strobe']);h=row['horizons'][3]
    h['extended_KL']='0';h['reversal_equal']=True
    for p in h['positive_paths']:p['reverse_probability']=p['probability']
    with pytest.raises(ValueError):checker.check_process(row,'strobe')
