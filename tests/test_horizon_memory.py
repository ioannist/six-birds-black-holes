"""Adversarial source/channel/algebra/currency/scope certificate mutations."""
import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('memory_checker',ROOT/'scripts/check_horizon_memory_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/horizon_memory_v1/models.json').read_text())


def mutate(obj,path):
    target=obj
    for key in path[:-1]:target=target[key]
    old=target[path[-1]]
    target[path[-1]]=not old if type(old) is bool else old+1 if type(old) is int else 'unsupported'


def test_independent_signed_sparse_complete_audit(data):
    stats=checker.check_payload(data)
    assert stats['admitted_actions']==14 and stats['catalog_source_returns']==56
    assert stats['phase_fixed_native_columns']==224


FIXTURE_PATHS=[('name',),('q',1),('sector_count',),('current_cut',),('current_radiation',0),('current_hole',0),
 ('original_schedule','n'),('original_schedule','m'),('original_schedule','k'),('original_schedule','purify_formation'),
 ('original_schedule','quantum_diary'),('original_schedule','emission_order',0),
 ('original_schedule','schedule',0,'emitted'),('original_schedule','schedule',0,'gates',0,'name'),
 ('original_schedule','schedule',0,'gates',0,'wires',0),('original_schedule','schedule',0,'gates',0,'wires',1),
 ('original_catalog',0,'label'),('original_catalog',0,'diary'),('original_catalog',0,'initial','width'),
 ('original_catalog',0,'initial','entries',0,0),('original_catalog',0,'prepared','entries',0,0),
 ('original_catalog',0,'prepared','entries',0,1,0),('original_catalog',0,'current','shape',0),
 ('original_catalog',0,'current','entries',0,0),('original_catalog',0,'terminal_Z',0,0),
 ('original_catalog',0,'terminal_Z',0,1),('predictive_partition',0,0),('current_partition',0,0),
 ('algebra','generators',0,1),('algebra','action_maps',0,1),('algebra','identity'),
 ('algebra','composition_after_before',0,0),('algebra','ranks',0),('algebra','fiber_ranks',0,1),
 ('algebra','fiber_minima',1),('algebra','simultaneous_minimizers',0),('algebra','minimum_rank'),
 ('algebra','minimum_rank_ideal',0),('algebra','local_groups',0,'unit'),
 ('algebra','local_groups',0,'members',0),('algebra','local_groups',0,'inverse',0),
 ('algebra','local_groups',0,'multiplication',0,0),('algebra','local_groups',0,'at_minimum_rank'),
 ('algebra','powers',0,'height'),('algebra','powers',0,'period'),('algebra','powers',0,'powers',0),
 ('algebra','powers',0,'first_repeat'),('algebra','powers',0,'cyclic_group','unit'),
 ('algebra','powers',0,'cyclic_group','members',0),('algebra','powers',0,'cyclic_group','inverse',0),
 ('algebra','powers',0,'cyclic_group','multiplication',0,0),
 ('algebra','panel','flat'),('algebra','panel','trivial'),('algebra','panel','aperiodic'),
 ('algebra','panel','has_periodic_element'),('algebra','panel','has_nontrivial_local_group'),
 ('algebra','panel','has_kernel_group'),('algebra','panel','has_minimum_rank_periodic_element'),
 ('algebra','panel','fiber_restrictions',1,'carrier',0),('algebra','panel','fiber_restrictions',1,'actions',0,0),
 ('algebra','panel','fiber_restrictions',1,'aperiodic'),('algebra','panel','class_predicates','transientlyGroupBearing'),
 ('algebra','panel','unique_class'),('native_actions',0,'action',1),('native_actions',0,'word',0,'name'),
 ('native_actions',0,'word',0,'wires',0),('native_actions',0,'word',0,'wires',1),
 ('native_actions',0,'word',4,'wires',1),('native_actions',0,'word',8,'wires',1),
 ('native_actions',0,'matrix_unit_chart',0,'row'),('native_actions',0,'matrix_unit_chart',0,'column'),
 ('native_actions',0,'matrix_unit_chart',0,'logical_output','entries',0,0),
 ('native_actions',0,'matrix_unit_chart',0,'kept','entries',0,0),
 ('native_actions',0,'matrix_unit_chart',0,'old_radiation','entries',0,0),
 ('native_actions',0,'basis_columns',6,'input'),('native_actions',0,'basis_columns',6,'output'),
 ('native_actions',0,'basis_columns',6,'amplitude',0),('native_actions',0,'returns',1,'label'),
 ('native_actions',0,'returns',1,'target'),('native_actions',0,'returns',1,'input','width'),
 ('native_actions',0,'returns',1,'input','entries',0,0),('native_actions',0,'returns',1,'dilation','entries',0,0),
 ('native_actions',0,'returns',1,'dilation','entries',0,1,0),('native_actions',0,'returns',1,'kept','shape',0),
 ('native_actions',0,'returns',1,'kept','entries',0,0),('native_actions',0,'returns',1,'old_radiation','entries',0,0),
 ('native_actions',0,'returns',1,'fresh_record','entries',0,0),('native_actions',0,'returns',1,'terminal_Z',0,0),
 ('native_actions',0,'resources','fresh_zero_qubits'),('native_actions',0,'resources','traced_qubits'),
 ('native_actions',0,'resources','cx_count'),('native_actions',0,'resources','serial_gate_depth'),
 ('native_actions',0,'resources','measurement_rounds'),('native_actions',0,'resources','old_radiation_gates'),
 ('native_actions',0,'terminal_resources','measured_qubits'),('native_actions',0,'terminal_resources','measurement_rounds'),
 ('native_actions',0,'terminal_resources','gate_depth'),('native_actions',0,'terminal_resources','instruction_depth')]


@pytest.mark.parametrize('path',FIXTURE_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_false_original_source_algebra_dilation_and_resource_claims(data,path):
    row=copy.deepcopy(data['fixtures'][3]);mutate(row,path)
    with pytest.raises(ValueError):checker.check_fixture(row,3)


@pytest.mark.parametrize('field',['original_catalog','native_actions','current_partition','predictive_partition'])
def test_rejects_missing_source_or_action_coverage(data,field):
    row=copy.deepcopy(data['fixtures'][3]);row[field].pop()
    with pytest.raises(ValueError):checker.check_fixture(row,3)


@pytest.mark.parametrize('field',['action_maps','composition_after_before','powers','local_groups','minimum_rank_ideal'])
def test_rejects_incomplete_algebra(data,field):
    row=copy.deepcopy(data['fixtures'][3]);row['algebra'][field].pop()
    with pytest.raises(ValueError):checker.check_fixture(row,3)


@pytest.mark.parametrize('field',list(checker.SCOPE))
def test_rejects_scope_promotion(data,field):
    d=copy.deepcopy(data);d['scope'][field]=True if type(d['scope'][field]) is bool else 'unrestricted'
    with pytest.raises(ValueError):checker.check_payload(d)


CONTROL_PATHS=[('identity','source_row'),('identity','full_density_equal'),('identity','catalog_action_equal'),
 ('identity','empty_output','entries',1,1),('identity','raw_dilation_output','entries',0,2,0),
 ('identity','empty_resources','fresh_zero_qubits'),('identity','empty_resources','traced_qubits'),
 ('identity','empty_resources','gate_depth'),('identity','empty_resources','measurement_rounds'),
 ('q_breaking','q',0),('q_breaking','action',0),('q_breaking','label'),('q_breaking','catalog_closed'),
 ('q_breaking','actual_kept','entries',0,0),('q_breaking','claimed_catalog_target','entries',0,0),
 ('off_one_hot','input_bits'),('off_one_hot','actual_hole_bits'),('off_one_hot','fallback_hole_bits'),
 ('off_one_hot','equal'),('off_one_hot','dilation','entries',0,0),
 ('record_coalescence','postcontrol_terminal_laws',0,'first',0,0),
 ('record_coalescence','postcontrol_terminal_laws',0,'second',0,0),
 ('record_coalescence','postcontrol_terminal_laws',0,'action',1),
 ('record_coalescence','physical_outputs_equal'),('record_coalescence','dilations_equal'),
 ('record_coalescence','fresh_records_equal'),('record_coalescence','all_postcontrol_catalog_future_actions_equal'),
 ('coherent_rows',0,'name'),('coherent_rows',0,'action',1),('coherent_rows',0,'width'),
 ('coherent_rows',0,'preparation',0,'name'),('coherent_rows',0,'sector_word',0,'wires',1),
 ('coherent_rows',0,'input','entries',0,0),('coherent_rows',0,'dilation','entries',0,1,1),
 ('coherent_rows',0,'kept_before','entries',1,2,0),('coherent_rows',0,'kept_after','entries',0,2,0),
 ('coherent_rows',0,'old_reference_before','entries',0,2,0),('coherent_rows',0,'old_reference_after','entries',0,2,0),
 ('coherent_rows',0,'record_after','entries',0,0),('coherent_rows',0,'input_density_scope'),
 ('coherent_rows',6,'input','entries',0,1,2),('coherent_rows',15,'reference_wires',0),
 ('coherent_rows',15,'old_reference_after','shape',0)]


@pytest.mark.parametrize('path',CONTROL_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_identity_record_phase_reference_and_completion_fraud(data,path):
    d=copy.deepcopy(data);mutate(d['controls'],path)
    with pytest.raises(ValueError):checker.check_payload(d)


def test_rejects_old_radiation_access_masquerading_as_local_control(data):
    row=copy.deepcopy(data['fixtures'][3]);row['native_actions'][0]['word'][0]['wires']=[4,6]
    with pytest.raises(ValueError):checker.check_fixture(row,3)


def test_rejects_dropping_record_as_if_global_outputs_coalesced(data):
    row=copy.deepcopy(data['fixtures'][2]);r=row['native_actions'][0]['returns'];r[2]['dilation']=copy.deepcopy(r[1]['dilation'])
    with pytest.raises(ValueError):checker.check_fixture(row,2)


def test_rejects_classifying_periodic_transient_as_kernel_coherent(data):
    row=copy.deepcopy(data['fixtures'][3]);p=row['algebra']['panel']
    p['has_kernel_group']=p['has_minimum_rank_periodic_element']=True;p['unique_class']='kernelCoherent'
    with pytest.raises(ValueError):checker.check_fixture(row,3)


def test_noncommutative_group_has_period_three_and_actual_inverse_tables(data):
    alg=data['fixtures'][4]['algebra']
    assert len(alg['action_maps'])==6 and alg['noncommuting_pairs']
    assert {p['period'] for p in alg['powers']}=={1,2,3}
    assert alg['panel']['has_kernel_group']
    table=alg['composition_after_before'];group=alg['local_groups'][0]
    assert len(group['members'])==6
    for a,b in zip(group['members'],group['inverse']):assert table[a][b]==table[b][a]==group['unit']


def test_actual_reset_loses_physical_memory_but_not_global_record(data):
    row=data['fixtures'][2]['native_actions'][0]['returns'];a,b=row[1:3]
    assert a['kept']==b['kept'] and a['dilation']!=b['dilation'] and a['fresh_record']!=b['fresh_record']


def test_raw_identity_is_not_empty_identity_on_coherences(data):
    c=data['controls'];assert c['identity']['empty_output']!=c['identity']['raw_dilation_output']
    assert c['coherent_rows'][0]['old_reference_before']==c['coherent_rows'][0]['old_reference_after']


def test_rejects_extra_unsupported_payload_and_unknown_fixture(data):
    for key in ['claimed_all_density_functor','physical_hawking_power']:
        d=copy.deepcopy(data);d[key]=True
        with pytest.raises(ValueError):checker.check_payload(d)


def test_rejects_valid_relative_phase_fraud_with_identical_classical_law(data):
    d=copy.deepcopy(data);row=d['controls']['coherent_rows'][0]
    # Flip a physically relevant relative sign, preserving support and norm.
    for k,v in enumerate(row['dilation']['entries'][1][1]):
        if v!='0':row['dilation']['entries'][1][1][k]=str(-checker.Fraction(v))
    with pytest.raises(ValueError):checker.check_payload(d)


def test_rejects_coordinated_identity_functor_promotion(data):
    d=copy.deepcopy(data);c=d['controls'];r=c['coherent_rows'][0]
    r['kept_after']=copy.deepcopy(r['kept_before'])
    c['identity']['raw_dilation_output']=copy.deepcopy(r['kept_before']);c['identity']['full_density_equal']=True
    with pytest.raises(ValueError):checker.check_payload(d)


def test_rejects_fallback_offcode_column_even_when_all_catalog_returns_unchanged(data):
    row=copy.deepcopy(data['fixtures'][2]);a=row['native_actions'][0]
    a['basis_columns'][6]['output']=(6<<4)|6
    with pytest.raises(ValueError):checker.check_fixture(row,2)


def test_rejects_reversed_noncommutative_composition_convention(data):
    row=copy.deepcopy(data['fixtures'][3]);table=row['algebra']['composition_after_before']
    row['algebra']['composition_after_before']=list(map(list,zip(*table)))
    with pytest.raises(ValueError):checker.check_fixture(row,3)


@pytest.mark.parametrize('field',['basis_columns','returns','word','matrix_unit_chart'])
def test_rejects_missing_native_operator_columns_sources_or_gates(data,field):
    row=copy.deepcopy(data['fixtures'][3]);row['native_actions'][0][field].pop()
    with pytest.raises(ValueError):checker.check_fixture(row,3)


def test_rejects_suppression_of_coherent_and_reference_controls(data):
    d=copy.deepcopy(data);d['controls']['coherent_rows'].pop()
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('fraud',['missing_source','missing_artifact','wrong_source_digest','wrong_artifact_digest','extra_field'])
def test_provenance_binds_complete_exact_sources_and_artifact(fraud):
    manifest=json.loads((ROOT/'certificates/horizon_memory_v1/manifest.json').read_text())
    if fraud=='missing_source':manifest['sources'].pop('src/six_birds_bh/stabilizer.py')
    elif fraud=='missing_artifact':manifest['artifacts'].clear()
    elif fraud=='wrong_source_digest':manifest['sources']['src/six_birds_bh/horizon_memory.py']='0'*64
    elif fraud=='wrong_artifact_digest':manifest['artifacts']['certificates/horizon_memory_v1/models.json']='0'*64
    else:manifest['new_physical_claim']=True
    with pytest.raises(ValueError):checker.check_manifest(manifest)


def test_complete_operator_chart_rejects_coherent_pushforward_instead_of_record_trace(data):
    row=copy.deepcopy(data['fixtures'][2]);action=row['native_actions'][0]
    unit=action['matrix_unit_chart'][6]  # |1><2|, whose reset images coincide.
    assert (unit['row'],unit['column'])==(1,2) and unit['logical_output']['entries']==[]
    unit['logical_output']['entries']=[[1,1,['1','0','0','0']]]
    with pytest.raises(ValueError):checker.check_fixture(row,2)
