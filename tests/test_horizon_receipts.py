"""Adversarial native code, guarded execution and historical-price audits."""
import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('receipt_checker',ROOT/'scripts/check_horizon_receipt_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/horizon_receipts_v1/models.json').read_text())


def corrupt(row,path):
    obj=row
    for k in path[:-1]:obj=obj[k]
    value=obj[path[-1]]
    obj[path[-1]]=not value if type(value) is bool else value+1 if type(value) is int else 'unsupported'


def test_complete_independent_native_guard_and_tariff_replay(data):
    stats=checker.check_payload(data)
    assert stats['native_words']==31 and stats['phase_fixed_native_columns']==248
    assert stats['acquisition_words_checked']==36905


ROUTE_PATHS=[('name',),('commands',0),('final','buffer',0),('final','checked'),('final','installed',0),
 ('final','external'),('final','apparatusReady'),('final','maintained'),('final','history',0),
 *[('final','price',k) for k in range(9)],('prefixes',0,'buffer'),('prefixes',0,'checked'),
 ('prefixes',0,'installed'),('prefixes',0,'price',0),('prefixes',1,'buffer',0),('prefixes',1,'history',0),
 ('prefixes',2,'checked'),('prefixes',2,'price',3),('prefixes',3,'price',5),('prefixes',4,'price',2),
 ('budget_runs',0,'budget'),('budget_runs',0,'result'),('budget_runs',5,'result'),
 ('budget_runs',6,'result','installed',0),('budget_runs',9,'result','price',2),('source_kinds',0),
 ('native',0,'source'),('native',0,'initial'),('native',0,'prepared'),('native',0,'current_sector'),
 ('native',0,'terminal_physical_order'),('native',0,'terminal_emission_order'),
 ('native',1,'current_sector'),('native',1,'terminal_emission_order'),
 *[('structural_profile',k) for k in range(8)],('historical_interface_price',),('total',)]


@pytest.mark.parametrize('index',[0,1])
@pytest.mark.parametrize('path',ROUTE_PATHS,ids=lambda p:'.'.join(map(str,p)))
def test_rejects_route_source_prefix_ledger_native_chart_and_currency_fraud(data,index,path):
    row=copy.deepcopy(data['routes'][index]);corrupt(row,path)
    with pytest.raises(ValueError):checker.check_route(row,index)


@pytest.mark.parametrize('index',[0,1])
@pytest.mark.parametrize('field',['commands','prefixes','budget_runs','source_kinds','native','structural_profile'])
def test_rejects_missing_route_trace_source_or_cost_coverage(data,index,field):
    row=copy.deepcopy(data['routes'][index]);row[field].pop()
    with pytest.raises(ValueError):checker.check_route(row,index)


@pytest.mark.parametrize('path',[('program',0),('program',1),('goal',),*[('columns',i) for i in range(8)]])
def test_rejects_native_program_and_any_of_eight_columns(data,path):
    row=copy.deepcopy(data['native_programs'][4]);corrupt(row,path)
    with pytest.raises(ValueError):checker.check_program(row,4)


@pytest.mark.parametrize('index',[0,1,4,5,30])
def test_rejects_program_coverage_permutation(data,index):
    row=copy.deepcopy(data['native_programs'][index]);row['columns'].pop()
    with pytest.raises(ValueError):checker.check_program(row,index)


@pytest.mark.parametrize('index',range(5))
@pytest.mark.parametrize('field',['budget','max_length','words','accepted','installed','result_sha256'])
def test_rejects_incomplete_or_wrong_exhaustive_guarded_acquisition(data,index,field):
    row=copy.deepcopy(data['exhaustive_acquisitions'][index]);corrupt(row,(field,))
    with pytest.raises(ValueError):checker.check_scan(row,index)


@pytest.mark.parametrize('index',range(6))
@pytest.mark.parametrize('field',['name','commands','result'])
def test_rejects_guard_failure_suppression_or_rename(data,index,field):
    row=copy.deepcopy(data['failed_guard_controls'][index]);corrupt(row,(field,))
    with pytest.raises(ValueError):checker.check_failure(row,index)


@pytest.mark.parametrize('field',list(checker.SCOPE))
def test_rejects_scope_calibration_completeness_reuse_and_time_promotions(data,field):
    d=dict(data);d['scope']=dict(data['scope']);corrupt(d['scope'],(field,))
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',['schema','price_axes','program','physical_wires','current_reached_classes',
 'observation_horizon','native_serial_depth','alphabet','emission_order'])
def test_rejects_top_level_code_price_or_access_chart_fraud(data,field):
    d=dict(data);corrupt(d,(field,))
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',['routes','native_programs','exhaustive_acquisitions','failed_guard_controls'])
def test_rejects_incomplete_family(data,field):
    d=dict(data);d[field]=data[field][:-1]
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('field',['same_program','same_current','same_structural_cost','same_scalar_price','same_interface_price',
 'price_incomparable','acquisition_signature_equal','source_kinds_equal'])
def test_rejects_price_collision_or_protected_acquisition_signature_fraud(data,field):
    d=dict(data);d['holonomy']=dict(data['holonomy']);corrupt(d['holonomy'],(field,))
    with pytest.raises(ValueError):checker.check_payload(d)


def test_semantically_valid_reverse_native_word_fails_literal_code_admission(data):
    forward,reverse=data['native_programs'][4:6]
    assert forward['program']==[0,1] and reverse['program']==[1,0]
    assert forward['goal'] and reverse['goal'] and forward['columns']==reverse['columns']
    commands=['fetch10','rent','observe','install']
    assert all(checker.replay(commands,budget) is None for budget in range(10))
    assert data['scope']['audit_semantically_complete'] is False


def test_wrong_short_word_really_fails_unknown_second_source(data):
    short=data['native_programs'][1]
    assert short['program']==[0] and not short['goal']
    assert short['columns'][1]==5 and short['columns'][2]==2


def test_emitted_current_width_physical_width_serial_depth_and_price_are_distinct(data):
    assert (data['physical_wires'],data['current_reached_classes'],data['observation_horizon'],data['native_serial_depth'])==(3,1,1,2)
    for route in data['routes']:
        assert [r['terminal_physical_order'] for r in route['native']]==[5,6]
        assert [r['terminal_emission_order'] for r in route['native']]==[3,5]
        assert [r['current_sector'] for r in route['native']]==[1,1]
        assert route['historical_interface_price']==3 and route['structural_profile']==[1,1,0,0,0,0,0,2]


def test_rejects_offcatalog_wrong_native_unitary_even_when_goal_sources_unchanged(data):
    row=copy.deepcopy(data['native_programs'][4]);row['columns'][3],row['columns'][4]=row['columns'][4],row['columns'][3]
    assert row['columns'][1]==5 and row['columns'][2]==6
    with pytest.raises(ValueError):checker.check_program(row,4)


def test_rejects_valid_sha_syntax_without_actual_exhaustive_replay(data):
    row=copy.deepcopy(data['exhaustive_acquisitions'][3]);row['result_sha256']='0'*64
    with pytest.raises(ValueError):checker.check_scan(row,3)


def test_prices_are_prefix_snapshots_not_repeated_charges(data):
    for route in data['routes']:
        amounts=[sum(s['price']) for s in route['prefixes']]
        assert amounts==[0,1,2,3,6] and sum(amounts)==12 and route['total']==6
        assert route['final']['price']==checker.ledger(route['final']['history'])


def test_zero_reuse_policy_does_not_make_new_install_command_free(data):
    ops=checker.ROUTES[1][1]+['install']
    assert checker.replay(ops,8) is None
    st=checker.replay(ops,9)
    assert sum(st['price'])==9 and st['price'][2]==6 and st['history']==ops
    assert st['installed']==[0,1]


def test_rejects_price_laundering_with_equal_scalar_and_interface_cost(data):
    row=copy.deepcopy(data['routes'][0]);inside=data['routes'][1]
    row['final']['price']=copy.deepcopy(inside['final']['price'])
    assert sum(row['final']['price'])==row['total']==6 and row['final']['price'][2]==3
    with pytest.raises(ValueError):checker.check_route(row,0)


def test_rejects_price_axis_renaming_even_with_coordinated_vector_permutation(data):
    d=dict(data);d['price_axes']=list(data['price_axes']);d['price_axes'][1],d['price_axes'][4]=d['price_axes'][4],d['price_axes'][1]
    d['routes']=copy.deepcopy(data['routes'])
    for route in d['routes']:route['final']['price'][1],route['final']['price'][4]=route['final']['price'][4],route['final']['price'][1]
    with pytest.raises(ValueError):checker.check_payload(d)


@pytest.mark.parametrize('fraud',['missing_source','missing_artifact','wrong_source_digest','wrong_artifact_digest','extra_field'])
def test_provenance_binds_raw_receipt_sources_checker_producer_and_artifact(fraud):
    manifest=json.loads((ROOT/'certificates/horizon_receipts_v1/manifest.json').read_text())
    if fraud=='missing_source':manifest['sources'].pop('review/exploration/P38_RECEIPTS_STANDALONE/Acquisition.lean')
    elif fraud=='missing_artifact':manifest['artifacts'].clear()
    elif fraud=='wrong_source_digest':manifest['sources']['scripts/check_horizon_receipt_models.py']='0'*64
    elif fraud=='wrong_artifact_digest':manifest['artifacts']['certificates/horizon_receipts_v1/models.json']='0'*64
    else:manifest['physical_cost_optimality']=True
    with pytest.raises(ValueError):checker.check_manifest(manifest)
