"""Semantic controls and adversarial mutations for finite lifetime certificates."""
import copy
import importlib.util
import json
from pathlib import Path

import pytest
from six_birds_bh.lifetime_exit import base_system, enabled, firing_sets, initial, step, build_models

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('lifetime_exit_checker', ROOT / 'scripts/check_lifetime_exit_models.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():
    return json.loads((ROOT / 'certificates/lifetime_exit_v1/models.json').read_text())


def test_independent_all_policy_graph_and_tail_check(data):
    result = checker.check_payload(data)
    assert result['cases'] == 12 and result['capacities'] == 4
    assert result['sharp_last_round'] == 2 and result['permanent_absence_from'] == 3
    assert result['false_hypothesis_controls'] == 3 and result['realizer_waiver_control']
    assert result['finite_instance_enumeration_only'] and not result['full_T9_complete']


def test_producer_outputs_reproduce_frozen_exact_payload(data):
    assert build_models() == data


def test_outputs_reset_next_round_and_premises_are_read():
    s = base_system()
    assert initial(s) == (1, 2, 0)
    assert step(s, initial(s), (0, 1)) == (0, 2, 2)
    assert step(s, (0, 2, 2), ()) == (0, 1, 1)
    assert step(s, (0, 1, 1), ()) == (0, 0, 0)
    assert firing_sets(s, initial(s)) == [(), (0,), (1,), (0, 1)]


@pytest.mark.parametrize('cap,first_choices', [(None, 4), (0, 1), (1, 3), (2, 4)])
def test_each_capacity_covers_every_admissible_first_choice(data, cap, first_choices):
    row = next(r for r in data['cases'] if r['name'].startswith('seeded_') and r['system']['capacity'] == cap)
    assert len(row['runs']) == first_choices
    assert all(not set(row['system']['target']) & {i for i, age in enumerate(v) if age}
               for v in row['post_cutoff_closure'])
    assert all(r['states'][-1] == [0, 0, 0] for r in row['runs'])


def test_capacity_restriction_and_unavailable_premise_are_enforced():
    s = base_system()
    s['capacity'] = 1
    with pytest.raises(ValueError, match='inadmissible'):
        step(s, initial(s), (0, 1))
    with pytest.raises(ValueError, match='inadmissible'):
        step(s, (0, 2, 0), (0,))
    with pytest.raises(ValueError, match='exterior'):
        step(s, initial(s), (), (0,))


def test_realizer_is_required_even_when_declared_premises_hold(data):
    control = data['controls']['false_hypotheses']['realizer_waived']
    s = control['system']
    assert initial(s) == (1, 0, 0)
    assert enabled(s, initial(s)) == []
    assert enabled(s, initial(s), realized=False) == [0, 1]
    assert control['legal']['last_any_in_window'] is None
    assert control['illegal_declared_only']['last_any_in_window'] == 2


@pytest.mark.parametrize('name,failed', [('area_renewal', 'no_area_output'),
    ('target_without_area', 'target_producers_require_area'), ('nonempty_contract', 'empty_contract')])
def test_false_hypothesis_controls_really_break_nominal_cutoff(data, name, failed):
    row = data['controls']['false_hypotheses'][name]
    assert not row['hypotheses'][failed]
    assert row['violation_round'] == row['nominal_cutoff'] == 3
    state = row['trace']['states'][3]
    assert all(state[c] > 0 for c in row['system']['target'])


def test_empty_and_never_present_targets_are_distinct(data):
    for row in data['cases']:
        if row['name'].startswith('empty_target'):
            assert all(run['last_any'] is None and run['last_whole'] == 'perpetual' for run in row['runs'])
        if row['name'].startswith('absent_area'):
            assert row['seed_lifetime'] == 0 and row['common_cutoff'] == 2
            assert all(run['last_whole'] is None for run in row['runs'])
    assert data['controls']['idle']['last_whole_in_window'] is None


CASE_MUTATIONS = [
    ('system', 'lifetimes', 0), ('system', 'seed'), ('system', 'target'), ('system', 'capacity'),
    ('system', 'rules', 0, 'premises'), ('system', 'rules', 0, 'output'),
    ('system', 'rules', 0, 'realizer'), ('system', 'exterior'), ('observed_transitions',),
    ('seed_lifetime',), ('common_cutoff',), ('max_target_lifetime',), ('original_last_bound',),
    ('reachable_states', 0, 1), ('transitions', 0, 'target', 1),
    ('round_frontiers', 1, 0, 1), ('post_cutoff_closure', 0, 2),
    ('runs', 0, 'states', 0, 0), ('runs', 0, 'fires', 0),
    ('runs', 0, 'last_any'), ('runs', 0, 'last_whole')]


def changed(value):
    if type(value) is int:
        return value + 1
    if value is None:
        return 0
    if type(value) is list:
        return value + ['unsupported']
    return 'unsupported'


@pytest.mark.parametrize('path', CASE_MUTATIONS, ids=lambda p: '.'.join(map(str, p)))
def test_rejects_changed_source_rule_firing_age_cutoff_or_last_record(data, path):
    row = copy.deepcopy(data['cases'][0])
    parent = row
    for key in path[:-1]:
        parent = parent[key]
    parent[path[-1]] = changed(parent[path[-1]])
    with pytest.raises(ValueError):
        checker.check_case(row, 0)


@pytest.mark.parametrize('field', ['transitions', 'reachable_states', 'runs', 'round_frontiers'])
def test_rejects_missing_reachable_policy_or_graph_coverage(data, field):
    row = copy.deepcopy(data['cases'][0])
    row[field].pop()
    with pytest.raises(ValueError):
        checker.check_case(row, 0)


def test_rejects_replacing_all_policies_by_maximal_run(data):
    row = copy.deepcopy(data['cases'][0])
    row['runs'] = [row['runs'][-1]]
    with pytest.raises(ValueError):
        checker.check_case(row, 0)


def test_rejects_boolean_instead_of_numeric_capacity(data):
    row = copy.deepcopy(data['cases'][2])
    row['system']['capacity'] = True
    with pytest.raises(ValueError, match='type'):
        checker.check_case(row, 2)


@pytest.mark.parametrize('name', ['area_renewal', 'target_without_area', 'nonempty_contract'])
def test_rejects_erasing_actual_failed_hypothesis(data, name):
    altered = copy.deepcopy(data)
    control = altered['controls']['false_hypotheses'][name]
    control['hypotheses'] = {k: True for k in control['hypotheses']}
    with pytest.raises(ValueError):
        checker.check_payload(altered)


def test_rejects_waived_realizer_as_legal(data):
    altered = copy.deepcopy(data)
    control = altered['controls']['false_hypotheses']['realizer_waived']
    control['legal'] = copy.deepcopy(control['illegal_declared_only'])
    with pytest.raises(ValueError):
        checker.check_payload(altered)


def test_rejects_empty_whole_target_finite_last_round(data):
    row = copy.deepcopy(data['cases'][8])
    row['runs'][0]['last_whole'] = 0
    with pytest.raises(ValueError):
        checker.check_case(row, 8)


def test_rejects_never_present_curvature_as_round_zero(data):
    row = copy.deepcopy(data['cases'][1])
    row['runs'][0]['last_whole'] = 0
    with pytest.raises(ValueError):
        checker.check_case(row, 1)


@pytest.mark.parametrize('field', ['all_reachable_states_and_firing_sets',
    'general_lifetime_theorem', 'physical_clock', 'curvature_return', 'F36_completion',
    'full_T9_complete', 'gravitational_closure'])
def test_rejects_weakened_coverage_or_unpaid_physical_claim(data, field):
    altered = copy.deepcopy(data)
    value = altered['scope'][field]
    altered['scope'][field] = not value if type(value) is bool else 'general theorem from enumeration'
    with pytest.raises(ValueError):
        checker.check_payload(altered)


def test_rejects_extra_unpaid_claim(data):
    altered = copy.deepcopy(data)
    altered['calibrated_focusing_time'] = 3
    with pytest.raises(ValueError):
        checker.check_payload(altered)
