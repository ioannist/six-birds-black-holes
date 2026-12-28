"""Exact mathematics controls and independent-checker mutation tests."""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import importlib.util
import json
import pytest

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'certificates/thermodynamics_v1'


from six_birds_bh.thermodynamics import build_models

spec = importlib.util.spec_from_file_location('thermodynamics_checker', ROOT / 'scripts/check_thermodynamics_models.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():
    return json.loads((BASE / 'models.json').read_text())


def test_reproduction_and_independence(data):
    assert build_models() == data
    assert checker.check_payload(data)['midpoint_steps'] == 15
    assert 'import producer' not in (ROOT / 'scripts/check_thermodynamics_models.py').read_text()


def test_actual_exponential_laws(data):
    for row in data['gibbs']['regimes'][2]['samples']:
        r = row['exp_price_ratio']
        weights = [F(1)] + [F(1, r)] * 3
        Z = sum(weights)
        assert list(map(F, row['exponential_weights'])) == weights
        assert list(map(F, row['law'])) == [w / Z for w in weights]
        b = F(row['budget'])
        assert b == F(3, r + 3)
        assert row['price'] == row['dvalue_db'] == checker.L([(1, r)])
        assert F(row['dprice_db']) == -1 / (b * (1 - b))
        assert F(row['dcost_dprice']) == -b * (1 - b)


def test_five_branches_and_zero_price_binding(data):
    branches = data['gibbs']['regimes']
    assert [row['status'] for row in branches] == ['infeasible', 'ground_endpoint', 'active', 'zero_price_binding', 'slack']
    assert branches[0]['optimizer'] is None
    assert branches[1]['optimizer'] == ['1', '0', '0', '0']
    assert branches[3]['optimizer'] == branches[4]['optimizer'] == ['1/4'] * 4
    assert branches[3]['price'] == branches[4]['price'] == []
    assert F(branches[3]['constraint_gap']) == 0 < F(branches[4]['constraint_gap'])


def test_actual_entropy_KL_equality_and_strict_competitor(data):
    for row in data['gibbs']['regimes'][2]['samples']:
        p = list(map(F, row['law']))
        q = list(map(F, row['feasible_nonuniform']['law']))
        assert checker.D(p, p) == row['KL_self'] == []
        assert checker.D(q, p) == row['feasible_nonuniform']['KL_to_optimizer']
        assert checker.D(q, p) == [[3, row['budget']]]
        assert row['feasible_nonuniform']['variational_identity_residual'] == []
        assert sum(q[1:]) == F(row['budget']) and q != p
        assert row['feasible_nonuniform']['optimal_entropy_gap'] == [[3, row['budget']]]


def test_support_and_tied_ground_controls(data):
    controls = data['gibbs']['controls']
    ground = [F(1), F(0), F(0), F(0)]
    assert checker.D(ground, ground) == []
    assert checker.D([F(1, 4)] * 4, ground) == controls['unsupported_ground_KL']['divergence'] == 'Infinity'
    tied = list(map(F, controls['tied_ground']['actual_infinite_price_limit']))
    assert tied == [F(1, 2), F(1, 2), F(0), F(0)]
    assert checker.D(ground, tied) == checker.H(tied) == [[2, '1']]
    assert controls['nonconstant_ground']['finite_price_ground_attained'] is False
    for row in controls['constant_cost']['samples']:
        assert row['law'] == ['1/4'] * 4 and row['mean_cost'] == '2'
    assert controls['constant_cost']['active_interval_empty'] is True


def test_unrestricted_inverse_is_not_cap_shadow_price(data):
    control = data['gibbs']['controls']['unrestricted_inverse_above_cap']
    assert control['inverse_price'] == [[3, '-1']]
    assert control['inverse_gibbs_law'] == ['1/4', '3/4']
    assert control['cap_optimizer'] == ['1/2', '1/2']
    assert control['cap_shadow_price'] == [] and control['cap_constraint_gap'] == '1/4'
    assert control['inverse_entropy_gap_to_cap'] == [[2, '-1'], [3, '3/4']]
    assert F(control['exp_four_times_entropy_gap']) == F(27, 16) > 1
    assert control['negative_inverse_is_budget_shadow_price'] is False


def test_unique_midpoint_solve_and_all_prefix_balances(data):
    ledger = data['ledger']
    assert F(ledger['determinant']) == F(29, 16) > 0
    for run in ledger['runs']:
        steps = run['steps']
        for n, prefix in enumerate(run['prefixes']):
            supply = sum(F(row['supply']) for row in steps[:n])
            loss = sum(F(row['loss']) for row in steps[:n])
            delta = F(prefix['delta_H'])
            assert delta == supply - loss
            assert F(prefix['persistence_floor_rhs']) == delta + 2 * F(run['epsilon']) * F(run['h0']) * n
            assert F(prefix['persistence_slack']) >= 0
        for k, row in enumerate(steps):
            x, nxt = list(map(F, run['states'][k])), list(map(F, run['states'][k + 1]))
            assert list(map(F, row['midpoint'])) == [(a + b) / 2 for a, b in zip(x, nxt, strict=True)]
            assert F(row['H_after']) - F(row['H_before']) == F(row['supply']) - F(row['loss'])


def test_stationary_persistence_floor_is_sharp(data):
    run = data['ledger']['runs'][2]
    assert run['states'] == [['2/5', '4/5']] * 6
    assert run['epsilon'] == '1/2' and run['h0'] == '2/5'
    assert all(step['H_midpoint'] == step['supply'] == step['loss'] == '2/5' for step in run['steps'])
    assert all(prefix['persistence_slack'] == '0' for prefix in run['prefixes'])


def test_negative_R_gives_nonuniqueness_and_nonexistence(data):
    control = data['ledger']['controls']['negative_R_singular']
    assert control['midpoint_left'] == [['0', '0'], ['0', '0']]
    assert control['R_positive_semidefinite'] is False
    assert control['initial_zero_nonunique_solutions'][0] != control['initial_zero_nonunique_solutions'][1]
    assert control['impossible_rhs'] == ['2', '0']


def test_endpoint_floor_does_not_imply_midpoint_floor(data):
    control = data['ledger']['controls']['endpoint_floor']
    assert control['run']['states'] == [['1'], ['-1'], ['1'], ['-1'], ['1']]
    assert all(step['H_before'] == step['H_after'] == '1/2' and step['H_midpoint'] == '0' for step in control['run']['steps'])
    assert F(control['actual_total_supply']) == 0 < F(control['alleged_endpoint_floor_rhs']) == 4
    assert control['endpoint_substitution_valid'] is False


MUTATIONS = [
    (['version'], True),
    (['scope', 'physical_temperature'], True),
    (['scope', 'full_T2_complete'], True),
    (['scope', 'general_Gibbs_theorem_from_samples'], True),
    (['gibbs', 'costs', 1], 2),
    (['gibbs', 'cmin'], '-1'),
    (['gibbs', 'c0'], '1'),
    (['gibbs', 'regimes', 0, 'optimizer'], ['1', '0', '0', '0']),
    (['gibbs', 'regimes', 1, 'price'], []),
    (['gibbs', 'regimes', 1, 'finite_price_mean_positive'], False),
    (['gibbs', 'regimes', 2, 'budget_interval', 1], '1'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'exp_price_ratio'], True),
    (['gibbs', 'regimes', 2, 'samples', 0, 'exponential_weights', 1], '1/3'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'partition'], '1'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'law', 0], '1/4'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'budget'], '1/2'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'mean_cost'], '0'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'variance'], '0'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'entropy'], []),
    (['gibbs', 'regimes', 2, 'samples', 0, 'inverse_price_ratio'], '3'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'dvalue_db'], []),
    (['gibbs', 'regimes', 2, 'samples', 0, 'dprice_db'], '0'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'dcost_dprice'], '0'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'KL_self'], 'Infinity'),
    (['gibbs', 'regimes', 2, 'samples', 0, 'feasible_nonuniform', 'KL_to_optimizer'], []),
    (['gibbs', 'regimes', 2, 'samples', 0, 'feasible_nonuniform', 'optimal_entropy_gap'], []),
    (['gibbs', 'regimes', 3, 'constraint_gap'], '1/8'),
    (['gibbs', 'regimes', 4, 'constraint_gap'], '0'),
    (['gibbs', 'symbolic', 'residuals', 'value_derivative_minus_price'], '1'),
    (['gibbs', 'controls', 'constant_cost', 'positive_price_not_unique'], False),
    (['gibbs', 'controls', 'tied_ground', 'actual_infinite_price_limit', 0], '1'),
    (['gibbs', 'controls', 'nonconstant_ground', 'finite_price_ground_attained'], True),
    (['gibbs', 'controls', 'unsupported_ground_KL', 'divergence'], []),
    (['gibbs', 'controls', 'unrestricted_inverse_above_cap', 'cap_shadow_price'], [[3, '-1']]),
    (['gibbs', 'controls', 'unrestricted_inverse_above_cap', 'inverse_price'], []),
    (['gibbs', 'controls', 'unrestricted_inverse_above_cap', 'negative_inverse_is_budget_shadow_price'], True),
    (['gibbs', 'controls', 'unrestricted_inverse_above_cap', 'cap_optimizer'], ['1/4', '3/4']),
    (['ledger', 'R', 0, 0], '-1/2'),
    (['ledger', 'determinant'], '0'),
    (['ledger', 'inverse', 0, 0], '1'),
    (['ledger', 'domination_residual', 0, 0], '1'),
    (['ledger', 'runs', 0, 'states', 1, 0], '1'),
    (['ledger', 'runs', 0, 'steps', 0, 'midpoint', 0], '0'),
    (['ledger', 'runs', 1, 'steps', 0, 'output', 0], '0'),
    (['ledger', 'runs', 1, 'steps', 0, 'supply'], '0'),
    (['ledger', 'runs', 0, 'steps', 0, 'loss'], '0'),
    (['ledger', 'runs', 0, 'steps', 0, 'balance_residual'], '1'),
    (['ledger', 'runs', 0, 'prefixes', 1, 'telescope_residual'], '1'),
    (['ledger', 'runs', 2, 'h0'], '1/2'),
    (['ledger', 'runs', 2, 'prefixes', 5, 'persistence_slack'], '1'),
    (['ledger', 'controls', 'negative_R_singular', 'R_positive_semidefinite'], True),
    (['ledger', 'controls', 'negative_R_singular', 'determinant'], '1'),
    (['ledger', 'controls', 'endpoint_floor', 'endpoint_substitution_valid'], True),
    (['ledger', 'controls', 'endpoint_floor', 'actual_total_supply'], '4'),
]


@pytest.mark.parametrize('path,value', MUTATIONS, ids=['/'.join(map(str, path)) for path, value in MUTATIONS])
def test_checker_rejects_mutation(data, path, value):
    damaged = deepcopy(data)
    target = damaged
    for key in path[:-1]:
        target = target[key]
    target[path[-1]] = value
    with pytest.raises(ValueError):
        checker.check_payload(damaged)


@pytest.mark.parametrize('path', [
    ['gibbs', 'regimes'], ['gibbs', 'regimes', 2, 'samples'],
    ['ledger', 'runs'], ['ledger', 'runs', 0, 'steps'], ['ledger', 'runs', 0, 'prefixes'],
])
def test_checker_rejects_incomplete_coverage(data, path):
    damaged = deepcopy(data)
    target = damaged
    for key in path:
        target = target[key]
    target.pop()
    with pytest.raises(ValueError):
        checker.check_payload(damaged)


def test_manifest_binds_complete_sources_and_artifacts():
    checker.check_manifest(json.loads((BASE / 'manifest.json').read_text()))


@pytest.mark.parametrize('group', ['sources', 'artifacts'])
def test_manifest_rejects_missing_coverage(group):
    damaged = json.loads((BASE / 'manifest.json').read_text())
    damaged[group].pop(next(iter(damaged[group])))
    with pytest.raises(ValueError):
        checker.check_manifest(damaged)


@pytest.mark.parametrize('group', ['sources', 'artifacts'])
def test_manifest_rejects_changed_bytes(group):
    damaged = json.loads((BASE / 'manifest.json').read_text())
    damaged[group][next(iter(damaged[group]))] = '0' * 64
    with pytest.raises(ValueError):
        checker.check_manifest(damaged)
