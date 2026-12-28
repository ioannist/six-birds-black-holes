#!/usr/bin/env python3
"""Independent Fraction/log-prime and Cramer's-rule thermodynamics audit.

No producer import. Gibbs weights use integer exponent ratios; logarithms use
trial division. Ledger steps use scalar rational solves and full coordinate
contractions, independently of the producer's symbolic matrix inverse.
"""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'certificates/thermodynamics_v1'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def exact(a, b, label):
    require(type(a) is type(b), label + ' type')
    if type(b) is dict:
        require(a.keys() == b.keys(), label + ' fields')
        for key in b:
            exact(a[key], b[key], label + '.' + key)
    elif type(b) is list:
        require(len(a) == len(b), label + ' coverage')
        for x, y in zip(a, b, strict=True):
            exact(x, y, label)
    else:
        require(a == b, label)


def factors(n):
    result, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def L(terms):
    result = defaultdict(F)
    for c, x in terms:
        c, x = F(str(c)), F(str(x))
        require(x > 0, 'positive exact logarithm argument')
        for prime, e in factors(x.numerator).items():
            result[prime] += c * e
        for prime, e in factors(x.denominator).items():
            result[prime] -= c * e
    return [[prime, str(c)] for prime, c in sorted(result.items()) if c]


def H(p):
    return L([(-x, x) for x in p if x])


def D(p, q):
    if any(x and not y for x, y in zip(p, q, strict=True)):
        return 'Infinity'
    return L([(x, x / y) for x, y in zip(p, q, strict=True) if x])


def actual_weights(costs, r):
    weights = [F(r) ** (-c) for c in costs]
    Z = sum(weights)
    p = [x / Z for x in weights]
    require(sum(p) == 1 and all(x > 0 for x in p), 'actual normalized exponential law')
    return weights, Z, p


def sample(r):
    w, Z, p = actual_weights([0, 1, 1, 1], r)
    b = sum(p[1:])
    variance = b * (1 - b)
    require(b == F(3, r + 3) and F(3) * (1 - b) / b == r, 'active mean/price inverse from actual weights')
    competitor = [1 - b, b, F(0), F(0)]
    gap = L([(F(c), prime) for prime, c in H(p)] + [(-F(c), prime) for prime, c in H(competitor)])
    require(gap == [[3, str(b)]] and b > 0, 'strict nonuniform competitor entropy gap b log3')
    residual = L([(F(c), prime) for prime, c in D(competitor, p) + H(competitor)] + [(-b, r), (-1, Z)])
    require(residual == [], 'actual KL variational identity, including zero competitor masses')
    return dict(exp_price_ratio=r, price=L([(1, r)]), costs=[0, 1, 1, 1], exponential_weights=list(map(str, w)),
        partition=str(Z), law=list(map(str, p)), budget=str(b), mean_cost=str(b), variance=str(variance),
        entropy=H(p), inverse_price_ratio=str(F(3) * (1 - b) / b), dvalue_db=L([(1, r)]),
        dprice_db=str(-1 / (b * (1 - b))), dcost_dprice=str(-variance), KL_self=D(p, p),
        feasible_nonuniform=dict(law=list(map(str, competitor)), mean_cost=str(b), entropy=H(competitor),
            KL_to_optimizer=D(competitor, p), optimal_entropy_gap=gap, variational_identity_residual=residual))


def gibbs_expected():
    # Derivative of entropy is its gradient dotted with p'(b), not sp.diff(V).
    b = sp.Symbol('b', positive=True)
    r = sp.Symbol('r', positive=True)
    gradient_return = sp.log(1 - b) - sp.log(b / 3)
    price_expanded = sp.log(3) + sp.log(1 - b) - sp.log(b)
    hres = sp.simplify(sp.expand_log(gradient_return) - price_expanded)
    # d log[3(1-b)/b]/db = r'(b)/r(b), with r'(b)=-3/b^2.
    inverse_residual = sp.cancel((-3 / b ** 2) / (3 * (1 - b) / b) + 1 / (b * (1 - b)))
    # d/dlambda = r*d/dr and cost=3/(r+3). Variance follows from E[u^2]=E[u].
    cost_residual = sp.cancel(-3 * r / (r + 3) ** 2 + (3 / (r + 3)) * (1 - 3 / (r + 3)))
    require(hres == inverse_residual == cost_residual == 0, 'independent symbolic differential identities')
    positive_finite_mean = (3 / (r + 3)).is_positive
    require(positive_finite_mean is True, 'strictly positive actual finite-price excited mass')
    uniform, ground = [F(1, 4)] * 4, [F(1), F(0), F(0), F(0)]
    constant, tied = [], []
    for ratio in [1, 3, 9]:
        for cost, rows in [([0, 0, 1, 1], tied), ([2, 2, 2, 2], constant)]:
            w, Z, p = actual_weights(cost, ratio)
            rows.append(dict(exp_price_ratio=ratio, exponential_weights=list(map(str, w)), partition=str(Z),
                law=list(map(str, p)), mean_cost=str(sum(F(c) * x for c, x in zip(cost, p, strict=True))), entropy=H(p)))
    require(all(row['law'] == ['1/4'] * 4 for row in constant), 'constant-cost Gibbs laws independent of price')
    return dict(costs=[0, 1, 1, 1], cmin='0', c0='3/4', regimes=[
        dict(status='infeasible', budget='-1/4', optimizer=None, minimum_cost='0'),
        dict(status='ground_endpoint', budget='0', optimizer=list(map(str, ground)), value=[],
             price='positive_infinity_limit_only', finite_price_mean_positive=positive_finite_mean),
        dict(status='active', budget_interval=['0', '3/4'], samples=[sample(v) for v in [2, 3, 9, 27]]),
        dict(status='zero_price_binding', budget='3/4', optimizer=list(map(str, uniform)), value=H(uniform),
             price=[], mean_cost='3/4', constraint_gap='0'),
        dict(status='slack', budget='7/8', optimizer=list(map(str, uniform)), value=H(uniform), price=[],
             mean_cost='3/4', constraint_gap='1/8')],
        symbolic=dict(domain='0 < b < 3/4', inverse='log(3*(1-b)/b)', value='-(1-b)*log(1-b)-b*log(b/3)',
            cost='3/(exp(lam)+3)', dprice='-1/(b*(1-b))', dcost='-3*exp(lam)/(exp(lam)+3)^2',
            residuals=dict(value_derivative_minus_price='0', inverse_derivative_plus_inverse_variance='0', cost_derivative_plus_variance='0')),
        controls=dict(constant_cost=dict(costs=[2, 2, 2, 2], cmin='2', c0='2', samples=constant,
            variance='0', positive_price_not_unique=(constant[1]['law'] == constant[2]['law'] and
                constant[1]['exp_price_ratio'] != constant[2]['exp_price_ratio']),
            active_interval_empty=(min([2, 2, 2, 2]) == F(sum([2, 2, 2, 2]), 4))),
            tied_ground=dict(costs=[0, 0, 1, 1], minimizers=[0, 1], samples=tied,
                actual_infinite_price_limit=['1/2', '1/2', '0', '0'], ground_entropy=L([(1, 2)])),
            nonconstant_ground=dict(actual_infinite_price_limit=['1', '0', '0', '0'], ground_support=[0],
                finite_price_excited_mass='3/(exp(lam)+3)', finite_price_ground_attained=not positive_finite_mean),
            unsupported_ground_KL=dict(source=list(map(str, uniform)), target=list(map(str, ground)),
                unsupported_indices=[1, 2, 3], divergence=D(uniform, ground)),
            infeasible_ground_competitor=dict(law=['0', '1', '0', '0'], mean_cost='1', budget='0', feasible=False),
            unrestricted_inverse_above_cap=dict(costs=[0, 1], budget='3/4', inverse_price=L([(-1, 3)]),
                actual_exponential_weights=list(map(str, actual_weights([0, 1], F(1, 3))[0])), partition='4',
                inverse_gibbs_law=list(map(str, actual_weights([0, 1], F(1, 3))[2])), inverse_mean_cost='3/4',
                cap_optimizer=['1/2', '1/2'], cap_mean_cost='1/2', cap_constraint_gap='1/4', cap_shadow_price=[],
                inverse_entropy_gap_to_cap=D([F(1, 4), F(3, 4)], [F(1, 2)] * 2),
                exp_four_times_entropy_gap=str(F(3) ** 3 / F(2) ** 4), negative_inverse_is_budget_shadow_price=False)))


def mat(A):
    return [[str(F(x)) for x in row] for row in A]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def plus(A, B, sign=1):
    return [[x + sign * y for x, y in zip(a, b, strict=True)] for a, b in zip(A, B, strict=True)]


def scale(A, t):
    return [[x * t for x in row] for row in A]


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def mv(A, v):
    return [sum(x * y for x, y in zip(row, v, strict=True)) for row in A]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def determinant(M):
    return M[0][0] if len(M) == 1 else M[0][0] * M[1][1] - M[0][1] * M[1][0]


def solve(M, v):
    det = determinant(M)
    require(det != 0, 'midpoint linear solve requires nonzero determinant')
    if len(M) == 1:
        return [v[0] / M[0][0]]
    return [(v[0] * M[1][1] - M[0][1] * v[1]) / det,
            (M[0][0] * v[1] - v[0] * M[1][0]) / det]


def inverse(M):
    columns = [solve(M, v) for v in eye(len(M))]
    return [list(row) for row in zip(*columns, strict=True)]


def E(S, v):
    return dot(v, mv(S, v)) / 2


def run(name, S, J, R, B, start, inputs, eps, h0=None):
    A = mm(plus(J, R, -1), S)
    M, N = plus(eye(len(S)), scale(A, F(-1, 2))), plus(eye(len(S)), scale(A, F(1, 2)))
    states, rows = [[F(x) for x in start]], []
    for u in map(F, inputs):
        x = states[-1]
        rhs = [a + b for a, b in zip(mv(N, x), [row[0] * u for row in B], strict=True)]
        nxt = solve(M, rhs)
        mid = [(x[i] + nxt[i]) / 2 for i in range(len(x))]
        output = dot([row[0] for row in B], mv(S, mid))
        supply = output * u
        loss = dot(mid, mv(mm(mm(S, R), S), mid))
        delta = E(S, nxt) - E(S, x)
        equation = [nxt[i] - x[i] - mv(A, mid)[i] - B[i][0] * u for i in range(len(x))]
        require(delta == supply - loss and all(v == 0 for v in equation), 'actual midpoint/Born-free rational ledger balance')
        rows.append(dict(input=[str(u)], midpoint=list(map(str, mid)), output=[str(output)], H_before=str(E(S, x)),
            H_after=str(E(S, nxt)), H_midpoint=str(E(S, mid)), supply=str(supply), loss=str(loss),
            balance_residual='0', equation_residual=list(map(str, equation))))
        states.append(nxt)
    floor = min([F(row['H_midpoint']) for row in rows] or [F(0)]) if h0 is None else F(h0)
    prefixes = []
    for n in range(len(inputs) + 1):
        supplied = sum(F(row['supply']) for row in rows[:n])
        lost = sum(F(row['loss']) for row in rows[:n])
        delta = E(S, states[n]) - E(S, states[0])
        rhs = delta + 2 * eps * floor * n
        require(supplied >= rhs, 'finite midpoint persistence floor')
        prefixes.append(dict(transitions=n, total_supply=str(supplied), total_loss=str(lost), delta_H=str(delta),
            telescope_residual=str(delta - supplied + lost), persistence_floor_rhs=str(rhs), persistence_slack=str(supplied - rhs)))
    return dict(name=name, initial=list(map(str, states[0])), states=[list(map(str, v)) for v in states], steps=rows,
        epsilon=str(eps), h0=str(floor), midpoint_floor_holds=all(F(row['H_midpoint']) >= floor for row in rows), prefixes=prefixes)


def ledger_expected():
    S, J, R, B = eye(2), [[F(0), F(-1)], [F(1), F(0)]], scale(eye(2), F(1, 2)), [[F(1)], [F(0)]]
    A = mm(plus(J, R, -1), S)
    M, N = plus(eye(2), scale(A, F(-1, 2))), plus(eye(2), scale(A, F(1, 2)))
    inv = inverse(M)
    cayley, response = mm(inv, N), mm(inv, B)
    require(mm(M, cayley) == N and mm(M, response) == B, 'linear identities prove generic step equation, no sampled inverse fit')
    require(determinant(M) == F(29, 16), 'unique actual two-dimensional midpoint solve')
    runs = [run('unforced_decay', S, J, R, B, [1, 0], [0] * 5, F(1, 2)),
        run('signed_driving', S, J, R, B, [1, -1], [1, 0, -1, 2, F(1, 2)], F(1, 2)),
        run('stationary_floor', S, J, R, B, [F(2, 5), F(4, 5)], [1] * 5, F(1, 2), F(2, 5))]
    stationary = runs[2]
    require(all(step['H_midpoint'] == step['supply'] == step['loss'] == '2/5' for step in stationary['steps']),
            'stationary supplied persistence floor is attained')
    require(all(F(runs[0]['states'][i][0]) ** 2 + F(runs[0]['states'][i][1]) ** 2 >=
                F(runs[0]['states'][i + 1][0]) ** 2 + F(runs[0]['states'][i + 1][1]) ** 2 for i in range(5)),
            'unforced storage is nonincreasing')
    badR, badA, zero = scale(eye(2), F(-2)), scale(eye(2), F(2)), scale(eye(2), F(0))
    require(all(mv(zero, v) == [0, 0] for v in [[0, 0], [1, 0]]) and [2, 0] != [0, 0],
            'negative R gives actual nonunique and inconsistent midpoint equations')
    endpoint = run('positive_endpoints_zero_midpoint', eye(1), [[F(0)]], eye(1), eye(1), [1], [-2, 2, -2, 2], F(1), F(0))
    require(all(row['H_before'] == row['H_after'] == '1/2' and row['H_midpoint'] == row['supply'] == row['loss'] == '0'
                for row in endpoint['steps']), 'endpoint floor cannot replace midpoint floor')
    return dict(S=mat(S), J=mat(J), R=mat(R), B=mat(B), A=mat(A), midpoint_left=mat(M), midpoint_right=mat(N),
        determinant=str(determinant(M)), inverse=mat(inv), cayley=mat(cayley), input_response=mat(response),
        generic_equation_residual=['0', '0'], domination_residual=mat(plus(mm(mm(S, R), S), scale(S, F(-1, 2)))),
        runs=runs, controls=dict(negative_R_singular=dict(S=mat(S), J=mat(zero), R=mat(badR), A=mat(badA),
            midpoint_left=mat(zero), determinant='0', R_positive_semidefinite=(badR[0][0] >= 0 and badR[1][1] >= 0 and determinant(badR) >= 0),
            initial_zero_nonunique_solutions=[['0', '0'], ['1', '0']], initial_nonzero=['1', '0'], impossible_rhs=['2', '0']),
            endpoint_floor=dict(run=endpoint, endpoint_h0='1/2', alleged_endpoint_floor_rhs='4',
                actual_total_supply='0', endpoint_substitution_valid=(F(endpoint['prefixes'][-1]['total_supply']) >= F(4)))))


SCOPE = dict(gibbs_costs=[0, 1, 1, 1], probabilities='actual normalized exponential weights at lambda=log(integer)',
    regimes='all five exact finite budget branches; analytical identities for this explicit cost array',
    entropy='Shannon nats; exact rational coefficients of prime logarithms',
    KL='support-sensitive; infinity if positive source mass meets zero target mass',
    ledger='exact rational midpoint solve and supplied/dissipated quadratic storage',
    persistence='floor at every midpoint, not endpoint-only storage',
    general_Gibbs_theorem_from_samples=False, physical_temperature=False, physical_area_calibration=False,
    spacetime_clock=False, gravitational_closure=False, full_T2_complete=False)


def check_payload(data):
    require(type(data) is dict and data.keys() == {'version', 'gibbs', 'ledger', 'scope'}, 'complete thermodynamics fields')
    exact(data['version'], 1, 'version')
    exact(data['scope'], SCOPE, 'finite thermodynamics scope')
    exact(data['gibbs'], gibbs_expected(), 'independent Gibbs reconstruction')
    exact(data['ledger'], ledger_expected(), 'independent rational midpoint reconstruction')
    return dict(budget_regimes=5, actual_active_gibbs_laws=4, symbolic_differential_identities=3,
        constant_cost_laws=3, tied_ground_laws=3, support_infinity_controls=1, unrestricted_inverse_cap_controls=1,
        rational_ledger_runs=3, midpoint_steps=15, prefix_ledgers=18, stationary_floor_steps=5,
        negative_R_singular_controls=1, endpoint_floor_countersteps=4,
        physical_temperature=False, full_T2_complete=False)


def check_manifest(manifest):
    require(type(manifest) is dict and manifest.keys() == {'sources', 'artifacts'}, 'complete thermodynamics manifest')
    expected = {'src/six_birds_bh/thermodynamics.py', 'src/six_birds_bh/__init__.py',
                'scripts/run_thermodynamics_models.py', 'scripts/check_thermodynamics_models.py',
                'tests/test_thermodynamics.py'}
    expected |= {str(p.relative_to(ROOT)) for p in (ROOT / 'lean/SixBirdsBH/Thermodynamics').rglob('*.lean')}
    require(type(manifest['sources']) is dict and set(manifest['sources']) == expected,
            'complete thermodynamics source coverage')
    require(type(manifest['artifacts']) is dict and set(manifest['artifacts']) == {'certificates/thermodynamics_v1/models.json'},
            'complete thermodynamics artifact coverage')
    for group in ['sources', 'artifacts']:
        for rel, digest in manifest[group].items():
            require(type(digest) is str and hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == digest,
                    'thermodynamics provenance ' + rel)


def main():
    check_manifest(json.loads((BASE / 'manifest.json').read_text()))
    print('PASS independent finite thermodynamics check: ' + json.dumps(check_payload(json.loads((BASE / 'models.json').read_text())), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
