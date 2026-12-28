"""Exact Gibbs endpoint/derivative and dissipative midpoint fixtures.

Scratch finite mathematics only: prices are Gibbs multipliers, storage is a
quadratic form, and no Hawking or geometric calibration is inferred.
"""
from collections import defaultdict
import sympy as sp


def rational(x):
    return str(sp.Rational(x))


def logs(terms):
    out = defaultdict(lambda: sp.Rational(0))
    for coefficient, argument in terms:
        c, a = sp.Rational(coefficient), sp.Rational(argument)
        if a <= 0:
            raise ValueError('logarithm argument must be positive')
        for p, power in sp.factorint(a.p).items():
            out[int(p)] += c * power
        for p, power in sp.factorint(a.q).items():
            out[int(p)] -= c * power
    return [[p, str(c)] for p, c in sorted(out.items()) if c]


def entropy(p):
    return logs([(-a, a) for a in p if a])


def kl(p, q):
    if any(a > 0 and b == 0 for a, b in zip(p, q, strict=True)):
        return 'Infinity'
    return logs([(a, a / b) for a, b in zip(p, q, strict=True) if a])


def gibbs(cost, r):
    lam = sp.log(r)
    weights = [sp.simplify(sp.exp(-lam * c)) for c in cost]
    Z = sum(weights)
    return weights, Z, [sp.simplify(w / Z) for w in weights]


def gibbs_sample(r):
    cost = [0, 1, 1, 1]
    weights, Z, p = gibbs(cost, r)
    mean = sum(a * c for a, c in zip(p, cost, strict=True))
    variance = sum(a * (c - mean) ** 2 for a, c in zip(p, cost, strict=True))
    b = mean
    price_ratio = sp.simplify(3 * (1 - b) / b)
    competitor = [1 - b, b, 0, 0]
    gap = logs([(a, prime) for prime, a in entropy(p)] + [(-sp.Rational(a), prime) for prime, a in entropy(competitor)])
    variational_residual = logs([(a, prime) for prime, a in kl(competitor, p)] +
        [(a, prime) for prime, a in entropy(competitor)] + [(-mean, r), (-1, Z)])
    return dict(exp_price_ratio=r, price=logs([(1, r)]), costs=cost,
        exponential_weights=list(map(rational, weights)), partition=rational(Z), law=list(map(rational, p)),
        budget=rational(b), mean_cost=rational(mean), variance=rational(variance), entropy=entropy(p),
        inverse_price_ratio=rational(price_ratio), dvalue_db=logs([(1, price_ratio)]),
        dprice_db=rational(-1 / (b * (1 - b))), dcost_dprice=rational(-variance),
        KL_self=kl(p, p),
        feasible_nonuniform=dict(law=list(map(rational, competitor)), mean_cost=rational(b),
            entropy=entropy(competitor), KL_to_optimizer=kl(competitor, p),
            optimal_entropy_gap=gap, variational_identity_residual=variational_residual))


def gibbs_models():
    b = sp.Symbol('b', positive=True)
    lam = sp.Symbol('lam', real=True)
    q = [1 / (1 + 3 * sp.exp(-lam))] + [sp.exp(-lam) / (1 + 3 * sp.exp(-lam))] * 3
    C = sp.simplify(sum(q[1:]))
    var = sp.simplify(sum(q[i] * ([0, 1, 1, 1][i] - C) ** 2 for i in range(4)))
    V = -(1 - b) * sp.log(1 - b) - b * sp.log(b / 3)
    inverse = sp.log(3 * (1 - b) / b)
    residuals = dict(value_derivative_minus_price=str(sp.simplify(sp.expand_log(sp.diff(V, b) - inverse, force=True))),
        inverse_derivative_plus_inverse_variance=str(sp.simplify(sp.diff(inverse, b) + 1 / (b * (1 - b)))),
        cost_derivative_plus_variance=str(sp.simplify(sp.diff(C, lam) + var)))
    assert set(residuals.values()) == {'0'}
    uniform = [sp.Rational(1, 4)] * 4
    ground = [sp.Rational(1), sp.Rational(0), sp.Rational(0), sp.Rational(0)]
    tied = []
    constant = []
    for r in [1, 3, 9]:
        for costs, dest in [([0, 0, 1, 1], tied), ([2, 2, 2, 2], constant)]:
            w, Z, p = gibbs(costs, r)
            dest.append(dict(exp_price_ratio=r, exponential_weights=list(map(rational, w)), partition=rational(Z),
                law=list(map(rational, p)), mean_cost=rational(sum(c * a for c, a in zip(costs, p, strict=True))), entropy=entropy(p)))
    limits = [str(sp.limit(a, lam, sp.oo)) for a in q]
    tied_q = [1 / (2 + 2 * sp.exp(-lam))] * 2 + [sp.exp(-lam) / (2 + 2 * sp.exp(-lam))] * 2
    tied_limit = [sp.limit(a, lam, sp.oo) for a in tied_q]
    return dict(costs=[0, 1, 1, 1], cmin='0', c0='3/4',
        regimes=[dict(status='infeasible', budget='-1/4', optimizer=None, minimum_cost='0'),
            dict(status='ground_endpoint', budget='0', optimizer=list(map(rational, ground)), value=[],
                 price='positive_infinity_limit_only', finite_price_mean_positive=True),
            dict(status='active', budget_interval=['0', '3/4'], samples=[gibbs_sample(r) for r in [2, 3, 9, 27]]),
            dict(status='zero_price_binding', budget='3/4', optimizer=list(map(rational, uniform)), value=entropy(uniform),
                 price=[], mean_cost='3/4', constraint_gap='0'),
            dict(status='slack', budget='7/8', optimizer=list(map(rational, uniform)), value=entropy(uniform),
                 price=[], mean_cost='3/4', constraint_gap='1/8')],
        symbolic=dict(domain='0 < b < 3/4', inverse='log(3*(1-b)/b)',
            value='-(1-b)*log(1-b)-b*log(b/3)', cost='3/(exp(lam)+3)',
            dprice='-1/(b*(1-b))', dcost='-3*exp(lam)/(exp(lam)+3)^2', residuals=residuals),
        controls=dict(constant_cost=dict(costs=[2, 2, 2, 2], cmin='2', c0='2', samples=constant,
                variance='0', positive_price_not_unique=True, active_interval_empty=True),
            tied_ground=dict(costs=[0, 0, 1, 1], minimizers=[0, 1], samples=tied,
                actual_infinite_price_limit=list(map(rational, tied_limit)), ground_entropy=entropy(tied_limit)),
            nonconstant_ground=dict(actual_infinite_price_limit=limits, ground_support=[0],
                finite_price_excited_mass='3/(exp(lam)+3)', finite_price_ground_attained=False),
            unsupported_ground_KL=dict(source=list(map(rational, uniform)), target=list(map(rational, ground)),
                unsupported_indices=[1, 2, 3], divergence=kl(uniform, ground)),
            infeasible_ground_competitor=dict(law=['0', '1', '0', '0'], mean_cost='1', budget='0', feasible=False),
            unrestricted_inverse_above_cap=dict(costs=[0, 1], budget='3/4', inverse_price=logs([(1, sp.Rational(1, 3))]),
                actual_exponential_weights=vector(gibbs([0, 1], sp.Rational(1, 3))[0]), partition='4',
                inverse_gibbs_law=vector(gibbs([0, 1], sp.Rational(1, 3))[2]), inverse_mean_cost='3/4',
                cap_optimizer=['1/2', '1/2'], cap_mean_cost='1/2', cap_constraint_gap='1/4', cap_shadow_price=[],
                inverse_entropy_gap_to_cap=kl([sp.Rational(1, 4), sp.Rational(3, 4)], [sp.Rational(1, 2)] * 2),
                exp_four_times_entropy_gap='27/16', negative_inverse_is_budget_shadow_price=False)))


def matrix(A):
    return [[rational(A[i, j]) for j in range(A.cols)] for i in range(A.rows)]


def vector(v):
    return [rational(a) for a in v]


def energy(S, x):
    return sp.simplify((x.T * S * x)[0] / 2)


def ledger_run(name, S, J, R, B, x0, inputs, epsilon, h0=None):
    A = (J - R) * S
    M = sp.eye(S.rows) - A / 2
    N = sp.eye(S.rows) + A / 2
    states, rows = [sp.Matrix(x0)], []
    for scalar in inputs:
        u = sp.Matrix([scalar])
        x = states[-1]
        nxt = sp.simplify(M.inv() * (N * x + B * u))
        mid = (x + nxt) / 2
        y = B.T * S * mid
        supply = sp.simplify((y.T * u)[0])
        loss = sp.simplify((mid.T * S * R * S * mid)[0])
        delta = energy(S, nxt) - energy(S, x)
        residual = sp.simplify(delta - supply + loss)
        assert residual == 0
        rows.append(dict(input=vector(u), midpoint=vector(mid), output=vector(y),
            H_before=rational(energy(S, x)), H_after=rational(energy(S, nxt)), H_midpoint=rational(energy(S, mid)),
            supply=rational(supply), loss=rational(loss), balance_residual=rational(residual),
            equation_residual=vector(sp.simplify(nxt - x - A * mid - B * u))))
        states.append(nxt)
    floor = min((sp.Rational(row['H_midpoint']) for row in rows), default=sp.Rational(0)) if h0 is None else h0
    sums = []
    for n in range(len(inputs) + 1):
        supply = sum(sp.Rational(row['supply']) for row in rows[:n])
        loss = sum(sp.Rational(row['loss']) for row in rows[:n])
        delta = energy(S, states[n]) - energy(S, states[0])
        lower = delta + 2 * epsilon * floor * n
        sums.append(dict(transitions=n, total_supply=rational(supply), total_loss=rational(loss),
            delta_H=rational(delta), telescope_residual=rational(delta - supply + loss),
            persistence_floor_rhs=rational(lower), persistence_slack=rational(supply - lower)))
    return dict(name=name, initial=vector(states[0]), states=[vector(x) for x in states], steps=rows,
        epsilon=rational(epsilon), h0=rational(floor), midpoint_floor_holds=all(sp.Rational(r['H_midpoint']) >= floor for r in rows),
        prefixes=sums)


def ledger_models():
    S = sp.eye(2)
    J = sp.Matrix([[0, -1], [1, 0]])
    R = sp.eye(2) / 2
    B = sp.Matrix([1, 0])
    A = (J - R) * S
    M, N = sp.eye(2) - A / 2, sp.eye(2) + A / 2
    x, y, u = sp.symbols('x y u', real=True)
    old = sp.Matrix([x, y])
    nxt = sp.simplify(M.inv() * (N * old + B * sp.Matrix([u])))
    generic_residual = [str(sp.simplify(a)) for a in nxt - old - A * ((old + nxt) / 2) - B * sp.Matrix([u])]
    stationary = [sp.Rational(2, 5), sp.Rational(4, 5)]
    runs = [ledger_run('unforced_decay', S, J, R, B, [1, 0], [0] * 5, sp.Rational(1, 2)),
        ledger_run('signed_driving', S, J, R, B, [1, -1], [1, 0, -1, 2, sp.Rational(1, 2)], sp.Rational(1, 2)),
        ledger_run('stationary_floor', S, J, R, B, stationary, [1] * 5, sp.Rational(1, 2), sp.Rational(2, 5))]
    negative_R = -2 * sp.eye(2)
    bad_A = -negative_R
    bad_M = sp.eye(2) - bad_A / 2
    endpoint = ledger_run('positive_endpoints_zero_midpoint', sp.eye(1), sp.zeros(1), sp.eye(1), sp.ones(1),
        [1], [-2, 2, -2, 2], sp.Rational(1), sp.Rational(0))
    return dict(S=matrix(S), J=matrix(J), R=matrix(R), B=matrix(B), A=matrix(A),
        midpoint_left=matrix(M), midpoint_right=matrix(N), determinant=rational(M.det()), inverse=matrix(M.inv()),
        cayley=matrix(M.inv() * N), input_response=matrix(M.inv() * B),
        generic_equation_residual=generic_residual, domination_residual=matrix(S * R * S - sp.Rational(1, 2) * S),
        runs=runs, controls=dict(negative_R_singular=dict(S=matrix(S), J=matrix(sp.zeros(2)), R=matrix(negative_R),
            A=matrix(bad_A), midpoint_left=matrix(bad_M), determinant=rational(bad_M.det()), R_positive_semidefinite=False,
            initial_zero_nonunique_solutions=[['0', '0'], ['1', '0']], initial_nonzero=['1', '0'],
            impossible_rhs=['2', '0']), endpoint_floor=dict(run=endpoint, endpoint_h0='1/2',
                alleged_endpoint_floor_rhs='4', actual_total_supply='0', endpoint_substitution_valid=False)))


SCOPE = dict(gibbs_costs=[0, 1, 1, 1], probabilities='actual normalized exponential weights at lambda=log(integer)',
    regimes='all five exact finite budget branches; analytical identities for this explicit cost array',
    entropy='Shannon nats; exact rational coefficients of prime logarithms',
    KL='support-sensitive; infinity if positive source mass meets zero target mass',
    ledger='exact rational midpoint solve and supplied/dissipated quadratic storage',
    persistence='floor at every midpoint, not endpoint-only storage',
    general_Gibbs_theorem_from_samples=False, physical_temperature=False, physical_area_calibration=False,
    spacetime_clock=False, gravitational_closure=False, full_T2_complete=False)


def build_models():
    return dict(version=1, gibbs=gibbs_models(), ledger=ledger_models(), scope=SCOPE)
