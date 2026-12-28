"""Exact finite two-cut network and logarithmic Page free-energy fixtures.

Rational exponential coordinates describe actual real times and smoothing.
Values are exact prime-log vectors; no floating certificate is used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod
import sympy as sp

Q_VALUES = [1, 4, 9, 16, 25, 36, 81]
EPS_VALUES = [Fraction(1, 2), Fraction(1), Fraction(3, 2)]
SCOPE = dict(
    chart='Q=exp(S0/epsilon)>=1, R=exp(t/epsilon) in[1,Q], epsilon rational>0',
    values='exact rationals and canonical rational coefficients of log(prime)',
    inequalities='rational premises of proved real-log inequalities; no floating certificate',
    scalar_deficit='tropical F0 minus soft free energy; not macro closure CMI',
    actual_network_cut_family=True,
    cut_family='all fixed-boundary vertex bipartitions of the three-vertex path',
    normalized_entropy=False, macro_CD_adapter=False,
    unitary_capacity_derivation=False, finite_Hilbert_bond_dimension_return=False,
    replica_or_quenched_interpretation=False, epsilon_is_bond_dimension=False,
    finite_grid_proves_general_theorem=False, full_T4=False,
    primary_spectral_H4_counterexample_preserved=True, physical_gravity_claim=False)


def must(test,label):
    if not test:raise ValueError(label)

def prime_logs(terms):
    """Producer factorization via SymPy's exact integer factorization."""
    out=defaultdict(Fraction)
    for coefficient,argument in terms:
        c,x=Fraction(coefficient),Fraction(argument)
        must(x>0,'positive real logarithm argument')
        for p,k in sp.factorint(x.numerator).items():out[int(p)]+=c*int(k)
        for p,k in sp.factorint(x.denominator).items():out[int(p)]-=c*int(k)
    return [[p,str(c)] for p,c in sorted(out.items()) if c]

def grid():
    rows=[]
    for Q in Q_VALUES:
        s=Fraction(isqrt(Q));points={Fraction(1),s,Fraction(Q)}
        if Q>1:
            points.update([s-Fraction(1,2),s+Fraction(1,2)])
            points.update(Fraction(Q)/r for r in list(points))
        for eps in EPS_VALUES:
            rows.extend((Fraction(Q),R,eps) for R in sorted(points))
    return rows

def case(Q,R,eps):
    Q,R,eps=map(Fraction,[Q,R,eps])
    must(eps>0 and Q>=1 and 1<=R<=Q,'positive smoothing and physical coordinate interval')
    z=1/R+R/Q;u=min(R,Q/R);a=min(R*R/Q,Q/(R*R))
    w=R*R/(Q+R*R);other=1-w;slope=1-2*w;tie=R*R==Q
    phase='tie' if tie else 'pre' if R*R<Q else 'post'
    selected=None if tie else 1 if phase=='pre' else -1
    m=Q*z*z/4
    endpoint=R in [1,Q]
    return dict(Q=str(Q),R=str(R),epsilon=str(eps),S0=prime_logs([(eps,Q)]),time=prime_logs([(eps,R)]),
        branch_costs=dict(no_island=prime_logs([(eps,R)]),island=prime_logs([(eps,Q/R)])),
        tropical=prime_logs([(eps,u)]),margin=prime_logs([(eps,1/a)]),
        partition_sum=str(z),partition_factor_base=str(u),exp_negative_margin=str(a),
        free_energy=prime_logs([(-eps,z)]),deficit=prime_logs([(eps,u),(eps,z)]),
        exact_deficit_rhs=prime_logs([(eps,1+a)]),tie_deficit=prime_logs([(eps,2)]),
        deficit_max_slack=prime_logs([(eps,2/(1+a))]),
        free_energy_max_gap=prime_logs([(eps/2,m)]),
        weights=dict(island=str(w),no_island=str(other),sum='1',logistic_argument=str(Q/(R*R))),
        slope=str(slope),selected_tropical_slope=selected,
        selected_slope_error=None if tie else str(abs(slope-selected)),
        selected_slope_error_bound=None if tie else str(2*a),
        suppressed_weight=None if tie else str(w if phase=='pre' else other),
        suppressed_weight_bound=None if tie else str(a),
        phase=phase,tie=tie,endpoint=endpoint,free_energy_negative=z>1,
        rational_proof_premises=dict(positive_scale=str(eps),positive_log_argument=str(1+a),
            log_argument_minus_one=str(a),two_minus_log_argument=str(1-a),
            factorization_residual=str(z-(1+a)/u),free_max_argument=str(m),
            free_max_argument_minus_one=str(m-1),
            free_max_square_witness=str((R*R-Q)**2/(4*Q*R*R)),
            endpoint_partition_minus_one=str(z-1) if endpoint else None,
            strict_deficit_max=tie is False,strict_free_max=tie is False),
        inequality_rules=dict(nonnegative='Real.log_nonneg',uniform='Real.log_le_log',
            tail='Real.log_le_sub_one_of_pos',strict='Real.log_pos',
            tail_bound_rhs=str(eps*a),uniform_bound=prime_logs([(eps,2)])))

def symbolic_derivative():
    S0,t=sp.symbols('S0 t',real=True);eps=sp.symbols('eps',positive=True)
    F=-eps*sp.log(sp.exp(-t/eps)+sp.exp(-(S0-t)/eps))
    D=sp.diff(F,t)
    ratio=(sp.exp(S0/eps)-sp.exp(2*t/eps))/(sp.exp(S0/eps)+sp.exp(2*t/eps))
    tanh=sp.tanh((S0-2*t)/(2*eps))
    must(sp.simplify(D-ratio)==0,'actual exp/log derivative has claimed ratio')
    must(sp.simplify((D-tanh).rewrite(sp.exp))==0,'actual exp/log derivative has claimed tanh')
    return dict(actual_F=str(F),actual_derivative=str(D),ratio=str(ratio),tanh=str(tanh),
        ratio_residual='0',tanh_residual='0',coordinate_slope='(Q-R**2)/(Q+R**2)',dR_dt='R/epsilon')

def controls():
    q=Fraction(4);r=Fraction(1);eps=Fraction(1);z=1/r+r/q
    actual_slope=(q-r*r)/(q+r*r);w=r*r/(q+r*r)
    return dict(wrong_slope_sign=dict(Q='4',R='1',actual=str(actual_slope),wrong=str(-actual_slope),equal=False),
        wrong_weight=dict(Q='4',R='1',actual_island=str(w),wrong_island=str(1-w),
            both_normalized=True,off_tie_equal=False,tie_weight_both='1/2'),
        wrong_free_energy_sign=dict(actual=prime_logs([(-eps,z)]),wrong=prime_logs([(eps,z)]),equal=False),
        entropy_interpretation=dict(Q='4',R='1',epsilon='1',partition='5/4',
            free_energy=prime_logs([(-eps,z)]),negative=True,normalized_entropy_claim=False),
        epsilon_zero=dict(Q='4',R='2',epsilon='0',accepted=False,
            reason='epsilon must be strictly positive; the exponential coordinate chart uses inverse epsilon'))


VERTICES = ['horizon', 'bulk', 'radiation']
EDGES = [[0, 1], [1, 2]]


def partitions():
    return [list(side) for side in product([False, True], repeat=3)
            if not side[0] and side[2]]


def crossing(side):
    return [i for i, (u, v) in enumerate(EDGES) if side[u] != side[v]]


def separates(removed):
    reached = {0}
    for _ in VERTICES:
        for i, (u, v) in enumerate(EDGES):
            if i not in removed and (u in reached or v in reached):
                reached.update([u, v])
    return 2 not in reached


def deletion_family():
    return [[i for i in range(2) if mask & (1 << i)] for mask in range(4)
            if separates([i for i in range(2) if mask & (1 << i)])]


def cut_case(Q, R, epsilon):
    Q, R, epsilon = map(Fraction, [Q, R, epsilon])
    # Capacities follow graph incidence; exponential weights multiply over crossings.
    costs = [Q/R, R]
    edge_weights = [1/x for x in costs]
    cuts = []
    for side in partitions():
        crossed = crossing(side)
        cut_cost = prime_logs([(epsilon, costs[e]) for e in crossed])
        weight = prod(edge_weights[e] for e in crossed)
        cuts.append(dict(side=side, crossing_edges=crossed, cost=cut_cost,
                         boltzmann_weight=str(weight), branch='island' if side[1] else 'no_island'))
    Z = sum(Fraction(c['boltzmann_weight']) for c in cuts)
    for cut in cuts:
        cut['normalized_weight'] = str(Fraction(cut['boltzmann_weight'])/Z)
    deletions = []
    for removed in deletion_family():
        deletions.append(dict(removed_edges=removed,
            cost=prime_logs([(epsilon, costs[e]) for e in removed]),
            boltzmann_weight=str(prod(edge_weights[e] for e in removed))))
    redundant_Z = sum(Fraction(d['boltzmann_weight']) for d in deletions)
    min_cost = prime_logs([(-epsilon, max(Fraction(c['boltzmann_weight']) for c in cuts))])
    deletion_min = prime_logs([(-epsilon, max(Fraction(c['boltzmann_weight']) for c in deletions))])
    must(min_cost == deletion_min, 'nonnegative capacities keep hard minimum under redundant deletion')
    return dict(Q=str(Q), R=str(R), epsilon=str(epsilon),
        edge_capacities=[prime_logs([(epsilon, x)]) for x in costs],
        cuts=cuts, minimum=min_cost, partition=str(Z), free_energy=prime_logs([(-epsilon, Z)]),
        separating_edge_subsets=deletions, deletion_minimum=deletion_min,
        deletion_partition=str(redundant_Z), extra_partition_term=str(redundant_Z-Z),
        deletion_free_energy=prime_logs([(-epsilon, redundant_Z)]),
        free_energy_difference=prime_logs([(epsilon, redundant_Z/Z)]),
        strict_free_energy_difference=redundant_Z > Z)


def boundary_controls():
    odd = []
    for k in range(5):
        N = 2*k+1
        margins = [abs(N-2*t) for t in range(N+1)]
        odd.append(dict(initial_integer_capacity=N, rounds=list(range(N+1)), margins=margins,
                        minimum_margin=min(margins), sampled_tie=False,
                        all_sampled_deficits_strictly_below_continuous_max=True))
    return dict(totalized_zero_smoothing=dict(S0=2, time=1, epsilon=0, hard_minimum=1,
                    totalized_free_energy=0, totalized_island_weight='1/2',
                    positive_epsilon_chart_admits_case=False),
                odd_integer_clocks=odd,
                zero_capacities_two_cuts=dict(Q='1', R='1', vertex_cut_partition='2',
                    edge_deletion_partition='3', hard_minimum_same=True))


def build_models():
    coordinates = grid()
    return dict(schema='six-birds-bh-page-cut-v1', scope=SCOPE,
        parameter_grid=dict(Q=Q_VALUES, epsilon=list(map(str, EPS_VALUES)),
                            coordinate_cases=43, total_cases=129),
        scalar_cases=[case(Q, R, epsilon) for Q, R, epsilon in coordinates],
        symbolic=symbolic_derivative(), scalar_controls=controls(),
        network=dict(vertices=VERTICES, edges=EDGES,
            boundary_sides=dict(horizon=False, radiation=True),
            all_vertex_cuts=[dict(side=side, crossing_edges=crossing(side)) for side in partitions()],
            all_separating_edge_subsets=deletion_family(),
            bipartite_coloring=[False, True, False],
            edge_roles=['horizon', 'radiation']),
        graph_cases=[cut_case(Q, R, epsilon) for Q, R, epsilon in coordinates],
        boundary_controls=boundary_controls())
