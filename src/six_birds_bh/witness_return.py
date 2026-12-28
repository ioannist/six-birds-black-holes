"""Exact original P43 sources in the unitized quantum-observable completion.

Finite coefficients are rational complex pairs. Only the accepted pure-density
constructor is reused; no old model entrypoint runs. Infinite-state validity
and all-test convergence are separate Lean/mathematical results.
"""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import hashlib

from .singularity import outer_density

ROOT = Path(__file__).resolve().parents[2]


def c(x=0, y=0): return F(x), F(y)
def add(x, y): return x[0] + y[0], x[1] + y[1]
def mul(x, y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def conj(x): return x[0], -x[1]
def enc(x): return [str(a) for a in x]


def observables():
    def obs(name, scalar, entries):
        return dict(name=name, scalar=enc(scalar),
                    entries=[[i, j, enc(z)] for i, j, z in entries])
    return [obs('identity', c(1), []), obs('matrix00', c(), [(0, 0, c(1))]),
            obs('coherenceX', c(), [(0, 1, c(1)), (1, 0, c(1))]),
            obs('coherenceY', c(), [(0, 1, c(0, -1)), (1, 0, c(0, 1))]),
            obs('complex-shift', c(2, 1), [(3, 7, c(F(1, 2), F(1, 3))),
                                         (7, 3, c(F(1, 2), -F(1, 3)))]),
            obs('positive-gram', c(F(1, 3)), [(0, 0, c(1)), (1, 1, c(1)),
                                            (0, 1, c(0, 1)), (1, 0, c(0, -1))]),
            obs('fixed-distant-site', c(), [(100, 100, c(1))])]


def evaluate(rho, test):
    value = tuple(map(F, test['scalar']))
    for i, j, coefficient in test['entries']:
        if i < len(rho) and j < len(rho):
            value = add(value, mul(rho[j][i], tuple(map(F, coefficient))))
    return value


def cell_tests(tests):
    result = [dict(name=t['name'], block=[[t['scalar'], enc(c())], [enc(c()), t['scalar']]],
                   entries=t['entries']) for t in tests]
    for name, block in [('uniformX', [[c(),c(1)],[c(1),c()]]),
                        ('uniformY', [[c(),c(0,-1)],[c(0,1),c()]]),
                        ('uniformZ', [[c(1),c()],[c(),c(-1)]])]:
        result.append(dict(name=name, block=[[enc(z) for z in row] for row in block], entries=[]))
    return result


def cell_evaluate(rho, test):
    value = c()
    for cell in range(len(rho)//2):
        for s in range(2):
            for t in range(2):
                value = add(value,mul(rho[2*cell+t][2*cell+s],tuple(map(F,test['block'][s][t]))))
    for i,j,z in test['entries']:
        if max(i,j)<len(rho): value = add(value,mul(rho[j][i],tuple(map(F,z))))
    return value


def cell_limit(test):
    result = c()
    for row in test['block']:
        for z in row: result = add(result,tuple(F(v)/2 for v in z))
    return result


def build():
    tests = observables()
    full_tests = cell_tests(tests)
    stages = []
    for resolution in range(5):
        k = 2**(resolution + 2)
        delta = F(1, k)
        for branch in (False, True):
            sign = 1 if branch else -1
            raw = [1 + sign*delta*(int(i == 0)-int(i == 1)) for i in range(2*k)]
            norm, density = outer_density(raw)
            rho = [[c(F(x)) for x in row] for row in density]
            dispersion = sum((F(density[i][i])-F(1, 2*k))**2 for i in range(2*k))
            weight = norm/(4*delta)
            probe = weight*(F(density[0][0])-F(density[1][1]))
            returns = []
            for test in tests:
                value = evaluate(rho, test)
                coefficient_bill = 2*sum(abs(F(z[0]))+abs(F(z[1])) for _, _, z in test['entries'])
                returns.append(dict(value=enc(value), limit_value=test['scalar'],
                                    original_error_bound=str(coefficient_bill/k),
                                    coefficient_bill=str(coefficient_bill)))
            stages.append(dict(resolution=resolution, cells=k, branch=branch,
                               raw=[str(x) for x in raw], norm_squared=str(norm), density=density,
                               identity_trace='1', quantum_returns=returns,
                               capacity=dict(trace_term=str(F(1, k)), square_root_radicand=str(2*dispersion),
                                             upper_bound=str(F(1, k)+F(3, k*k)), limit='0'),
                               population_weight=str(weight), original_population_probe=str(probe),
                               witness=bool(probe == 1), epsilon_squared=str(F(1, k)),
                               sufficient_coverage_cells=max(16, max(ceil(F(x['coefficient_bill'])**2)
                                                                   for x in returns))))
            full_returns = []
            for test in full_tests:
                block = [[tuple(map(F,z)) for z in row] for row in test['block']]
                diagonal_difference = add(block[0][0],mul(c(-1),block[1][1]))
                offdiagonal_sum = add(block[0][1],block[1][0])
                bill = sum(abs(v) for v in diagonal_difference+offdiagonal_sum) + 2*sum(
                    abs(F(z[0]))+abs(F(z[1])) for _,_,z in test['entries'])
                full_returns.append(dict(value=enc(cell_evaluate(rho,test)),
                                         limit_value=enc(cell_limit(test)),coefficient_bill=str(bill),
                                         original_error_bound=str(bill/k)))
            stages[-1]['cell_quantum_returns'] = full_returns
            stages[-1]['internal_density'] = [[enc(sum_pair) for sum_pair in row] for row in
                [[c(sum(F(density[2*cell+s][2*cell+t]) for cell in range(k)))
                  for t in range(2)] for s in range(2)]]
            stages[-1]['cell_coverage_cells'] = max(16,max(ceil(F(v['coefficient_bill'])**2)
                                                         for v in full_returns))
    first = stages[1]
    rho = [[c(F(x)) for x in row] for row in first['density']]
    phase = [c(0, 1) if i == 1 else c(1) for i in range(len(rho))]
    changed = [[mul(mul(phase[i], rho[i][j]), conj(phase[j]))
                for j in range(len(rho))] for i in range(len(rho))]
    phase_control = dict(resolution=0, branch=True,
                         diagonal_unchanged=all(changed[i][i] == rho[i][i] for i in range(len(rho))),
                         before=[enc(evaluate(rho, t)) for t in tests],
                         after=[enc(evaluate(changed, t)) for t in tests])
    parent = ROOT/'certificates/singularity_v1/models.json'
    return dict(schema='normalized-cell-quantum-witness-return-v2',
                scope=dict(original_P43_sources=True, all_test_limit_requires_separate_proof=True,
                           tested_observables=len(tests), algebraic_positive_unital_completion=True,
                           uniform_internal_qubit_tests=True,internal_limit='pure-plus-qubit',
                           normal_density_completion=False, normalized_zero_vector=False,
                           analytic_sign_from_quantum_state=False, physical_curvature=False,
                           uniformly_bounded_population_probe=False, old_model_entrypoints_run=False),
                parent_certificate=str(parent.relative_to(ROOT)),
                parent_sha256=hashlib.sha256(parent.read_bytes()).hexdigest(),
                observables=tests,cell_observables=full_tests,stages=stages,phase_control=phase_control,
                limit_pool=[dict(witness=b, capacity='0', analytic=str(1 if b else -1),
                                 quantum=[t['scalar'] for t in tests],
                                 cell_quantum=[enc(cell_limit(t)) for t in full_tests]) for b in (False, True)],
                normalization_control=dict(raw_zero_identity='0', boundary_identity='1',
                                           finite_projection_values=['0']*4, projection_ranks=[1, 2, 8, 64]),
                positivity_control=dict(scalar='-1', finite_repair_rank=8,
                                        finite_window_basis_value='1', outside_basis_value='-1',
                                        boundary_value='-1', globally_positive=False))
