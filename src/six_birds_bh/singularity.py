"""Exact finite T9 projector, coherent-route and singular-limit models.

Classical description, coherent span and incoherent mixtures are distinct.
A zero product-limit vector is not a normalized quantum-state completion.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import json
from .crowding import produce as crowding_models

PROCESSES = ('smooth', 'plus', 'minus')
SCOPE = {'carrier': 'finite family of actual normalized source trajectories; resolution j uses native depth j+2', 'completion': 'reached product/coordinatewise limits in Nat->Real; not normalized quantum states or a CPTP completion', 'readout': 'actual finite normalized-density expectation of the same source-independent scaled diagonal population observable', 'probe_bound': 'observable weights diverge; no uniformly bounded observable or finite-shot exact discrimination claim', 'geometry': 'declared regular subcarrier only; no curvature or smooth-spacetime recognition claim', 'ladder': 'same a+/-delta*w normalized native routes; finite slices do not substitute for all-resolution Lean proof', 'repair': 'joint limit/target records preserve original target; squaring is a distinct lossy changed-target control'}

def need(ok, name):
    if not ok:
        raise ValueError(name)


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in zip(*b)] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def outer(v):
    return [[x*y for y in v] for x in v]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def dump(a):
    return [[str(x) for x in row] for row in a]


def projector(v):
    return scale(1/dot(v, v), outer(v))


def cell_trace(p, cells):
    return [sum(p[i][i] for i in cell) for cell in cells]


def actual_case(depth):
    k = 2**depth
    n = 2*k
    cells = [[2*r, 2*r+1] for r in range(k)]
    frame = [[F(int(i % 2 == c)) for c in range(2)] for i in range(n)]
    gram = mul(transpose(frame), frame)
    need(gram == [[k, 0], [0, k]], 'actual full raw-frame Gram, normalized by sqrt(K)')
    p = scale(F(1, k), mul(frame, transpose(frame)))
    need(p == transpose(p) and mul(p, p) == p, 'actual Hermitian idempotent projector')
    need(trace(p) == 2, 'actual dimension two from injective full raw frame')
    need(all(p[i][i] == F(1, k) for i in range(n)), 'uniform actual projector diagonal')
    cell_grams = [scale(F(1, k), mul(transpose([frame[i] for i in cell]),
                                      [frame[i] for i in cell])) for cell in cells]
    need(all(g == [[F(1, k), 0], [0, F(1, k)]] for g in cell_grams),
         'all actual normalized row-restriction Grams')
    # The Gram is scalar I: ALL complex coefficient directions have this
    # cell/full energy ratio; this is not a sampled state enumeration.
    eta = F(1, k)
    t = max(cell_trace(p, cells))
    cap = F(2, k)
    need(t == cap and eta <= t, 'trace/capacity and exact localization')
    need((cap < 1) == (k > 2), 'strict capacity gate, including equality')
    constant = [F(1) for _ in range(n)]
    uniform_line = projector(constant)
    need(max(cell_trace(uniform_line, cells)) == eta, 'rank-one exact eta=trace=capacity sharp control')
    return dict(depth=depth, sites=n, cells=cells, cell_size=2, raw_frame=dump(frame),
                raw_frame_gram=dump(gram), normalized_basis='raw_frame/sqrt(K)',
                projector=dump(p), projector_dimension=2, projector_diagonal=[str(p[i][i]) for i in range(n)],
                every_cell_gram=dump(cell_grams[0]), eta=str(eta),
                eta_is_all_complex_coefficient_supremum=True, eta_witness=list(map(str, constant)),
                cell_trace_values=list(map(str, cell_trace(p, cells))), T=str(t),
                diagonal_dispersion_squared='0', Cap_sym=str(cap), strict_capacity=cap < 1,
                rank_one_uniform_control=dict(projector=dump(uniform_line), eta=str(eta), T=str(eta), Cap_sym=str(eta)),
                no_fully_cell_localized_nonzero_vector=eta < 1)


def route_case(depth):
    k = 2**depth
    n = 2*k
    cells = [[2*r, 2*r+1] for r in range(k)]
    a = [F(1) for _ in range(n)]
    w = [F(1), F(-1)]+[F(0)]*(n-2)
    delta = F(1, k)
    plus = [x+delta*y for x, y in zip(a, w, strict=True)]
    minus = [x-delta*y for x, y in zip(a, w, strict=True)]
    need(dot(a, w) == 0 and dot(a, a) == n and dot(w, w) == 2, 'independent actual source vectors')
    pp, pm = projector(plus), projector(minus)
    union = add(projector(a), projector(w))
    mixture = scale(F(1, 2), add(pp, pm))
    route_frame = [[plus[i], minus[i]] for i in range(n)]
    route_gram = mul(transpose(route_frame), route_frame)
    determinant = route_gram[0][0]*route_gram[1][1]-route_gram[0][1]*route_gram[1][0]
    need(determinant == 16*k*delta**2 and determinant > 0, 'actual two-route independence, delta nonzero')
    inverse_gram = scale(1/determinant, [[route_gram[1][1], -route_gram[0][1]],
                                         [-route_gram[1][0], route_gram[0][0]]])
    actual_route_span = mul(mul(route_frame, inverse_gram), transpose(route_frame))
    need(actual_route_span == union, 'actual route-span projector from its full Gram inverse')
    need(union == transpose(union) and mul(union, union) == union and trace(union) == 2,
         'actual coherent route-span orthogonal projector')
    need([x-y for x, y in zip(plus, minus, strict=True)] == [2*delta*x for x in w],
         'actual coherent difference returns original needle')
    eta_route = (1+delta**2)/(k+delta**2)
    need(max(cell_trace(pp, cells)) == max(cell_trace(pm, cells)) == eta_route,
         'all actual one-dimensional route cell eigenvalues')
    mixture_cells = cell_trace(mixture, cells)
    need(mixture == transpose(mixture) and trace(mixture) == 1 and max(mixture_cells) == eta_route,
         'actual incoherent mixture has safe cell probabilities, not span localization')
    needle_probability = trace(mul(projector(w), mixture))
    need(needle_probability == delta**2/(k+delta**2), 'actual mixture gives small weight to needle direction')
    need(eta_route == F(k*k+1, k**3+1) and eta_route < 1, 'actual route eta formula and strict bound')
    qr = sum((pp[i][i]-F(1, n))**2 for i in range(n))
    q_formula = (delta**4*F(k-1, 2*k)+2*delta**2)/(k+delta**2)**2
    need(qr == q_formula and sum((pm[i][i]-F(1, n))**2 for i in range(n)) == qr,
         'actual route diagonal dispersion including cross terms')
    # Strict route Cap_sym < 1, checked without floating-point square roots.
    need(2*qr < (1-F(1, k))**2, 'strict actual route symmetry capacity')
    cap_bound = F(1, k)+F(3, k*k)
    need(2*qr <= F(9, k**4) and cap_bound <= F(7, 16) < 1 and cap_bound <= F(4, k),
         'actual capacity uniform upper bound pays strict gate and ladder limit')
    union_t = max(cell_trace(union, cells))
    union_q = sum((union[i][i]-F(2, n))**2 for i in range(n))
    need(union_t == 1+F(1, k) and union_q == F(k-1, 2*k), 'full-span trace and dispersion')
    need(sum(w[i]**2 for i in cells[0]) == dot(w, w), 'actual full-cell localization witness')
    difference = add(pp, scale(-1, pm))
    mismatch2 = trace(mul(transpose(difference), difference))
    need(mismatch2 == 8*delta**2*k/(k+delta**2)**2, 'actual projector mismatch tends to zero')
    lambda2 = 4*delta**2*k/(k+delta**2)**2
    need(difference == transpose(difference) and trace(difference) == 0,
         'actual Hermitian trace-zero projector mismatch')
    need(mul(mul(difference, difference), difference) == scale(lambda2, difference) and
         trace(mul(difference, difference)) == 2*lambda2 and lambda2 > 0,
         'actual spectral polynomial and multiplicities earn operator mismatch')
    # Union Cap>=T follows by exact squared comparison sqrt(1-1/K)>=1-1/K.
    need(1-F(1, k) >= (1-F(1, k))**2, 'union capacity >= full trace >=1')
    observable_scale = dot(plus, plus)/(4*delta)
    need(observable_scale*(pp[0][0]-pp[1][1]) == 1 and
         observable_scale*(pm[0][0]-pm[1][1]) == -1,
         'same actual density population-observable source return')
    return dict(depth=depth, sites=n, cells=cells, broad=list(map(str, a)), needle=list(map(str, w)), delta=str(delta),
                raw_plus=list(map(str, plus)), raw_minus=list(map(str, minus)),
                common_norm_squared=str(dot(plus, plus)),
                plus_projector=dump(pp), minus_projector=dump(pm), actual_span_projector=dump(union),
                actual_incoherent_mixture=dump(mixture), incoherent_mixture_trace='1',
                incoherent_mixture_cell_probabilities=list(map(str, mixture_cells)),
                incoherent_mixture_max_cell_probability=str(max(mixture_cells)),
                incoherent_mixture_probability_of_normalized_needle=str(needle_probability),
                coherent_span_projector_trace='2',
                mixture_probabilities_are_not_worst_direction_localization=True,
                actual_route_frame_gram=dump(route_gram), actual_route_gram_determinant=str(determinant),
                actual_route_frame_inverse_gram=dump(inverse_gram),
                actual_span_earned_from_route_frame=True,
                route_dimension=1, span_dimension=2,
                eta_route=str(eta_route), actual_route_dispersion_squared=str(qr),
                Cap_route_expression=f'{F(1,k)}+sqrt(2)*sqrt({qr})', route_capacity_strict=True,
                actual_Cap_route_upper_bound=str(cap_bound), strict_uniform_Cap_bound='7/16',
                vanishing_ladder_Cap_envelope=str(F(4, k)),
                eta_set_union=str(eta_route), eta_coherent_span='1',
                span_needle_witness=list(map(str, w)), span_T=str(union_t),
                span_dispersion_squared=str(union_q), Cap_span_expression=f'{F(2,k)}+sqrt({F(k-1,k)})',
                Cap_span_at_least_one=True, clipped_span_bound='1',
                projector_mismatch_squared=str(mismatch2),
                projector_mismatch_convention='Hilbert-Schmidt/Frobenius squared trace; NOT squared operator norm',
                projector_operator_norm_difference_squared=str(mismatch2/2),
                projector_difference=dump(difference),
                projector_difference_cubic='Delta^3=lambda2*Delta',
                projector_difference_lambda_squared=str(lambda2),
                projector_difference_trace='0',
                projector_difference_trace_square=str(2*lambda2),
                projector_difference_spectrum='sqrt(lambda2),-sqrt(lambda2),0^(N-2)',
                actual_population_observable_diagonal=[str(observable_scale), str(-observable_scale)]+['0']*(n-2),
                actual_population_expectations=['1', '-1'],
                population_operator_norm=str(observable_scale),
                population_probe_unbounded_on_ladder=True,
                coherent_combination_coefficients=[str(1/(2*delta)), str(-1/(2*delta))],
                route_selection_does_not_allow_these_coherent_combinations=True,
                unknown_quantum_state_description_or_free_postselection=False)


def coincident_route_control(depth):
    k = 2**depth
    n = 2*k
    a = [F(1) for _ in range(n)]
    p = projector(a)
    need(trace(p) == 1 and max(cell_trace(p, [[2*r, 2*r+1] for r in range(k)])) == F(1, k),
         'delta-zero actual span rank1 with flat localization')
    return dict(depth=depth, delta='0', routes_equal=True, actual_span_projector=dump(p),
                actual_span_dimension=1, actual_span_eta=str(F(1, k)),
                difference_is_zero=True, two_route_gram_determinant='0',
                rank2_span_or_division_by_delta_claim=False)


def coordinate_needle_control(depth):
    k = 2**depth
    n = 2*k
    cells = [[2*r, 2*r+1] for r in range(k)]
    vector = [F(1)]+[F(0)]*(n-1)
    p = projector(vector)
    q = sum((p[i][i]-F(1, n))**2 for i in range(n))
    need(mul(p, p) == p and p == transpose(p) and trace(p) == 1,
         'actual rank-one coordinate needle projector')
    need(q == 1-F(1, n) and max(cell_trace(p, cells)) == 1,
         'coordinate needle actual trace and dispersion')
    need(2*q >= (1-F(1, k))**2, 'finite coordinate capacity is at least1')
    return dict(depth=depth, sites=n, cells=cells, source_vector=list(map(str, vector)),
                raw_frame=[[str(v)] for v in vector], raw_frame_gram=[['1']],
                projector=dump(p), actual_dimension=1, eta='1', T='1',
                diagonal_dispersion_squared=str(q),
                Cap_sym_expression=f'{F(1,k)}+sqrt(2)*sqrt({q})',
                finite_capacity=True, strict_capacity_below_one=False,
                clipped_bound='1', actual_fully_localized_witness=True)


def build():
    return dict(schema='p43-t9-projector-cell-route-v1',
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                physical_coordinate_chart='(r,s) -> 2*r+s; K=2^depth contiguous cells of size2',
                safe_cases=[actual_case(j) for j in [0, 1, 2, 3, 4]],
                coherent_route_failure_cases=[route_case(j) for j in [2, 3, 4]],
                coincident_route_controls=[coincident_route_control(j) for j in [2, 3]],
                coordinate_needle_controls=[coordinate_needle_control(j) for j in [2, 3]],
                analytic_ladder=dict(K='2^j', ambient_sites='2*K',
                    balanced_eta='1/K', balanced_Cap='2/K ->0',
                    route_eta='(K^2+1)/(K^3+1) ->0', delta='1/K',
                    projector_mismatch_squared='8*delta^2*K/(K+delta^2)^2 ->0',
                    coherent_span_eta='1 at every depth',
                    coherent_span_Cap='2/K+sqrt(1-1/K) ->1, not0'),
                scope=dict(matrix_computations='exact Fraction',
                    all_complex_direction_readout='actual cell Gram identity; Lean bridge pending',
                    full_route_quantifier_theorem='pending general actual projector localization proof',
                    finite_capacity_alone_implies_AL=False, Cap_equals_one_implies_needle=False,
                    actual_unknown_quantum_route_combiner=False, physical_curvature_or_continuum=False,
                    F36='separate P43_T9_F36 packet', full_T9=False))


def q(x: F | int) -> str:
    return str(F(x))


def outer_density(raw: list[F]) -> tuple[F, list[list[str]]]:
    norm = sum((v*v for v in raw), F())
    return norm, [[q(x*y/norm) for y in raw] for x in raw]


def produce() -> dict:
    slices = []
    for j in range(4):
        depth = j+2
        k = 2**depth
        delta = F(1, k)
        norm_sq = 2*k+2*delta**2
        weight = norm_sq/(4*delta)
        sources = []
        for name in PROCESSES:
            if name == "smooth":
                raw = [F(int(n == 2)) for n in range(2*k)]
            else:
                sign = F(1 if name == "plus" else -1)
                patches = [[1+sign*delta*(1 if r == 0 and s == 0 else -1 if r == 0 else 0)
                            for s in range(2)] for r in range(k)]
                raw = [v for patch in patches for v in patch]
            norm, rho = outer_density(raw)
            populations = [F(rho[n][n]) for n in range(2*k)]
            observed = weight*(populations[0]-populations[1])
            masses = [populations[2*r]+populations[2*r+1] for r in range(k)]
            sources.append({"process": name, "raw": list(map(q, raw)), "norm_sq": q(norm),
                            "density": rho, "trace": q(sum(populations)),
                            "cell_masses": list(map(q, masses)), "localization_line": q(max(masses)),
                            "population_probe": q(observed),
                            "coordinate_square_upper_bound": q(1 if name == "smooth" else F(2, k))})
        slices.append({"resolution": j, "native_depth": depth, "cells": k, "sites": 2*k,
                       "delta": q(delta), "route_norm_sq": q(norm_sq),
                       "observable_diagonal": [q(weight), q(-weight)]+["0"]*(2*k-2),
                       "observable_weight": q(weight), "sources": sources})
    ell = [1, 0, 0]
    target = [F(), F(1), F(-1)]
    squared = [v*v for v in target]
    candidates = list(product(target, repeat=2))
    factors = [list(map(q, b)) for b in candidates if all(b[ell[i]] == target[i] for i in range(3))]
    square_factors = [list(map(q, b)) for b in product((F(), F(1)), repeat=2)
                      if all(b[ell[i]] == squared[i] for i in range(3))]
    return {"schema": "p43-t9-f36-exact-v1", "scope": SCOPE, "slices": slices,
            "limit": {"ell": ell, "chart": ["allzero-local-vector-data", "basis-e2"],
                      "surjective": True, "classical_embedding": [1], "p0": "plus",
                      "target": list(map(q, target)), "raw_obstruction_pairs": [[1, 2], [2, 1]],
                      "raw_factors": factors, "squared_signature": list(map(q, squared)),
                      "squared_factors": square_factors,
                      "raw_removable": False, "squared_removable": True,
                      "section_plus": [1, 0], "section_minus": [2, 0],
                      "joint_reached": [[ell[i], q(target[i])] for i in range(3)],
                      "target_catalog": ["0", "1", "-1"], "joint_catalog_product_size": 6,
                      "joint_ambient_carrier": "Bool x Real", "joint_missing_ambient_value": [1, "1"],
                      "joint_surjective_onto_ambient": False, "joint_surjective_onto_catalog_product": False,
                      "prelimit_route_norm_sq": "1", "completed_zero_vector_norm_sq": "0"}}


def build_models():
    return dict(schema='finite-singularity-models-v1',geometry=build(),completion=produce(),crowding=crowding_models(),
        scope=dict(finite_quantum_substrate=True,physical_curvature_map=False,
            normalized_quantum_state_completion=False,uniformly_bounded_probe=False,
            exact_finite_shot_signature_discrimination=False,full_T9=False,
            proof_claim='all-resolution and generic claims require separate audited Lean returns'))
