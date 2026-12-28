#!/usr/bin/env python3
"""Independent stdlib exact audit of the P47 signed-observable prototype.

No producer/Sympy imports. Gaussian rationals reconstruct every operator entry;
ordinary rational row reduction computes the comparison ranks and forest lifts.
This finite audit does not replace the all-Q or quantum-source Lean theorems.
"""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MODELS = ROOT / 'certificates/cech_v1/models.json'
DEFAULT_OUTPUT = None
ZERO = (F(0), F(0))
ONE = (F(1), F(0))


class AuditFailure(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise AuditFailure(message)


def g(real=0, imag=0):
    return (F(real), F(imag))


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def times(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def conjugate(a):
    return (a[0], -a[1])


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def scale(a, q):
    return [[times(g(q), x) for x in row] for row in a]


def add(a, b):
    return [[plus(x, y) for x, y in zip(row, other)] for row, other in zip(a, b)]


def sub(a, b):
    return add(a, scale(b, -1))


def multiply(a, b):
    require(len(a[0]) == len(b), 'internal matrix dimensions')
    return [[sum_gaussian(times(a[i][k], b[k][j]) for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def sum_gaussian(values):
    result = ZERO
    for x in values:
        result = plus(result, x)
    return result


def tensor(a, b):
    return [[times(a[i][j], b[k][l])
             for j in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def dagger(a):
    return [[conjugate(a[i][j]) for i in range(len(a))] for j in range(len(a[0]))]


def trace(a):
    return sum_gaussian(a[i][i] for i in range(len(a)))


def encoded_scalar(x):
    return [str(x[0]), str(x[1])]


def encoded_matrix(a):
    return [[encoded_scalar(x) for x in row] for row in a]


def encoded_vector(xs):
    return [str(F(x)) for x in xs]


def real_matrix(a):
    return [[g(x) for x in row] for row in a]


def rref(a):
    """Independent exact row reduction; returns pivots as well as the matrix."""
    a = [[F(x) for x in row] for row in a]
    pivots = []
    row = 0
    for column in range(len(a[0])):
        candidate = next((r for r in range(row, len(a)) if a[r][column]), None)
        if candidate is None:
            continue
        a[row], a[candidate] = a[candidate], a[row]
        divisor = a[row][column]
        a[row] = [x/divisor for x in a[row]]
        for r in range(len(a)):
            if r != row:
                coefficient = a[r][column]
                a[r] = [x-coefficient*y for x, y in zip(a[r], a[row])]
        pivots.append(column)
        row += 1
        if row == len(a):
            break
    return a, pivots


def rank(a):
    return len(rref(a)[1])


def solve_unique(a, b):
    require(len(a) == len(a[0]) == len(b), 'internal square system')
    reduced, pivots = rref([list(row)+[rhs] for row, rhs in zip(a, b)])
    require(pivots == list(range(len(b))), 'internal unique-lift system')
    return [row[-1] for row in reduced]


def apply_matrix(a, v):
    return [sum(F(x)*F(y) for x, y in zip(row, v)) for row in a]


def strict_equal(actual, expected, path='payload'):
    """Closed schemas at EVERY record, exact primitive types and canonical text.

    In particular Python's True==1 shortcut and unsupported science fields
    cannot pass. Comparing every scalar also rejects changed off-diagonals.
    """
    require(type(actual) is type(expected), f'{path}: primitive/container type')
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), f'{path}: closed record keys')
        for key in expected:
            strict_equal(actual[key], expected[key], f'{path}.{key}')
    elif isinstance(expected, list):
        require(len(actual) == len(expected), f'{path}: list length')
        for index, (a, e) in enumerate(zip(actual, expected)):
            strict_equal(a, e, f'{path}[{index}]')
    else:
        require(actual == expected, f'{path}: expected {expected!r}, got {actual!r}')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected_model():
    # Fixed Pauli Y, with 0 the +1 outcome and 1 the -1 outcome. No fitted shift.
    identity = eye(2)
    y = [[ZERO, g(0, -1)], [g(0, 1), ZERO]]
    effects = [scale(add(identity, scale(y, (-1)**bit)), F(1, 2)) for bit in range(2)]
    number = effects[1]
    for effect in effects:
        require(dagger(effect) == effect, 'independent Y Hermitian identity')
        require(multiply(effect, effect) == effect, 'independent Y projector identity')
    require(add(*effects) == identity, 'independent Y completeness')
    require(multiply(*effects) == scale(identity, 0), 'independent Y orthogonality')
    # Actual Phi+ density, from outer product of (1,0,0,1), divided by two.
    bell_bits = [1, 0, 0, 1]
    bell = [[g(F(bell_bits[i]*bell_bits[j], 2)) for j in range(4)] for i in range(4)]
    independent = scale(eye(4), F(1, 4))
    require(multiply(bell, bell) == bell and trace(bell) == ONE, 'independent Bell density')
    numbers = [tensor(number, tensor(identity, identity)),
               tensor(identity, tensor(number, identity)),
               tensor(identity, tensor(identity, number))]
    comparisons = [add(numbers[0], numbers[1]), add(numbers[1], numbers[2]), sub(numbers[0], numbers[2])]
    residual = sub(sub(comparisons[0], comparisons[1]), comparisons[2])
    require(residual == scale(eye(8), 0), 'universal comparison operator identity')
    pair_sum = add(tensor(number, identity), tensor(identity, number))
    pair_difference = sub(tensor(number, identity), tensor(identity, number))
    require(multiply(pair_sum, bell) == bell, 'actual Bell deterministic number sum')
    require(trace(multiply(pair_sum, bell)) == ONE, 'actual Bell mean one')
    unconditional = trace(multiply(pair_difference, independent))
    require(unconditional == ZERO, 'actual independent unconditional contrast zero')
    bell_probs = [[trace(multiply(tensor(effects[a], effects[b]), bell)) for b in range(2)] for a in range(2)]
    require(bell_probs == [[ZERO, g(F(1, 2))], [g(F(1, 2)), ZERO]], 'actual anti-supports')

    # SAME restrictions derived from the explicit vertex and edge gauges.
    # Restriction g_edge/g_vertex, followed by oriented endpoint difference.
    vertices_gauge = [1, -1, 1]
    edges_gauge = [1, -1, 1]
    incidence = [(0, 1), (1, 2), (0, 2)]
    signs = [[edges_gauge[e] // vertices_gauge[v] for v in pair] for e, pair in enumerate(incidence)]
    require(all(s*s == 1 for pair in signs for s in pair), 'six invertible endpoint maps')
    delta = [[0]*3 for _ in range(3)]
    for edge, (left, right) in enumerate(incidence):
        delta[edge][left] = signs[edge][0]
        delta[edge][right] = -signs[edge][1]
    cycle = [1, -1, -1]
    require(all(sum(cycle[i]*delta[i][j] for i in range(3)) == 0 for j in range(3)), 'cycle kills delta')
    delta_rank = rank(delta)
    require(delta_rank == 2, 'actual comparison rank')
    require(apply_matrix(delta, [1, -1, 1]) == [0, 0, 0], 'actual one-dimensional kernel')
    require(rank([cycle]) == 1 and 3-delta_rank == 1, 'actual H1 dimension')
    physical_datum = [F(1), F(1), F(-1)]
    physical_cycle = sum(x*y for x, y in zip(cycle, physical_datum))
    require(rank([row+[physical_datum[i]] for i, row in enumerate(delta)]) == 3,
            'physical datum not in comparison image')

    anchors = []
    for a, r in product(range(2), repeat=2):
        probability = trace(multiply(tensor(effects[a], effects[r]), independent))
        require(probability == g(F(1, 4)), 'actual positive AR event')
        datum = [F(1), F(1), F(a-r)]
        obstruction = sum(x*y for x, y in zip(cycle, datum))
        allowed = [b for b in range(2) if bell_probs[a][b][0] > 0 and bell_probs[b][r][0] > 0]
        lift = [F(a), F(allowed[0]), F(r)] if allowed else None
        if lift is not None:
            require(apply_matrix(delta, lift) == datum and obstruction == 0, 'actual anchor solving bit cochain')
        else:
            require(obstruction != 0, 'actual anchor obstruction')
        anchors.append({'anchor': [a, r], 'probability': encoded_scalar(probability),
                        'contrast': str(F(a-r)), 'datum': encoded_vector(datum), 'cycle': str(obstruction),
                        'nonzero_class': obstruction != 0, 'allowed_global_middle_bits': allowed,
                        'compatible_rational_lift': None if lift is None else encoded_vector(lift)})
    require(anchors[1]['datum'] == encoded_vector(physical_datum), 'fixed AR01 event supplies physical datum')
    mean_datum = [sum(F(1, 4)*F(row['datum'][k]) for row in anchors) for k in range(3)]
    mean_lift = [F(1, 2)]*3
    require(apply_matrix(delta, mean_lift) == mean_datum, 'mean datum is exact, unlike AR01 datum')

    forests = []
    for datum in product((-1, 0, 1), repeat=3):
        for omitted in range(3):
            kept = [edge for edge in range(3) if edge != omitted]
            # Solve the actual same-map two-equation system, fixing one free
            # variable to zero. No producer's explicit lift formulas are used.
            fixed_variable = 2 if omitted == 0 else 0
            free_row = [int(i == fixed_variable) for i in range(3)]
            require(rank([delta[edge] for edge in kept]) == 2, 'same-map forest rank')
            lift = solve_unique([delta[edge] for edge in kept]+[free_row], [datum[edge] for edge in kept]+[0])
            actual = apply_matrix(delta, lift)
            require(all(actual[edge] == datum[edge] for edge in kept), 'same-map forest solve')
            forests.append({'datum': encoded_vector(datum), 'omitted_edge': omitted,
                            'lift': encoded_vector(lift), 'actual': encoded_vector(actual)})
    outcomes = []
    for bits in product(range(2), repeat=3):
        comparison = apply_matrix(delta, bits)
        value = sum(x*y for x, y in zip(cycle, comparison))
        require(value == 0, 'every actual global bit comparison is exact')
        supports = bell_probs[bits[0]][bits[1]][0] > 0 and bell_probs[bits[1]][bits[2]][0] > 0
        outcomes.append({'bits': list(bits), 'comparison': encoded_vector(comparison),
                         'cycle': str(value), 'both_Bell_anti_supports': supports})
    require(not any(row['both_Bell_anti_supports'] and row['bits'][0:3:2] == [0, 1]
                    for row in outcomes), 'positive AR01 cannot meet both Bell supports')
    covers = [{0, 2}, {0, 1}, {1, 2}]
    sources = ['src/six_birds_bh/cech_comparison.py',
               'lean/SixBirdsBH/Access/Cech/Comparison.lean', 'lean/SixBirdsBH/Access/Cech/Support/Quantum.lean']
    return {'schema': 'signed-affine-Y-comparison-v1',
            'physical': {'number_effect': encoded_matrix(number),
                         'local_Y_effects': [encoded_matrix(x) for x in effects],
                         'bell_density': encoded_matrix(bell), 'independent_density': encoded_matrix(independent),
                         'number_operators': [encoded_matrix(x) for x in numbers],
                         'comparison_operators': [encoded_matrix(x) for x in comparisons],
                         'universal_operator_residual': encoded_matrix(residual), 'bell_pair_sum': encoded_matrix(pair_sum),
                         'bell_eigen_residual': encoded_matrix(sub(multiply(pair_sum, bell), bell)),
                         'independent_unconditional_contrast': encoded_scalar(unconditional),
                         'bell_Y_probabilities': [[encoded_scalar(x) for x in row] for row in bell_probs]},
            'signed_complex': {'delta': encoded_matrix(real_matrix(delta)), 'cycle_row': encoded_matrix(real_matrix([cycle])),
                               'rank': delta_rank, 'h1_dimension': 3-delta_rank,
                               'physical_positive_AR01_datum': encoded_vector(physical_datum), 'physical_cycle': str(physical_cycle),
                               'endpoint_signs': signs, 'all_endpoint_maps_invertible': all(s*s == 1 for pair in signs for s in pair),
                               'cover': [sorted(x) for x in covers],
                               'intersections': [sorted(covers[i] & covers[j]) for i, j in [(0, 1), (1, 2), (0, 2)]],
                               'triple_intersection': sorted(set.intersection(*covers)),
                               'unconditional_mean_datum': encoded_vector(mean_datum), 'unconditional_mean_lift': encoded_vector(mean_lift)},
            'anchors': anchors, 'forest_checks': forests, 'global_outcome_controls': outcomes,
            'scope': {'field': 'rational', 'actual_Bell_Y_supports': True,
                      'datum_uses_positive_AR01_event': True, 'datum_is_unconditional_AR_mean': False,
                      'affine_comparison_local_system': True, 'literal_density_marginal_presheaf': False,
                      'same_restriction_linear_forest_solvability': True, 'forest_PSD_gluing': False,
                      'vanishing_class_sufficient_for_quantum_extension': False, 'original_H5_complete': False,
                      'island_growth_or_Page_identification': False, 'full_T5': False, 'independently_checked': False},
            'source_sha256': {name: sha(ROOT/name) for name in sources}}


def audit(payload):
    expected = expected_model()
    strict_equal(payload, expected)
    return {'operator_and_probability_gaussian_entries': 529, 'signed_matrix_gaussian_entries': 12,
            'actual_endpoint_inverse_coefficient_identities': 6, 'positive_anchor_controls': len(expected['anchors']),
            'same_restriction_forest_witnesses': len(expected['forest_checks']),
            'global_bit_controls': len(expected['global_outcome_controls']),
            'independent_rank': expected['signed_complex']['rank'], 'independent_h1_dimension': expected['signed_complex']['h1_dimension']}


def mutation_checks(payload):
    mutations = []
    def add_case(name, change):
        mutant = deepcopy(payload)
        change(mutant)
        try:
            audit(mutant)
        except AuditFailure as failure:
            mutations.append({'name': name, 'rejected': True, 'reason': str(failure)})
        else:
            raise AuditFailure(f'mutation unexpectedly accepted: {name}')
    add_case('replace_positive_event_datum_by_unconditional_mean',
             lambda p: p['signed_complex'].update(physical_positive_AR01_datum=['1', '1', '0'], physical_cycle='0'))
    add_case('replace_unconditional_mean_by_positive_event',
             lambda p: p['physical'].__setitem__('independent_unconditional_contrast', ['-1', '0']))
    def shift_number(p):
        # Preserve Hermiticity and the universal comparison identity under a
        # common affine shift; still wrong for the declared fixed Pauli effect.
        def shifted(encoded, q):
            a = [[(F(z[0]), F(z[1])) for z in row] for row in encoded]
            return encoded_matrix(add(a, scale(eye(len(a)), q)))
        p['physical']['number_effect'] = shifted(p['physical']['number_effect'], F(1, 3))
        p['physical']['number_operators'] = [shifted(a, F(1, 3)) for a in p['physical']['number_operators']]
        p['physical']['comparison_operators'] = [shifted(a, F(2, 3) if i < 2 else 0)
                                                  for i, a in enumerate(p['physical']['comparison_operators'])]
        p['physical']['bell_pair_sum'] = shifted(p['physical']['bell_pair_sum'], F(2, 3))
    add_case('inject_common_number_shift_preserving_operator_cycle', shift_number)
    def wrong_sign(p):
        p['signed_complex']['endpoint_signs'][1][1] = 1
        p['signed_complex']['delta'][1][2] = ['-1', '0']
    add_case('change_actual_BR_endpoint_sign_and_delta', wrong_sign)
    add_case('change_only_comparison_offdiagonal',
             lambda p: p['physical']['comparison_operators'][0][0].__setitem__(1, ['0', '1/4']))
    add_case('change_Bell_coherent_offdiagonal',
             lambda p: p['physical']['bell_density'][0].__setitem__(3, ['-1/2', '0']))
    add_case('false_zero_universal_operator_residual',
             lambda p: p['physical']['universal_operator_residual'][2].__setitem__(7, ['1', '0']))
    add_case('replace_Bell_anti_support_by_correlation',
             lambda p: p['physical']['bell_Y_probabilities'][0].__setitem__(0, ['1/2', '0']))
    add_case('wrong_positive_anchor_probability', lambda p: p['anchors'][1].__setitem__('probability', ['1/2', '0']))
    add_case('erase_positive_event_obstruction', lambda p: p['anchors'][1].__setitem__('nonzero_class', False))
    add_case('invent_global_middle_bit_for_AR01', lambda p: p['anchors'][1].__setitem__('allowed_global_middle_bits', [0]))
    add_case('declare_omitted_forest_edge_matched_when_it_is_not',
             lambda p: p['forest_checks'][0]['actual'].__setitem__(0, '-1'))
    add_case('corrupt_actual_forest_lift', lambda p: p['forest_checks'][40]['lift'].__setitem__(0, '7'))
    add_case('duplicate_forest_without_covering_all_81', lambda p: p['forest_checks'].__setitem__(1, deepcopy(p['forest_checks'][0])))
    add_case('wrong_H1_dimension', lambda p: p['signed_complex'].__setitem__('h1_dimension', 0))
    add_case('false_global_support_claim', lambda p: p['global_outcome_controls'][1].__setitem__('both_Bell_anti_supports', True))
    add_case('unsupported_quantum_extension_converse',
             lambda p: p['scope'].__setitem__('vanishing_class_sufficient_for_quantum_extension', True))
    add_case('unsupported_forest_PSD_claim', lambda p: p['scope'].__setitem__('forest_PSD_gluing', True))
    add_case('extra_top_level_full_T5_verification_claim', lambda p: p.__setitem__('full_T5_verified', True))
    add_case('extra_nested_physical_claim', lambda p: p['physical'].__setitem__('physical_gravity_verified', True))
    add_case('extra_anchor_semantics_claim', lambda p: p['anchors'][0].__setitem__('quantum_extension_exists', True))
    add_case('extra_forest_semantics_claim', lambda p: p['forest_checks'][0].__setitem__('PSD_gluing', True))
    add_case('extra_global_semantics_claim', lambda p: p['global_outcome_controls'][0].__setitem__('physical_global', True))
    add_case('rational_value_replaced_by_float', lambda p: p['physical']['number_effect'][0][0].__setitem__(0, 0.5))
    add_case('Boolean_instead_of_integer_rank', lambda p: p['signed_complex'].__setitem__('rank', True))
    add_case('false_source_binding', lambda p: p['source_sha256'].__setitem__('lean/SixBirdsBH/Access/Cech/Comparison.lean', '0'*64))
    return mutations


# CLI, outer schemas and source manifests are checked by the bundle wrapper.
