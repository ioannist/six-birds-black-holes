#!/usr/bin/env python3
"""Independent exact reconstruction of the finite anchored support fixture.

This is new checker construction, not a recovered P44 auditor. Gaussian
rational and elimination primitives come from the independent comparison
checker. No producer or symbolic package is imported. The actual Born laws,
support pushforwards, augmentation kernel, comparison complex and split-Bell
control are reconstructed here before comparing the complete closed payload.
"""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from hashlib import sha256

from check_cech_comparison_core import (
    ZERO, ONE, g, eye, scale, add, multiply, tensor, dagger, trace,
    rref, strict_equal, require,
)

ROOT = Path(__file__).resolve().parents[1]
PRODUCER = ROOT / 'src/six_birds_bh/cech_support.py'


def rational_rank(rows):
    return len(rref(rows)[1]) if rows else 0


def null_basis(rows, columns):
    if not rows:
        return [[F(i == j) for i in range(columns)] for j in range(columns)]
    reduced, pivots = rref(rows)
    answer = []
    for free in range(columns):
        if free not in pivots:
            value = [F(0)] * columns
            value[free] = F(1)
            for row, pivot in enumerate(pivots):
                value[pivot] = -reduced[row][free]
            answer.append(value)
    return answer


def matvec(matrix, vector):
    return [sum((x*y for x, y in zip(row, vector, strict=True)), F(0)) for row in matrix]


def rational_product(left, right):
    return [[sum((x*y for x, y in zip(row, column, strict=True)), F(0))
             for column in zip(*right)] for row in left]


def project_assignment(assignment, source, target):
    return tuple(assignment[source.index(index)] for index in target)


def born_law(density, effects):
    size = len(density)
    qubits = size.bit_length()-1
    require(2**qubits == size, 'independent Born dimension')
    result = {}
    for outcome in product((0, 1), repeat=qubits):
        effect = [[ONE]]
        for bit in outcome:
            effect = tensor(effect, effects[bit])
        value = trace(multiply(effect, density))
        require(value[1] == 0 and value[0] >= 0, 'actual nonnegative real Born mass')
        result[outcome] = value[0]
    require(sum(result.values()) == 1, 'actual Born normalization')
    return result


def encode(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(key): encode(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [encode(item) for item in value]
    return value


def encode_matrix(matrix):
    return [[{'re': str(value[0]), 'im': str(value[1])} for value in row] for row in matrix]


def expected_model():
    identity = eye(2)
    pauli_y = [[ZERO, g(0, -1)], [g(0, 1), ZERO]]
    effects = [scale(add(identity, scale(pauli_y, (-1)**bit)), F(1, 2))
               for bit in (0, 1)]
    for effect in effects:
        require(dagger(effect) == effect and multiply(effect, effect) == effect,
                'actual Hermitian Y projectors')
    require(add(*effects) == identity, 'actual complete Y instrument')
    vector = [1, 0, 0, 1]
    bell = [[g(F(vector[i]*vector[j], 2)) for j in range(4)] for i in range(4)]
    independent = scale(eye(4), F(1, 4))
    bell_law = born_law(bell, effects)
    independent_law = born_law(independent, effects)
    require(bell_law == {(0, 0): 0, (0, 1): F(1, 2), (1, 0): F(1, 2), (1, 1): 0},
            'actual Bell anti-support')
    require(all(value == F(1, 4) for value in independent_law.values()),
            'actual independent support')

    contexts = [(0, 1), (1, 2), (0, 2)]
    laws = [bell_law, bell_law, independent_law]
    pair_support = {context: sorted(outcome for outcome, mass in law.items() if mass > 0)
                    for context, law in zip(contexts, laws, strict=True)}
    regions = sorted({part for context in contexts for count in range(len(context)+1)
                      for part in combinations(context, count)}, key=lambda part: (len(part), part))
    support = {}
    for target in regions:
        images = [sorted({project_assignment(outcome, source, target)
                          for outcome in pair_support[source]})
                  for source in contexts if set(target) <= set(source)]
        require(all(image == images[0] for image in images), 'actual support charts agree')
        support[target] = images[0]

    def restriction(source, target):
        require(set(target) <= set(source), 'lawful support restriction')
        return [[F(project_assignment(outcome, source, target) == restricted)
                 for outcome in support[source]] for restricted in support[target]]

    for source in regions:
        identity_matrix = [[F(i == j) for j in range(len(support[source]))]
                           for i in range(len(support[source]))]
        require(restriction(source, source) == identity_matrix, 'support restriction identity')
        for target in regions:
            if set(target) <= set(source):
                for smaller in regions:
                    if set(smaller) <= set(target):
                        require(rational_product(restriction(target, smaller), restriction(source, target))
                                == restriction(source, smaller), 'support restriction composition')

    anchor = (0, 2)
    relative = {source: null_basis(restriction(source, tuple(i for i in source if i in anchor)),
                                   len(support[source])) for source in regions}
    require(relative[(1,)] == [[F(-1), F(1)]], 'B augmentation kernel, not ambient Q2')
    require(all(relative[context] == [] for context in contexts), 'actual relative vertex zeros')
    edges = [((1,), 0, 1), ((0,), 0, 2), ((2,), 1, 2)]
    offsets = [sum(len(support[previous]) for previous in contexts[:index])
               for index in range(3)]
    differential = []
    for overlap, left, right in edges:
        left_map = restriction(contexts[left], overlap)
        right_map = restriction(contexts[right], overlap)
        for first, second in zip(left_map, right_map, strict=True):
            row = [F(0)] * 8
            row[offsets[left]:offsets[left]+len(first)] = first
            row[offsets[right]:offsets[right]+len(second)] = [-entry for entry in second]
            differential.append(row)
    require(rational_rank(differential) == 5, 'actual absolute differential rank')
    forest_subsets = [(), (0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]
    forest_ranks = {str(forest): rational_rank([row for edge in forest
                                              for row in differential[2*edge:2*edge+2]])
                    for forest in forest_subsets}
    require(all(forest_ranks[str(forest)] == 2*len(forest) for forest in forest_subsets),
            'same absolute-presheaf forest ranks')
    lift = [F(outcome == (0, 1)) for context in contexts for outcome in support[context]]
    cocycle = matvec(differential, lift)
    require(cocycle == [-1, 1, 0, 0, 0, 0], 'actual anchor-relative cocycle')
    require(matvec(restriction((1,), ()), cocycle[:2]) == [0],
            'actual cocycle belongs to augmentation kernel')
    relative_c0 = sum(len(relative[context]) for context in contexts)
    relative_c1 = sum(len(relative[overlap]) for overlap, _, _ in edges)
    require(relative_c0 == 0 and relative_c1 == 1,
            'derived relative cochain dimensions')
    # A linear map from the computed zero-dimensional C0 has the actual
    # one-row, zero-column matrix. Its rank is zero, rather than an input.
    relative_delta = [[] for _ in range(relative_c1)]
    relative_rank = rational_rank(relative_delta)
    require(relative_rank == 0 and any(cocycle), 'actual nonzero relative class')
    anchor_controls = {}
    for a, r in product((0, 1), repeat=2):
        choices = [(a, 1-a), (1-r, r), (a, r)]
        coefficients = [F(outcome == choice) for context, choice in zip(contexts, choices, strict=True)
                        for outcome in support[context]]
        actual = matvec(differential, coefficients)
        require(any(actual) == (a != r), 'equal versus unequal anchor control')
        anchor_controls[str((a, r))] = actual
    relative_forest_h1 = {str(forest): int(0 in forest) for forest in forest_subsets}

    # Walsh coefficients solve the three pair-law equations with zero
    # unprescribed three-body coefficient. No positivity is inferred.
    signed = {outcome: F(1-(-1)**(outcome[0]+outcome[1])-(-1)**(outcome[1]+outcome[2]), 8)
              for outcome in product((0, 1), repeat=3)}
    for context, law in zip(contexts, laws, strict=True):
        marginal = {outcome: sum((mass for global_outcome, mass in signed.items()
                                 if project_assignment(global_outcome, (0, 1, 2), context) == outcome), F(0))
                    for outcome in law}
        require(marginal == law, 'actual signed global extension marginals')
    require(min(signed.values()) == F(-1, 8), 'global positivity is substantive')

    split_density = tensor(bell, bell)
    require(dagger(split_density) == split_density and
            multiply(dagger(split_density), split_density) == split_density and
            trace(split_density) == ONE, 'actual split-Bell positive Gram density')
    split_law = born_law(split_density, effects)
    for context, law in [((0, 1), bell_law), ((2, 3), bell_law), ((0, 3), independent_law)]:
        marginal = {outcome: sum((mass for global_outcome, mass in split_law.items()
                                 if project_assignment(global_outcome, (0, 1, 2, 3), context) == outcome), F(0))
                    for outcome in law}
        require(marginal == law, 'actual split-Bell pair laws')
    anchor_probability = sum((mass for outcome, mass in split_law.items()
                              if (outcome[0], outcome[3]) == (0, 1)), F(0))
    require(anchor_probability == F(1, 4), 'actual positive split anchor')
    conditional = {outcome: mass/anchor_probability for outcome, mass in split_law.items()
                   if (outcome[0], outcome[3]) == (0, 1)}
    require({outcome: mass for outcome, mass in conditional.items() if mass} == {(0, 1, 0, 1): F(1)},
            'actual conditioned split-Bell return')
    for a, b, r in product((0, 1), repeat=3):
        require(not (a == 0 and r == 1) or a == b or b == r,
                'global positive-anchor outcome violates a forbidden pair')

    result = dict(
        status='exact model PASS; formal/source bridge pending',
        source_sha256=sha256(PRODUCER.read_bytes()).hexdigest(),
        measurement='local Pauli Y, outcomes projector (I+(-1)^bit Y)/2',
        bell_Y=bell_law, independent_Y=independent_law, support_sections=support,
        relative_bases=relative, absolute_differential=differential,
        absolute_rank=rational_rank(differential), absolute_forest_ranks=forest_ranks,
        absolute_H1_dimension=6-rational_rank(differential), actual_lift=lift,
        actual_relative_cocycle=cocycle, relative_C0_dimension=relative_c0, relative_C1_dimension=relative_c1,
        relative_delta_rank=relative_rank, relative_H1_dimension=relative_c1-relative_rank,
        literal_F_empty_dimension=len(support[()]),
        relative_G_B_is_augmentation_kernel=True, relative_B_restrictions_surjective=False,
        same_presheaf_forest_controls_H1=relative_forest_h1, anchor_controls=anchor_controls,
        signed_absolute_joint_extension=signed, signed_extension_min=min(signed.values()),
        split_B_density=encode_matrix(split_density), split_B_joint_Y=split_law,
        split_B_anchor_probability=anchor_probability, split_B_positive_conditional_lift=conditional,
        scope=dict(nonzero_support_relative_H1=True, absolute_density_P42_refuted=False,
                   same_presheaf_all_forests_solve=False, split_B_is_changed_source_interface=True,
                   zero_relative_class_implies_quantum_extension=False,
                   original_shared_G_surjective_H5_hypothesis=False,
                   island_cogrowth_square_proved=False, full_T5_complete=False,
                   quantum_geometric_recognition=False))
    return encode(result)


def audit(payload):
    strict_equal(payload, expected_model())
    return dict(physical_pair_laws=3, support_regions=7, differential_rows=6,
                absolute_rank=5, relative_H1_dimension=1, anchor_controls=4,
                same_presheaf_relative_forests=7, split_Bell_Born_outcomes=16,
                split_Bell_positive_anchor_probability='1/4')
