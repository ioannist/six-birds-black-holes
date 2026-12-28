#!/usr/bin/env python3
"""Independent exact replay for the frozen finite P5 paired controls.

The raw entry point consumes literal physical inputs only.  It imports neither
the new physics producer nor its information/classifier consumers.  Elementary
placed-gate matrices come from the older independent entrywise checker.
Source states are prepared from explicit basis vectors.  Their time evolution
uses direct pinching/reset entry formulas, separately from the all-input Kraus
path reconstruction checked against the serialized raw operators.  No branch
is removed when it has zero weight or a zero operator.

Root owns all execution. Public bounded entries are check_raw and
check_processed_case. The CLI verifies the immutable physical contract,
execution Source freeze and manifest joins before validating any model cell.
"""
import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

import sympy as sp

from check_multiwire_program_models import gate_matrix

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = 'experiments/kill_tests/P5_KILL_INPUTS_AND_EXPECTATIONS_v02.json'
CONTRACT_SHA256 = 'ca85f8e00e9639d42776bcd3faf2a1ab2cec9404ff02aee33b89b67852eecb89'
FREEZE = 'experiments/kill_tests/P5_KILL_EXECUTION_FREEZE_v01.json'
MODEL = 'certificates/kill_tests_v1/models.json'
SCOPE = ('Frozen finite five-family paired controls; actual physical densities, '
         'supported laws, three access budgets and native zero-grade statuses; '
         'no held-out, Haar/design, large-system or gravitational claim')
CRITERIA = ('descriptive', 'operational_classical', 'operational_coherent')
BELL = sp.Matrix([[1, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]]) / 2


def require(value, message):
    if not value:
        raise ValueError(message)


def clean(matrix):
    return matrix.applyfunc(lambda z: sp.expand(sp.simplify(z)))


def same(actual, expected, where):
    """Typed equality also separates bool from int in finite inventories."""
    require(type(actual) is type(expected), where + ': type')
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), where + ': keys')
        for key in expected:
            same(actual[key], expected[key], where + '/' + key)
    elif isinstance(expected, list):
        require(len(actual) == len(expected), where + ': length')
        for left, right in zip(actual, expected, strict=True):
            same(left, right, where)
    else:
        require(actual == expected, where)


def rational(text):
    require(type(text) is str, 'rational text, not floating approximation')
    q = Fraction(text)
    require(str(q) == text, 'canonical exact rational')
    return sp.Rational(q.numerator, q.denominator)


def scalar(raw):
    require(type(raw) is list and len(raw) == 4,
            'four Q(sqrt(2),i) coefficient slots, including zeros')
    a, b, c, d = [rational(q) for q in raw]
    return a + b * sp.sqrt(2) + sp.I * (c + d * sp.sqrt(2))


def exact_matrix(raw, expected, where):
    require(type(raw) is list and len(raw) == expected.rows, where + ': rows')
    require(all(type(row) is list and len(row) == expected.cols for row in raw),
            where + ': columns')
    actual = sp.Matrix([[scalar(value) for value in row] for row in raw])
    require(clean(actual - expected) == sp.zeros(expected.rows, expected.cols), where)


def decoded_matrix(raw):
    require(type(raw) is list and raw and type(raw[0]) is list and raw[0], 'nonempty matrix')
    require(all(type(row) is list and len(row) == len(raw[0]) for row in raw), 'rectangular matrix')
    return sp.Matrix([[scalar(z) for z in row] for row in raw])


def encoded_scalar(z):
    z = sp.expand(sp.simplify(z))
    real, imag = sp.expand(sp.re(z)), sp.expand(sp.im(z))
    coefficients = [real.coeff(sp.sqrt(2), 0), real.coeff(sp.sqrt(2)),
                    imag.coeff(sp.sqrt(2), 0), imag.coeff(sp.sqrt(2))]
    require(all(c.is_Rational is True for c in coefficients), 'exact coefficient field')
    require(sp.simplify(z - (coefficients[0] + coefficients[1] * sp.sqrt(2) +
                            sp.I * (coefficients[2] + coefficients[3] * sp.sqrt(2)))) == 0,
            'complete exact complex coefficient expansion')
    return [str(c) for c in coefficients]


def encoded_matrix(matrix):
    return [[encoded_scalar(matrix[i, j]) for j in range(matrix.cols)] for i in range(matrix.rows)]


def first_difference(actual, target):
    for i in range(actual.rows):
        for j in range(actual.cols):
            if sp.simplify(actual[i, j] - target[i, j]) != 0:
                return dict(row=i, column=j, actual=encoded_scalar(actual[i, j]),
                            expected=encoded_scalar(target[i, j]))
    return None


def literal_word(n, word, allowed):
    require(type(word) is list, 'literal chronological word')
    matrices = []
    for item in word:
        require(type(item) is dict and set(item) == {'name', 'wires'}, 'closed gate schema')
        require(type(item['name']) is str and type(item['wires']) is list and
                all(type(q) is int and q in allowed for q in item['wires']),
                'declared allowed physical support')
        operator = gate_matrix(n, item)
        require(clean(operator.conjugate().T * operator) == sp.eye(1 << n),
                'actual complete elementary unitary')
        matrices.append(operator)
    return matrices


def trace_wires(density, wires, total):
    """Accumulate full entries whose discarded physical bitstrings match.

    The FIRST kept wire is the least significant kept bit.  In particular an
    emission order [2,0,1] is not replaced by the sorted physical access chart.
    """
    require(len(set(wires)) == len(wires) and all(0 <= q < total for q in wires),
            'distinct selected coordinates')
    mask = sum(1 << q for q in wires)
    result = sp.zeros(1 << len(wires))
    for i in range(1 << total):
        a = sum(((i >> wire) & 1) << j for j, wire in enumerate(wires))
        for j in range(1 << total):
            if (i & ~mask) == (j & ~mask):
                b = sum(((j >> wire) & 1) << k for k, wire in enumerate(wires))
                result[a, b] += density[i, j]
    return clean(result)


def actual_inputs(spec):
    n, k = spec['n'], spec['k']
    catalogue = spec['formation_catalog']
    require(type(catalogue) is list and catalogue, 'actual finite formation law')
    require(all(type(entry) is dict and set(entry) == {'label', 'weight', 'preparation'}
                for entry in catalogue), 'closed preparation schema')
    labels = [entry['label'] for entry in catalogue]
    require(all(type(label) is str for label in labels) and len(set(labels)) == len(labels),
            'distinct declared formation labels')
    weights = [rational(entry['weight']) for entry in catalogue]
    diary = [rational(weight) for weight in spec['diary_law']]
    require(len(diary) == 2 and all(q >= 0 for q in weights + diary) and
            sum(weights) == sum(diary) == 1, 'separate normalized nonnegative priors')
    size = 1 << n
    sources, mean, referenced = [], sp.zeros(1 << k), sp.zeros(2 * size)
    for entry, weight in zip(catalogue, weights, strict=True):
        vector = sp.zeros(size, 1)
        vector[0] = 1
        for operator in literal_word(n, entry['preparation'], {1} if k else set()):
            vector = clean(operator * vector)
        require(clean(vector.conjugate().T * vector) == sp.ones(1, 1), 'actual prepared ket norm')
        prepared = clean(vector * vector.conjugate().T)
        mean += weight * trace_wires(prepared, [1] if k else [], n)
        # Explicit Bell source: Ref is the MOST significant bit; the diary
        # input bit is0.  This does not reuse the producer's flip/lift helper.
        bell = sp.zeros(2 * size, 1)
        for physical in range(size):
            require(vector[physical] == 0 or not (physical & 1),
                    'formation preparation leaves the diary initially zero')
            bell[physical] += vector[physical] / sp.sqrt(2)
            bell[size + (physical ^ 1)] += vector[physical] / sp.sqrt(2)
        referenced += weight * bell * bell.conjugate().T
        for d in range(2):
            ket = sp.Matrix(size, 1, lambda i, _: vector[i ^ d])
            sources.append((d, entry['label'], diary[d] * weight,
                            clean(ket * ket.conjugate().T)))
    # Raw declaration orders diary first, then the literal formation catalogue.
    sources.sort(key=lambda entry: entry[0])
    mean, referenced = clean(mean), clean(referenced)
    require(mean == sp.eye(1 << k) / (1 << k),
            'computed physical formation mean is actually maximally mixed')
    require(sp.trace(referenced) == 1 and
            trace_wires(referenced, [n], n + 1) == sp.eye(2) / 2,
            'actual Bell-reference source, inaccessible Ref MSB')
    return mean, sources, referenced


def pinched(density, wire):
    """Sum BOTH private projector branches; never condition on their values."""
    return sp.Matrix(density.rows, density.cols,
                     lambda i, j: density[i, j] if ((i >> wire) & 1) == ((j >> wire) & 1) else 0)


def replaced(density, wire):
    """Direct trace-and-prepare, independent of combined reset operators."""
    mask = 1 << wire
    return clean(sp.Matrix(density.rows, density.cols, lambda i, j:
        (density[i & ~mask, j & ~mask] + density[i | mask, j | mask]) / 2
        if ((i ^ j) & mask) == 0 else 0))


def advance_density(density, total, n, word_matrices, noise, emitted, first):
    state = density
    if first and noise == 'Z_dephase_diary_before_first_emission':
        state = pinched(state, 0)
    if first:
        for operator in word_matrices:
            if total == n:
                lifted = operator
            else:
                # Explicit block-diagonal reference identity lift.
                lifted = sp.diag(operator, operator)
            state = clean(lifted * state * lifted.conjugate().T)
    if noise == 'reset_emitted_to_I2_after_step_gate_before_emission':
        state = replaced(state, emitted)
    return clean(state)


def channel_paths(n, word_matrices, noise, order, time):
    """Rebuild every labelled all-input Kraus path from scratch at each clock."""
    size = 1 << n
    if time == 0:
        return [sp.eye(size)]
    prefix = sp.eye(size)
    for gate in word_matrices:
        prefix = clean(gate * prefix)
    prelabels = range(2) if noise == 'Z_dephase_diary_before_first_emission' else [None]
    reset = noise == 'reset_emitted_to_I2_after_step_gate_before_emission'
    # Each reset label is(new,old); old-time labels are outermost.  All
    # 4^time paths survive, including any path with identically zero matrix.
    path_labels = list(product(range(4), repeat=time)) if reset else [()]
    operators = []
    for pre in prelabels:
        preoperator = (sp.diag(*(int((j & 1) == pre) for j in range(size)))
                       if pre is not None else sp.eye(size))
        for path in path_labels:
            operator = prefix * preoperator
            for emitted, label in zip(order[:time], path, strict=True) if reset else []:
                new, old = divmod(label, 2)
                # Construct a basis map |other,new><other,old|/sqrt2.
                local = sp.zeros(size)
                for j in range(size):
                    if ((j >> emitted) & 1) == old:
                        i = (j & ~(1 << emitted)) | (new << emitted)
                        local[i, j] = 1 / sp.sqrt(2)
                operator = local * operator
            operators.append(clean(operator))
    return operators


def check_raw(case_spec, raw):
    """Validate one full physical payload using ONLY its frozen input case."""
    n, m, k = case_spec['n'], case_spec['m'], case_spec['k']
    require(type(n) is type(m) is type(k) is int and 1 <= n <= 3 and m == 1 and
            k in (0, 1) and m + k <= n, 'frozen small original register scope')
    same(case_spec['diary_wires'], [0], 'physical diary chart')
    same(case_spec['formation_wires'], [1] if k else [], 'physical formation chart')
    same(case_spec['blank_wires'], list(range(1 + k, n)), 'physical blank chart')
    order, noise = case_spec['emission_order'], case_spec['noise']
    require(type(order) is list and all(type(q) is int for q in order) and
            sorted(order) == list(range(n)), 'literal emission permutation')
    require(noise in ('none', 'Z_dephase_diary_before_first_emission',
                      'reset_emitted_to_I2_after_step_gate_before_emission'), 'declared channel mechanism')
    same(case_spec['clock_zero'], 'before gate word and noise', 'literal initial clock')
    word = literal_word(n, case_spec['initial_gate_word'], set(range(n)))
    mean, sources, reference = actual_inputs(case_spec)
    require(type(raw) is dict and set(raw) == {'id', 'n', 'm', 'k', 'formation_mean_density', 'clocks'},
            'closed raw physical schema')
    for name in ('id', 'n', 'm', 'k'):
        same(raw[name], case_spec[name], 'raw source identity/' + name)
    exact_matrix(raw['formation_mean_density'], mean, 'actual prepared formation mean')
    require(type(raw['clocks']) is list and len(raw['clocks']) == n + 1,
            'every clock, including before processing and terminal')
    states = [source[3] for source in sources]
    size, densities = 1 << n, 0
    for t, row in enumerate(raw['clocks']):
        require(type(row) is dict and set(row) == {'time', 'radiation', 'channel_kraus', 'conditioned',
                'quantum_reference_physical_density', 'operation_bill'}, 'closed raw clock schema')
        same(row['time'], t, 'actual emission clock')
        same(row['radiation'], order[:t], 'ordered radiation coordinates')
        operators = channel_paths(n, word, noise, order, t)
        require(type(row['channel_kraus']) is list and len(row['channel_kraus']) == len(operators),
                'all chronological private channel branches, including zeros')
        for serialized, operator in zip(row['channel_kraus'], operators, strict=True):
            exact_matrix(serialized, operator, 'literal complete full-physical-input Kraus path')
        require(clean(sum((op.conjugate().T * op for op in operators), sp.zeros(size))) == sp.eye(size),
                'all-input completeness, not merely normalization on selected sources')
        expected_bill = dict(physical_gate_count=len(word) if t else 0,
            physical_t_count=sum(g['name'] in ('t', 'tdg') for g in case_spec['initial_gate_word']) if t else 0,
            dephasing_rounds=int(t > 0 and noise == 'Z_dephase_diary_before_first_emission'),
            discarded_emitted_qubits=t if noise == 'reset_emitted_to_I2_after_step_gate_before_emission' else 0,
            prepared_mixed_qubits=t if noise == 'reset_emitted_to_I2_after_step_gate_before_emission' else 0,
            channel_kraus_count=len(operators))
        same(row['operation_bill'], expected_bill, 'actual source-operation bill, not decoder bill')
        require(type(row['conditioned']) is list and len(row['conditioned']) == len(sources),
                'all diary/catalog source labels, including zero-prior entries')
        for actual, (d, label, weight, _), state in zip(row['conditioned'], sources, states, strict=True):
            require(type(actual) is dict and set(actual) == {'diary', 'formation_label', 'weight',
                    'physical_density', 'radiation_density', 'purity'}, 'closed conditioned source schema')
            same(actual['diary'], d, 'actual diary input, never a decoder oracle')
            same(actual['formation_label'], label, 'literal formation input label')
            same(actual['weight'], str(weight), 'actual joint prior')
            require(state == state.conjugate().T and sp.trace(state) == 1,
                    'normalized whole physical source')
            radiation = trace_wires(state, order[:t], n)
            exact_matrix(actual['physical_density'], state, 'whole conditioned physical density')
            exact_matrix(actual['radiation_density'], radiation, 'actual partial trace in emission order')
            purity = sp.simplify(sp.trace(radiation * radiation))
            require(purity.is_Rational is True and 0 < purity <= 1, 'exact positive rational purity')
            same(actual['purity'], str(purity), 'actual conditioned purity, not rounded entropy')
            densities += 1
        exact_matrix(row['quantum_reference_physical_density'], reference,
                     'entire Ref/physical state with all off-diagonal reference blocks')
        require(trace_wires(reference, [n], n + 1) == sp.eye(2) / 2,
                'actual complete local channel preserves inaccessible Ref')
        if t < n:
            states = [advance_density(state, n, n, word, noise, order[t], t == 0) for state in states]
            reference = advance_density(reference, n + 1, n, word, noise, order[t], t == 0)
    return dict(clocks=n + 1, conditioned_density_records=densities)


def diary_access_operators(spec, raw_clock, access):
    """Extract actual channel entries on D, with ALL hidden indices retained.

    This constructs rectangular entries directly, rather than multiplying
    producer preparation/output-operator helpers. Canonical F is justified by
    the checked physical mean I/2; Ref and every hidden channel outcome remain
    inaccessible. All rest assignments, including zero maps, are retained.
    """
    n, k = spec['n'], spec['k']
    rest = [q for q in range(n) if q not in access]
    channel = [decoded_matrix(data) for data in raw_clock['channel_kraus']]
    result = {}
    for h, operator in enumerate(channel):
        for f in range(1 << k):
            for b in range(1 << len(rest)):
                other = sum(((b >> j) & 1) << q for j, q in enumerate(rest))
                result[h, f, b] = clean(sp.Matrix(1 << len(access), 2, lambda a, d:
                    operator[other + sum(((a >> j) & 1) << q for j, q in enumerate(access)),
                             d + (f << 1)] / sp.sqrt(1 << k)))
    require(clean(sum((operator.conjugate().T * operator for operator in result.values()),
                      sp.zeros(2))) == sp.eye(2), 'whole diary-to-access Kraus completeness')
    return result


def reference_channel(operators):
    # Bell blocks |r><s|/2, each evolved by the actual rectangular channel.
    da = next(iter(operators.values())).rows
    output = sp.zeros(2 * da)
    for r, s in product(range(2), repeat=2):
        block = sum((operator[:, r] * operator[:, s].conjugate().T / 2
                     for operator in operators.values()), sp.zeros(da))
        output[r * da:(r + 1) * da, s * da:(s + 1) * da] = block
    return clean(output)


def nonscalar_pair(operators):
    # A negative witness suffices. A positive declaration checks EVERY pair.
    nonzero = [(label, operator) for label, operator in operators.items()
               if operator != sp.zeros(operator.rows, operator.cols)]
    for left, a in nonzero:
        for right, b in nonzero:
            gram = clean(a.conjugate().T * b)
            candidate = sp.simplify(sp.trace(gram) / 2)
            if first_difference(gram, candidate * sp.eye(2)) is not None:
                return left, right
    return None


def decoder_operator(spec, time, access, record, coherent):
    keys = {'word', 'output_wire', 'bill'} | ({'referenced_output'} if coherent else set())
    require(type(record) is dict and set(record) == keys, 'closed literal decoder certificate')
    q = record['output_wire']
    require(type(q) is int and q in access, 'output is one actually accessible physical wire')
    word = record['word']
    permitted = word == [] or (time > 0 and word == spec['positive_decoder']['word'] and
                               q == spec['positive_decoder']['output_wire'])
    require(permitted, 'literal same-source positive decoder or identity output, no invented gate')
    # The code's supports are physical IDs. Relabel wires only; no free basis gate.
    literal_word(spec['n'], word, set(access))
    operator = sp.eye(1 << len(access))
    for item in word:
        local = dict(name=item['name'], wires=[access.index(wire) for wire in item['wires']])
        operator = clean(gate_matrix(len(access), local) * operator)
    gates = len(word)
    t_gates = sum(item['name'] in ('t', 'tdg') for item in word)
    measured = int(not coherent and bool(access))
    same(record['bill'], dict(depth=gates + measured, gate_depth=gates, gates=gates,
        t_count=t_gates, t_depth=t_gates, measurement_rounds=measured, fresh_ancillas=0),
        'literal sequential decoder bill and mandatory classical terminal Z')
    return operator, access.index(q)


def check_classical_word(spec, time, access, conditioned, witness):
    if witness is None:
        return
    operator, q = decoder_operator(spec, time, access, witness, False)
    for source, density in conditioned:
        returned = clean(operator * density * operator.conjugate().T)
        probabilities = [sp.simplify(sum(returned[y, y] for y in range(returned.rows)
                                         if ((y >> q) & 1) == bit)) for bit in range(2)]
        require(probabilities == [int(source['diary'] == bit) for bit in range(2)],
                'same physical decoder succeeds for EVERY conditioned source')


def check_cell(spec, clock, interior, cell):
    access = sorted(set(clock['radiation']) | set(interior))
    fields = {'interior', 'access', 'descriptive_success', 'descriptive_collision', 'descriptive_factor',
              'operational_classical_success', 'averaged_diary_densities', 'class_overlap',
              'class_overlap_trace', 'uniform_measurement', 'operational_coherent_success',
              'channel_kraus_count', 'coherent_gram_obstruction', 'coherent_decoder',
              'referenced_access_density'}
    require(type(cell) is dict and set(cell) == fields, 'closed access cell schema')
    same(cell['interior'], interior, 'literal legal interior selection')
    same(cell['access'], access, 'radiation free, exactly the selected interior purchased')
    conditioned = [(source, trace_wires(decoded_matrix(source['physical_density']), access, spec['n']))
                   for source in clock['conditioned']]
    collision = None
    for i, (left, a) in enumerate(conditioned):
        for right, b in conditioned[i + 1:]:
            if left['diary'] != right['diary'] and a == b:
                collision = dict(left=[left['diary'], left['formation_label']],
                                 right=[right['diary'], right['formation_label']], density=encoded_matrix(a))
                break
        if collision is not None:
            break
    descriptive = collision is None
    same(cell['descriptive_success'], descriptive, 'actual conditioned-density factor criterion')
    same(cell['descriptive_collision'], collision, 'actual cross-diary collision witness')
    representatives, factor = [], []
    if descriptive:
        for source, density in conditioned:
            if not any(density == old for old in representatives):
                representatives.append(density)
                factor.append(dict(representative=[source['diary'], source['formation_label']],
                                   diary=source['diary'], density=encoded_matrix(density)))
    same(cell['descriptive_factor'], factor, 'complete reached-density factor, no state oracle code')
    averages = []
    for d in range(2):
        members = [(source, density) for source, density in conditioned if source['diary'] == d]
        mass = sum((rational(source['weight']) for source, _ in members), sp.Rational(0))
        require(mass == sp.Rational(1, 2), 'full original diary source prior')
        averages.append(clean(sum((rational(source['weight']) * density / mass
                                   for source, density in members), sp.zeros(1 << len(access)))))
    require(type(cell['averaged_diary_densities']) is list and len(cell['averaged_diary_densities']) == 2,
            'both averaged physical diary inputs')
    for data, density in zip(cell['averaged_diary_densities'], averages, strict=True):
        exact_matrix(data, density, 'actual weighted formation average, not average of decisions')
    overlap = clean(averages[0] * averages[1])
    classical = overlap == sp.zeros(overlap.rows)
    same(cell['operational_classical_success'], classical, 'actual orthogonal-support criterion')
    exact_matrix(cell['class_overlap'], overlap, 'actual two averaged-density product')
    same(cell['class_overlap_trace'], encoded_scalar(sp.trace(overlap)), 'actual overlap scalar')
    if classical:
        data = cell['uniform_measurement']
        require(type(data) is list and len(data) == 2, 'one complete two-outcome physical measurement')
        effects = [decoded_matrix(value) for value in data]
        require(all(effect.shape == averages[0].shape and effect == effect.conjugate().T and
                    clean(effect * effect) == effect for effect in effects),
                'actual Hermitian projectors, hence positive effects')
        require(clean(sum(effects, sp.zeros(overlap.rows))) == sp.eye(overlap.rows), 'measurement completeness')
        for source, density in conditioned:
            require(all(sp.simplify(sp.trace(effect * density)) == int(bit == source['diary'])
                        for bit, effect in enumerate(effects)), 'actual formation-uniform Born return')
    else:
        same(cell['uniform_measurement'], None, 'negative overlap is not a positive measurement')
        require(sp.simplify(sp.trace(overlap)) > 0, 'positive support-overlap obstruction')
    operators = diary_access_operators(spec, clock, access)
    same(cell['channel_kraus_count'], len(operators), 'ALL noise/formation/rest private indices')
    referenced = trace_wires(decoded_matrix(clock['quantum_reference_physical_density']),
                             access + [spec['n']], spec['n'] + 1)
    require(reference_channel(operators) == referenced, 'actual full channel/source Choi identity')
    exact_matrix(cell['referenced_access_density'], referenced, 'actual Ref/access density')
    obstruction = nonscalar_pair(operators)
    coherent = obstruction is None
    same(cell['operational_coherent_success'], coherent, 'actual full Kraus-Gram necessity test')
    if coherent:
        same(cell['coherent_gram_obstruction'], None, 'all-pair scalar Grams do not fabricate an obstruction')
        witness = cell['coherent_decoder']
        require(witness is not None, 'scalar-Gram test alone does NOT establish native positive recovery')
        operator, q = decoder_operator(spec, clock['time'], access, witness, True)
        lifted = sp.diag(operator, operator)
        decoded = clean(lifted * referenced * lifted.conjugate().T)
        output = trace_wires(decoded, [q, len(access)], len(access) + 1)
        require(output == BELL, 'actual same-word full referenced Bell return')
        exact_matrix(witness['referenced_output'], output, 'positive complete-channel decoder output')
    else:
        same(cell['coherent_decoder'], None, 'negative Gram cannot supply perfect decoder')
        evidence = cell['coherent_gram_obstruction']
        require(type(evidence) is dict and set(evidence) == {'left', 'right', 'gram', 'scalar_candidate',
                                                          'nonscalar_entry'}, 'closed Gram certificate')
        for label in (evidence['left'], evidence['right']):
            require(type(label) is list and len(label) == 3 and all(type(j) is int for j in label)
                    and tuple(label) in operators, 'actual private Kraus index, no dropped noise/environment')
        gram = clean(operators[tuple(evidence['left'])].conjugate().T * operators[tuple(evidence['right'])])
        coefficient = sp.simplify(sp.trace(gram) / 2)
        difference = first_difference(gram, coefficient * sp.eye(2))
        require(difference is not None, 'genuinely nonscalar channel Gram')
        exact_matrix(evidence['gram'], gram, 'actual indexed complex channel Gram')
        same(evidence['scalar_candidate'], encoded_scalar(coefficient), 'unique possible scalar trace/2')
        same(evidence['nonscalar_entry'], difference, 'actual nonzero entry against scalar identity')
    require(not classical or descriptive, 'actual perfect measurement implies descriptive factor')
    require(not coherent or classical, 'actual Bell decoder implies classical recovery')
    return dict(access=access, conditioned=conditioned, averages=averages, referenced=referenced,
                descriptive=descriptive, operational_classical=classical, operational_coherent=coherent)


def check_native_zero(clock, derived, actual):
    access, averages, referenced = derived['access'], derived['averages'], derived['referenced']
    shared = next((y for y in range(1 << len(access)) if averages[0][y, y] != 0 and
                   averages[1][y, y] != 0), None)
    classical = shared is None
    expected_classical = dict(success=classical,
        handler=[int(averages[1][y, y] != 0) for y in range(1 << len(access))] if classical else None,
        shared_outcome=shared,
        shared_probabilities=None if shared is None else [encoded_scalar(a[shared, shared]) for a in averages],
        gate_depth=0, measurement_rounds=int(bool(access)), native_depth=int(bool(access)), fresh_ancillas=0)
    # A common positive Z outcome rules out EVERY Boolean handler, not just
    # the producer's chosen output-bit map. With disjoint supports the actual
    # displayed whole-record handler witnesses the converse.
    candidates = []
    for i, q in enumerate(access):
        output = trace_wires(referenced, [i, len(access)], len(access) + 1)
        candidates.append(dict(output_wire=q, exact=output == BELL,
                               referenced_output=encoded_matrix(output),
                               bell_difference=first_difference(output, BELL)))
    quantum = any(row['exact'] for row in candidates)
    same(actual, dict(classical=expected_classical,
        coherent=dict(success=quantum, outputs=candidates, gate_depth=0, measurement_rounds=0,
                      native_depth=0, fresh_ancillas=0)),
        'complete all-Boolean/all-wire zero-grade class, fixed output values')
    require(not classical or derived['operational_classical'], 'native classical soundness')
    require(not quantum or derived['operational_coherent'], 'native quantum soundness')
    return classical, quantum


def status(semantic, physical, at_grade, witness):
    if not semantic:
        return 'noSemantic'
    if not physical:
        return 'noCode'
    if at_grade:
        return 'accessible'
    require(witness is not None and witness['bill']['gate_depth'] > 0,
            'overBudget needs same-language positive code AND complete bounded exclusion')
    return 'overBudget'


def check_processed_case(spec, raw, processed):
    """Standalone scientific entry; validates raw input before all access cells."""
    counts = check_raw(spec, raw)
    require(type(processed) is dict and set(processed) == {'case_id', 'clocks', 'budgets', 'radiation_times',
            'saturation', 'raw_hawking_mismatches', 'rejection_flags'}, 'closed processed case schema')
    same(processed['case_id'], spec['id'], 'same original physical case')
    require(type(processed['clocks']) is list and len(processed['clocks']) == spec['n'] + 1,
            'all processed finite clocks, including endpoints')
    budgets = {criterion: [] for criterion in CRITERIA}
    channel_ranks, cells_total = [], 0
    last = None
    for t, (clock, actual) in enumerate(zip(raw['clocks'], processed['clocks'], strict=True)):
        require(type(actual) is dict and set(actual) == {'time', 'cells', 'minima', 'native_zero',
                'classical_decoder', 'statuses', 'substrate_channel_rank'}, 'closed processed clock schema')
        same(actual['time'], t, 'same raw/processed clock')
        remaining = spec['emission_order'][t:]
        interiors = [sorted(remaining[j] for j in range(len(remaining)) if mask & (1 << j))
                     for mask in range(1 << len(remaining))]
        require(type(actual['cells']) is list and len(actual['cells']) == len(interiors),
                'every legal interior subset, including empty/full, before taking minima')
        derived = [check_cell(spec, clock, interior, cell)
                   for interior, cell in zip(interiors, actual['cells'], strict=True)]
        minima = {}
        for criterion in CRITERIA:
            sizes = [len(interior) for interior, cell in zip(interiors, derived, strict=True) if cell[criterion]]
            minima[criterion] = min(sizes) if sizes else None
            budgets[criterion].append(minima[criterion])
        same(actual['minima'], minima, 'actual three subset minima; empty success set is null')
        classical, quantum = check_native_zero(clock, derived[0], actual['native_zero'])
        check_classical_word(spec, t, derived[0]['access'], derived[0]['conditioned'], actual['classical_decoder'])
        expected_statuses = dict(classical=status(derived[0]['descriptive'], derived[0]['operational_classical'],
                                                 classical, actual['classical_decoder']),
            coherent=status(derived[0]['operational_coherent'], derived[0]['operational_coherent'],
                            quantum, actual['cells'][0]['coherent_decoder']))
        same(actual['statuses'], expected_statuses, 'canonical Core statuses under declared branch semantics')
        matrices = [decoded_matrix(value) for value in clock['channel_kraus']]
        # Row-span rank of vectorized actual operators; producer uses column
        # rank. This is a property of the actual full physical channel.
        rank = len(sp.Matrix([list(operator) for operator in matrices]).rref()[1])
        same(actual['substrate_channel_rank'], rank, 'actual full physical channel Kraus-span rank')
        channel_ranks.append(rank)
        cells_total += len(derived)
        last = derived[0]
    same(processed['budgets'], budgets, 'complete per-clock three-budget profiles')
    boundaries = {name: next((t for t, minimum in enumerate(values) if minimum == 0), None)
                  for name, values in budgets.items()}
    same(processed['radiation_times'], boundaries, 'three earliest zero-interior boundaries, null if none')
    saturation, mismatches = [], []
    for i, source in enumerate(raw['clocks'][0]['conditioned']):
        purities = [Fraction(clock['conditioned'][i]['purity']) for clock in raw['clocks']]
        first = next(t for t, purity in enumerate(purities)
                     if purity <= Fraction(2) ** -(spec['n'] - t - 1))
        cuts = [t for t in range(spec['n']) if purities[t + 1] * 2 != purities[t]]
        label = dict(diary=source['diary'], formation_label=source['formation_label'])
        saturation.append(dict(**label, time=first))
        mismatches.append(dict(**label, cuts=cuts))
    same(processed['saturation'], saturation, 'actual per-label original saturation threshold')
    same(processed['raw_hawking_mismatches'], mismatches, 'actual fine purity-half law on active clocks')
    flags = []
    if any(rank > 1 for rank in channel_ranks):
        flags.append('changed_substrate')
    if all(Fraction(row['purity']) == 1 for row in raw['clocks'][1]['conditioned']):
        flags.append('no_initial_thermal_ramp')
    if any(len({row['purity'] for row in clock['conditioned']}) > 1 for clock in raw['clocks']):
        flags.append('catalog_spectral_variation')
    if last['operational_classical'] and not last['operational_coherent']:
        flags.append('coherent_information_lost')
    same(processed['rejection_flags'], flags, 'source-independent computed diagnostic factors')
    return dict(**counts, all_access_cells=cells_total)


def purity_distribution(clock):
    masses = {}
    for row in clock['conditioned']:
        purity = Fraction(row['purity'])
        masses[purity] = masses.get(purity, Fraction(0)) + Fraction(row['weight'])
    require(sum(masses.values()) == 1, 'actual conditioned purity distribution normalized')
    return {str(p): str(masses[p]) for p in sorted(masses)}


def log_is_zero(value):
    return value == dict(infinite=False, log_prime_coefficients={})


def check_pairs(physics, access, analysis, information, actual):
    """Aggregate ONLY already scientifically validated cells; no forecasts."""
    raw = {case['id']: case for case in physics}
    classified = {case['case_id']: case for case in access}
    canonical = {(record['case_id'], record['clock_law'][0]['time']): record
                 for record in information if record['view'] == dict(kind='entropy_grid', epsilon='1')
                 and len(record['clock_law']) == 1}
    probes = {record['view']['kind']: record for record in information
              if record['view']['kind'] in ('entropy_without_clock', 'entropy_with_clock')}
    hidden, cleared = probes['entropy_without_clock'], probes['entropy_with_clock']
    physical = classified[analysis['clock_probe']['case']]
    clock = dict(hidden_intrinsic=hidden['star_audit']['intrinsic_deficit'],
        cleared_intrinsic=cleared['star_audit']['intrinsic_deficit'],
        alias_removed=not hidden['intrinsic_zero'] and cleared['intrinsic_zero'],
        physical_saturation=physical['saturation'], physical_recovery_times=physical['radiation_times'],
        physical_hawking_mismatches=physical['raw_hawking_mismatches'])
    nonscrambling = [dict(case_id=name, first_emission_purities=purity_distribution(raw[name]['clocks'][1]),
                         raw_hawking_mismatches=classified[name]['raw_hawking_mismatches'],
                         rejection_flags=classified[name]['rejection_flags'])
                    for name in ('idle', 'swap', 'bell_spectator')]
    first = classified['phase_labels']['clocks'][1]
    lenses = dict(records=[dict(view=record['view'], clock_law=record['clock_law'],
        intrinsic=record['star_audit']['intrinsic_deficit'], star_loss=record['star_audit']['predictive_loss'],
        typing=record['typing']) for record in information if record['case_id'] == 'phase_labels'],
        first_radiation_density_count=len(first['cells'][0]['descriptive_factor']),
        first_classical_descriptive=first['cells'][0]['descriptive_success'],
        first_classical_operational=first['cells'][0]['operational_classical_success'],
        first_classical_status=first['statuses']['classical'])
    catalog_names = ['catalog_basis', 'catalog_stabilizer6', 'catalog_rotated6']
    means = [decoded_matrix(raw[name]['formation_mean_density']) for name in catalog_names]
    channels = [[decoded_matrix(row['quantum_reference_physical_density']) for row in raw[name]['clocks']]
                for name in catalog_names]
    catalog = dict(
        first_purity_distributions={name: purity_distribution(raw[name]['clocks'][1]) for name in catalog_names},
        initial_intrinsic={name: canonical[name, 0]['star_audit']['intrinsic_deficit'] for name in catalog_names},
        initial_typing={name: canonical[name, 0]['typing'] for name in catalog_names},
        formation_means_equal=all(mean == means[0] for mean in means),
        averaged_reference_channels_equal=all(channel == channels[0] for channel in channels),
        operational_budgets_equal=all(classified[name]['budgets'][criterion] ==
            classified[catalog_names[0]]['budgets'][criterion]
            for name in catalog_names for criterion in CRITERIA[1:]),
        zero_intrinsic_robustness=all(canonical[name, 0]['intrinsic_zero'] for name in catalog_names))
    before, after = raw['coherence_clear'], raw['coherence_dephased']
    classical_equal = all(decoded_matrix(a['physical_density']) == decoded_matrix(b['physical_density'])
        for ca, cb in zip(before['clocks'], after['clocks'], strict=True)
        for a, b in zip(ca['conditioned'], cb['conditioned'], strict=True))
    coherence = dict(classical_basis_responses_equal=classical_equal,
        clear_reference_output=before['clocks'][-1]['quantum_reference_physical_density'],
        dephased_reference_output=after['clocks'][-1]['quantum_reference_physical_density'],
        clear_statuses=classified['coherence_clear']['clocks'][-1]['statuses'],
        dephased_statuses=classified['coherence_dephased']['clocks'][-1]['statuses'])
    reset = classified['reset_bell']
    reset_information = [canonical['reset_bell', t] for t in range(raw['reset_bell']['n'])]
    nonunitary = dict(
        unitary_channel_ranks=[row['substrate_channel_rank'] for row in classified['bell_spectator']['clocks']],
        reset_channel_ranks=[row['substrate_channel_rank'] for row in reset['clocks']],
        reset_operation_bills=[row['operation_bill'] for row in raw['reset_bell']['clocks']],
        reset_unregularized_exact=all(log_is_zero(record['hawking_audit'][term])
            for record in reset_information for term in ('predictive_loss', 'intrinsic_deficit', 'misspecification')),
        reset_regularization_baselines=[record['regularization']['baseline'] for record in reset_information],
        reset_regularization_excess_zero=all(log_is_zero(record['regularization']['excess_loss'])
                                            for record in reset_information),
        no_recovery_after_first_reset=all(not cell['descriptive_success'] and
            not cell['operational_classical_success'] and not cell['operational_coherent_success']
            for row in reset['clocks'][1:] for cell in row['cells']),
        terminal_statuses=reset['clocks'][-1]['statuses'])
    same(actual, dict(clock=clock, nonscrambling=nonscrambling, lenses=lenses,
                      catalog=catalog, coherence=coherence, nonunitary=nonunitary),
         'six paired-control aggregations from verified actual source readouts')


def check_payload(packet, contract, freeze_sha):
    """Reconstruct science without importing or reading expected outcomes."""
    from check_kill_information import check_information

    require(type(packet) is dict and set(packet) == {'schema_version', 'scope', 'contract', 'execution_freeze',
            'physics', 'access', 'information', 'paired_controls', 'coverage'}, 'closed full panel schema')
    same(packet['schema_version'], 1, 'finite panel schema version')
    same(packet['scope'], SCOPE, 'frozen finite scope and explicit nonclaims')
    same(packet['contract'], dict(path=CONTRACT, sha256=CONTRACT_SHA256), 'same pre-evaluation input contract')
    same(packet['execution_freeze'], dict(path=FREEZE, sha256=freeze_sha), 'same execution Source freeze')
    cases = contract['cases']
    require(type(packet['physics']) is list and type(packet['access']) is list and
            len(packet['physics']) == len(packet['access']) == len(cases), 'every frozen source case once')
    totals = dict(physical_experiments=len(cases), clock_records=0, conditioned_density_records=0,
                  all_access_cells=0, information_records=0)
    for spec, raw, processed in zip(cases, packet['physics'], packet['access'], strict=True):
        counts = check_processed_case(spec, raw, processed)
        totals['clock_records'] += counts['clocks']
        totals['conditioned_density_records'] += counts['conditioned_density_records']
        totals['all_access_cells'] += counts['all_access_cells']
    # The separate independent checker recomputes joints, conditional rows,
    # exact KL coefficients and current-source-only projected hypotheses.
    information_counts = check_information(packet['physics'], contract['analysis'], packet['information'])
    totals['information_records'] = information_counts['information_records']
    same(packet['coverage'], totals, 'actual complete physical/access/information inventories')
    check_pairs(packet['physics'], packet['access'], contract['analysis'], packet['information'],
                packet['paired_controls'])
    return dict(**totals, information_samples=information_counts['information_samples'],
                independent_physical_replay=True, complete_private_channel_paths=True,
                actual_positive_decoders_and_negative_grams=True)


def file_digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def safe_source_path(path):
    require(type(path) is str and path and not Path(path).is_absolute() and
            '..' not in Path(path).parts and '\\' not in path, 'relative repository Source path')


def check_input_frozen():
    """Check Source/contract bindings before any scientific validator runs."""
    require(file_digest(CONTRACT) == CONTRACT_SHA256, 'immutable independently reviewed v02 contract bytes')
    contract = json.loads((ROOT / CONTRACT).read_text())
    freeze = json.loads((ROOT / FREEZE).read_text())
    same(freeze['schema'], 'p5-kill-execution-freeze-v01', 'pre-evaluation executable freeze type')
    same(freeze['contract'], dict(path=CONTRACT, sha256=CONTRACT_SHA256), 'freeze joins exact reviewed contract')
    sources = freeze['sources']
    mandatory = {
        'src/six_birds_bh/kill_physics.py', 'src/six_birds_bh/kill_classifier.py',
        'src/six_birds_bh/kill_information.py', 'scripts/run_kill_tests.py',
        'scripts/check_kill_tests.py', 'scripts/check_kill_information.py',
        'scripts/check_kill_expected.py', 'scripts/check_multiwire_program_models.py',
        'scripts/check_coherent_models.py', 'scripts/check_recovery_models.py',
        'scripts/check_information_models.py', 'scripts/check_recorded_instrument_models.py'}
    require(type(sources) is dict and mandatory <= sources.keys(),
            'freeze includes both independent checkers, producer/consumers and essential old checker Sources')
    for path, expected in sources.items():
        safe_source_path(path)
        require(type(expected) is str and len(expected) == 64 and
                all(c in '0123456789abcdef' for c in expected), 'full Source SHA-256')
        require(file_digest(path) == expected, 'changed frozen Source: ' + path)
    return contract, freeze, file_digest(FREEZE)


def main():
    contract, freeze, freeze_sha = check_input_frozen()
    manifest = json.loads((ROOT / 'certificates/kill_tests_v1/manifest.json').read_text())
    require(type(manifest) is dict and set(manifest) == {'sources', 'artifacts'}, 'closed manifest schema')
    # Runner copies the execution Source domain exactly and adds the freeze.
    same(manifest['sources'], dict(freeze['sources'], **{FREEZE: freeze_sha}),
         'manifest joins precisely the frozen Sources and actual freeze bytes')
    same(manifest['artifacts'], {MODEL: file_digest(MODEL)}, 'complete scientific model artifact SHA join')
    packet = json.loads((ROOT / MODEL).read_text())
    print('PASS independent finite paired controls:',
          json.dumps(check_payload(packet, contract, freeze_sha), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
