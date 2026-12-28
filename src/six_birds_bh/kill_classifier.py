"""One physical access/status classifier for all frozen paired controls.

No expected-outcome fields or fixture-ID branches supply a result. Positive
returns contain actual measurements/decoders; negative returns contain source
collisions, support overlaps or non-scalar channel Grams. Empty success sets
have null minima. Descriptive, operational classical and coherent criteria
remain separate, including outside the original Clifford/basis family.
"""
from fractions import Fraction
from itertools import combinations

import sympy as sp

from .classical_adequacy import read_matrix
from .multiwire_programs import gate_unitary, output_ops, costs
from .recovery import matrix, scalar, support_projector
from .replacement import marginal
from .kill_information import build_information, log_zero

NAMES = ('descriptive', 'operational_classical', 'operational_coherent')
BELL = sp.Matrix([[1, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]]) / 2


def need(value, message):
    if not value:
        raise ValueError(message)


def clean(value):
    return value.applyfunc(sp.simplify)


def zero(value):
    return clean(value) == sp.zeros(value.rows, value.cols)


def first_difference(actual, expected):
    for i in range(actual.rows):
        for j in range(actual.cols):
            if sp.simplify(actual[i, j] - expected[i, j]) != 0:
                return dict(row=i, column=j, actual=scalar(actual[i, j]), expected=scalar(expected[i, j]))
    return None


def physical_word_on_access(word, access):
    if any(q not in access for g in word for q in g['wires']):
        return None
    result = sp.eye(1 << len(access))
    for gate in word:
        local = dict(name=gate['name'], wires=[access.index(q) for q in gate['wires']])
        result = gate_unitary(len(access), local) * result
    return clean(result)


def decoder_candidates(spec, clock, access):
    result = [(dict(word=[], output_wire=q), sp.eye(1 << len(access))) for q in access]
    promised = spec['positive_decoder']
    if clock['time'] and promised['output_wire'] in access:
        operator = physical_word_on_access(promised['word'], access)
        if operator is not None:
            result.append((promised, operator))
    return result


def decoder_bill(decoder, classical, access):
    word = [dict(kind='gates', gates=[gate]) for gate in decoder['word']]
    if classical and access:
        word.append(dict(kind='measure', axes=['z'] * len(access)))
    return dict(costs(word), fresh_ancillas=0)


def access_channel(spec, clock, access):
    """Actual D→access channel, including ALL formation and noise indices."""
    n, k = spec['n'], spec['k']
    # All selected k=1 catalogues have this independently verified physical
    # average. Its two canonical purification indices remain inaccessible.
    embeddings = []
    for f in range(1 << k):
        embedding = sp.Matrix(1 << n, 2, lambda i, d: int(i == d + (f << 1)))
        embeddings.append(embedding / sp.sqrt(1 << k))
    traces = output_ops(n, access)
    operators, labels = [], []
    for h, raw in enumerate(clock['channel_kraus']):
        channel = read_matrix(raw)
        for f, embedding in enumerate(embeddings):
            for b, trace in enumerate(traces):
                operators.append(clean(trace * channel * embedding))
                labels.append([h, f, b])
    need(clean(sum((a.conjugate().T * a for a in operators), sp.zeros(2))) == sp.eye(2),
         'actual complete diary-to-access channel')
    return operators, labels


def gram_obstruction(operators, labels):
    for i, a in enumerate(operators):
        for j, b in enumerate(operators):
            gram = clean(a.conjugate().T * b)
            coefficient = sp.simplify(sp.trace(gram) / 2)
            difference = first_difference(gram, coefficient * sp.eye(2))
            if difference is not None:
                return dict(left=labels[i], right=labels[j], gram=matrix(gram),
                            scalar_candidate=scalar(coefficient), nonscalar_entry=difference)
    return None


def projected_sources(clock, access):
    result = []
    for source in clock['conditioned']:
        result.append((source, clean(marginal(read_matrix(source['physical_density']), access))))
    averages = []
    for d in range(2):
        selected = [(source, rho) for source, rho in result if source['diary'] == d]
        total = sum(Fraction(source['weight']) for source, _ in selected)
        need(total == Fraction(1, 2), 'same normalized diary source')
        averages.append(clean(sum((sp.Rational(Fraction(source['weight']) / total) * rho
                                   for source, rho in selected), sp.zeros(1 << len(access)))))
    return result, averages


def classical_decoder(spec, clock, access, conditioned):
    for decoder, operator in decoder_candidates(spec, clock, access):
        q = access.index(decoder['output_wire'])
        succeeds = True
        for source, rho in conditioned:
            returned = clean(operator * rho * operator.conjugate().T)
            probability = sp.simplify(sum(returned[y, y] for y in range(returned.rows)
                                         if (y >> q) & 1))
            if probability != source['diary']:
                succeeds = False
                break
        if succeeds:
            return dict(**decoder, bill=decoder_bill(decoder, True, access))
    return None


def coherent_decoder(spec, clock, access, referenced):
    for decoder, operator in decoder_candidates(spec, clock, access):
        lifted = sp.kronecker_product(sp.eye(2), operator)
        returned = clean(lifted * referenced * lifted.conjugate().T)
        q = access.index(decoder['output_wire'])
        output = clean(marginal(returned, [q, len(access)]))
        if output == BELL:
            return dict(**decoder, bill=decoder_bill(decoder, False, access),
                        referenced_output=matrix(output))
    return None


def access_record(spec, clock, interior):
    n = spec['n']
    access = sorted(set(clock['radiation']) | set(interior))
    conditioned, averages = projected_sources(clock, access)
    collision = None
    for i, ((a, rho), (b, sigma)) in enumerate(combinations(conditioned, 2)):
        if a['diary'] != b['diary'] and rho == sigma:
            collision = dict(left=[a['diary'], a['formation_label']],
                             right=[b['diary'], b['formation_label']], density=matrix(rho))
            break
    descriptive = collision is None
    factor = []
    if descriptive:
        representatives = []
        for source, rho in conditioned:
            if not any(rho == other for other in representatives):
                representatives.append(rho)
                factor.append(dict(representative=[source['diary'], source['formation_label']],
                                   diary=source['diary'], density=matrix(rho)))
    overlap = clean(averages[0] * averages[1])
    operational = zero(overlap)
    measurement = None
    if operational:
        p = clean(support_projector(averages[0]))
        effects = [p, sp.eye(p.rows) - p]
        need(all(clean(e * e) == e and e == e.conjugate().T for e in effects),
             'actual complete positive projective measurement')
        for source, rho in conditioned:
            need(all(sp.simplify(sp.trace(e * rho)) == int(bit == source['diary'])
                     for bit, e in enumerate(effects)), 'one formation-uniform physical measurement')
        measurement = [matrix(e) for e in effects]
    operators, hidden_labels = access_channel(spec, clock, access)
    referenced = clean(marginal(read_matrix(clock['quantum_reference_physical_density']), access + [n]))
    actual_choi = clean(sum((sp.kronecker_product(sp.eye(2), a) * BELL *
                            sp.kronecker_product(sp.eye(2), a).conjugate().T for a in operators),
                           sp.zeros(2 << len(access))))
    need(actual_choi == referenced, 'actual source/formation/noise channel Choi return')
    obstruction = gram_obstruction(operators, hidden_labels)
    coherent_witness = coherent_decoder(spec, clock, access, referenced) if obstruction is None else None
    need(obstruction is not None or coherent_witness is not None,
         'Gram-compatible cell needs an actual literal positive decoder; no sufficiency assumption')
    coherent = obstruction is None
    need(not operational or descriptive, 'physical classical readout implies descriptive factorability')
    need(not coherent or operational, 'actual coherent return implies classical return')
    return dict(interior=interior, access=access, descriptive_success=descriptive,
                descriptive_collision=collision, descriptive_factor=factor,
                operational_classical_success=operational,
                averaged_diary_densities=[matrix(rho) for rho in averages],
                class_overlap=matrix(overlap), class_overlap_trace=scalar(sp.trace(overlap)),
                uniform_measurement=measurement, operational_coherent_success=coherent,
                channel_kraus_count=len(operators), coherent_gram_obstruction=obstruction,
                coherent_decoder=coherent_witness, referenced_access_density=matrix(referenced))


def native_zero(clock, access_cell):
    access = access_cell['access']
    averages = [read_matrix(rho) for rho in access_cell['averaged_diary_densities']]
    shared = next((y for y in range(1 << len(access))
                   if averages[0][y, y] != 0 and averages[1][y, y] != 0), None)
    classical_success = shared is None
    bits = [int(averages[1][y, y] != 0) for y in range(1 << len(access))]
    classical = dict(success=classical_success, handler=bits if classical_success else None,
                     shared_outcome=shared,
                     shared_probabilities=None if shared is None else
                     [scalar(averages[d][shared, shared]) for d in range(2)],
                     gate_depth=0, measurement_rounds=int(bool(access)),
                     native_depth=int(bool(access)), fresh_ancillas=0)
    referenced = read_matrix(access_cell['referenced_access_density'])
    candidates = []
    for i, q in enumerate(access):
        output = clean(marginal(referenced, [i, len(access)]))
        candidates.append(dict(output_wire=q, exact=output == BELL,
                               referenced_output=matrix(output),
                               bell_difference=first_difference(output, BELL)))
    coherent = dict(success=any(c['exact'] for c in candidates), outputs=candidates,
                    gate_depth=0, measurement_rounds=0, native_depth=0, fresh_ancillas=0)
    return dict(classical=classical, coherent=coherent)


def mathematical_status(semantic, physical, native, witness):
    if not semantic:
        return 'noSemantic'
    if not physical:
        return 'noCode'
    if native:
        return 'accessible'
    need(witness is not None and witness['bill']['gate_depth'] > 0,
         'overBudget needs actual same-language witness and zero-grade exclusion')
    return 'overBudget'


def classify_case(spec, physics):
    need((physics['id'], physics['n'], physics['m'], physics['k']) ==
         (spec['id'], spec['n'], spec['m'], spec['k']), 'same actual source specification')
    mean = read_matrix(physics['formation_mean_density'])
    need(mean == sp.eye(1 << spec['k']) / (1 << spec['k']),
         'earn canonical inaccessible formation purification from actual catalogue mean')
    records = []
    budgets = {name: [] for name in NAMES}
    for clock in physics['clocks']:
        t = clock['time']
        remaining = spec['emission_order'][t:]
        cells = []
        for mask in range(1 << len(remaining)):
            interior = sorted(q for j, q in enumerate(remaining) if (mask >> j) & 1)
            cells.append(access_record(spec, clock, interior))
        minima = {}
        for name in NAMES:
            successful = [len(c['interior']) for c in cells if c[name + '_success']]
            minima[name] = min(successful) if successful else None
            budgets[name].append(minima[name])
        radiation = cells[0]
        native = native_zero(clock, radiation)
        need(not native['classical']['success'] or radiation['operational_classical_success'],
             'zero-grade classical code soundness')
        need(not native['coherent']['success'] or radiation['operational_coherent_success'],
             'zero-grade coherent code soundness')
        projected, _ = projected_sources(clock, radiation['access'])
        classical_word = classical_decoder(spec, clock, radiation['access'], projected)
        quantum_word = radiation['coherent_decoder']
        statuses = dict(
            classical=mathematical_status(radiation['descriptive_success'],
                radiation['operational_classical_success'], native['classical']['success'], classical_word),
            coherent=mathematical_status(radiation['operational_coherent_success'],
                radiation['operational_coherent_success'], native['coherent']['success'], quantum_word))
        operators = [read_matrix(raw) for raw in clock['channel_kraus']]
        columns = sp.Matrix.hstack(*(a.reshape(a.rows * a.cols, 1) for a in operators))
        records.append(dict(time=t, cells=cells, minima=minima, native_zero=native,
                            classical_decoder=classical_word, statuses=statuses,
                            substrate_channel_rank=columns.rank()))
    boundaries = {name: next((t for t, value in enumerate(values) if value == 0), None)
                  for name, values in budgets.items()}
    saturation, mismatches = [], []
    for i, source in enumerate(physics['clocks'][0]['conditioned']):
        purities = [Fraction(clock['conditioned'][i]['purity']) for clock in physics['clocks']]
        first = next(t for t, p in enumerate(purities)
                     if p <= Fraction(2) ** -(spec['n'] - t - 1))
        cuts = [t for t in range(spec['n']) if purities[t + 1] != purities[t] / 2]
        saturation.append(dict(diary=source['diary'], formation_label=source['formation_label'], time=first))
        mismatches.append(dict(diary=source['diary'], formation_label=source['formation_label'], cuts=cuts))
    flags = []
    if any(record['substrate_channel_rank'] > 1 for record in records):
        flags.append('changed_substrate')
    if all(Fraction(row['purity']) == 1 for row in physics['clocks'][1]['conditioned']):
        flags.append('no_initial_thermal_ramp')
    if any(len({row['purity'] for row in clock['conditioned']}) > 1 for clock in physics['clocks']):
        flags.append('catalog_spectral_variation')
    if (records[-1]['cells'][0]['operational_classical_success'] and
            not records[-1]['cells'][0]['operational_coherent_success']):
        flags.append('coherent_information_lost')
    return dict(case_id=spec['id'], clocks=records, budgets=budgets, radiation_times=boundaries,
                saturation=saturation, raw_hawking_mismatches=mismatches, rejection_flags=flags)


def weighted_purities(clock):
    values = {}
    for row in clock['conditioned']:
        values[row['purity']] = values.get(row['purity'], Fraction(0)) + Fraction(row['weight'])
    return {p: str(values[p]) for p in sorted(values, key=Fraction)}


def build_panel(case_specs, analysis, physics_packets):
    """Expectations are deliberately not an input to the scientific builder."""
    need([s['id'] for s in case_specs] == [p['id'] for p in physics_packets],
         'all source cases in frozen order')
    access = [classify_case(spec, packet) for spec, packet in zip(case_specs, physics_packets, strict=True)]
    information = build_information(physics_packets, analysis)
    raw = {p['id']: p for p in physics_packets}
    classified = {p['case_id']: p for p in access}
    canonical = {(r['case_id'], r['clock_law'][0]['time']): r for r in information
                 if r['view'] == dict(kind='entropy_grid', epsilon='1') and len(r['clock_law']) == 1}
    probe_records = [r for r in information if r['view']['kind'] in
                     ('entropy_without_clock', 'entropy_with_clock')]
    hidden = next(r for r in probe_records if r['view']['kind'] == 'entropy_without_clock')
    cleared = next(r for r in probe_records if r['view']['kind'] == 'entropy_with_clock')
    clock_case = classified[analysis['clock_probe']['case']]
    clock_result = dict(hidden_intrinsic=hidden['star_audit']['intrinsic_deficit'],
                        cleared_intrinsic=cleared['star_audit']['intrinsic_deficit'],
                        alias_removed=not hidden['intrinsic_zero'] and cleared['intrinsic_zero'],
                        physical_saturation=clock_case['saturation'],
                        physical_recovery_times=clock_case['radiation_times'],
                        physical_hawking_mismatches=clock_case['raw_hawking_mismatches'])
    nonscrambling = [dict(case_id=name, first_emission_purities=weighted_purities(raw[name]['clocks'][1]),
                         raw_hawking_mismatches=classified[name]['raw_hawking_mismatches'],
                         rejection_flags=classified[name]['rejection_flags'])
                    for name in ('idle', 'swap', 'bell_spectator')]
    lens_records = [dict(view=r['view'], clock_law=r['clock_law'],
                         intrinsic=r['star_audit']['intrinsic_deficit'],
                         star_loss=r['star_audit']['predictive_loss'], typing=r['typing'])
                    for r in information if r['case_id'] == 'phase_labels']
    phase = classified['phase_labels']['clocks'][1]
    lens_result = dict(records=lens_records,
                       first_radiation_density_count=len(phase['cells'][0]['descriptive_factor']),
                       first_classical_descriptive=phase['cells'][0]['descriptive_success'],
                       first_classical_operational=phase['cells'][0]['operational_classical_success'],
                       first_classical_status=phase['statuses']['classical'])
    catalog_names = ['catalog_basis', 'catalog_stabilizer6', 'catalog_rotated6']
    means = [read_matrix(raw[name]['formation_mean_density']) for name in catalog_names]
    ref_channels = [[read_matrix(c['quantum_reference_physical_density']) for c in raw[name]['clocks']]
                    for name in catalog_names]
    catalog = dict(
        first_purity_distributions={name: weighted_purities(raw[name]['clocks'][1]) for name in catalog_names},
        initial_intrinsic={name: canonical[name, 0]['star_audit']['intrinsic_deficit'] for name in catalog_names},
        initial_typing={name: canonical[name, 0]['typing'] for name in catalog_names},
        formation_means_equal=all(mean == means[0] for mean in means),
        averaged_reference_channels_equal=all(channels == ref_channels[0] for channels in ref_channels),
        operational_budgets_equal=all(
            classified[name]['budgets'][criterion] == classified[catalog_names[0]]['budgets'][criterion]
            for name in catalog_names for criterion in NAMES[1:]),
        zero_intrinsic_robustness=all(canonical[name, 0]['intrinsic_zero'] for name in catalog_names))
    before, after = raw['coherence_clear'], raw['coherence_dephased']
    same_classical = all(a['physical_density'] == b['physical_density']
                         for ca, cb in zip(before['clocks'], after['clocks'], strict=True)
                         for a, b in zip(ca['conditioned'], cb['conditioned'], strict=True))
    coherence = dict(classical_basis_responses_equal=same_classical,
                      clear_reference_output=before['clocks'][-1]['quantum_reference_physical_density'],
                      dephased_reference_output=after['clocks'][-1]['quantum_reference_physical_density'],
                      clear_statuses=classified['coherence_clear']['clocks'][-1]['statuses'],
                      dephased_statuses=classified['coherence_dephased']['clocks'][-1]['statuses'])
    reset_info = [canonical['reset_bell', t] for t in range(raw['reset_bell']['n'])]
    reset = classified['reset_bell']
    nonunitary = dict(
        unitary_channel_ranks=[c['substrate_channel_rank'] for c in classified['bell_spectator']['clocks']],
        reset_channel_ranks=[c['substrate_channel_rank'] for c in reset['clocks']],
        reset_operation_bills=[c['operation_bill'] for c in raw['reset_bell']['clocks']],
        reset_unregularized_exact=all(log_zero(r['hawking_audit']['predictive_loss']) and
                                    log_zero(r['hawking_audit']['intrinsic_deficit']) and
                                    log_zero(r['hawking_audit']['misspecification']) for r in reset_info),
        reset_regularization_baselines=[r['regularization']['baseline'] for r in reset_info],
        reset_regularization_excess_zero=all(log_zero(r['regularization']['excess_loss']) for r in reset_info),
        no_recovery_after_first_reset=all(not c['descriptive_success'] and
                                         not c['operational_classical_success'] and
                                         not c['operational_coherent_success']
                                         for t in reset['clocks'][1:] for c in t['cells']),
        terminal_statuses=reset['clocks'][-1]['statuses'])
    return dict(access=access, information=information,
                paired_controls=dict(clock=clock_result, nonscrambling=nonscrambling,
                                     lenses=lens_result, catalog=catalog, coherence=coherence,
                                     nonunitary=nonunitary),
                coverage=dict(physical_experiments=len(physics_packets),
                    clock_records=sum(len(p['clocks']) for p in physics_packets),
                    conditioned_density_records=sum(len(c['conditioned']) for p in physics_packets for c in p['clocks']),
                    all_access_cells=sum(len(c['cells']) for p in access for c in p['clocks']),
                    information_records=len(information)))
