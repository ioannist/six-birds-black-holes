#!/usr/bin/env python3
"""Independent exact source/law/recovery audit of the P77 finite fixtures."""
from pathlib import Path
import argparse
import copy
import functools
import hashlib
import json
from fractions import Fraction
import sympy as s
import check_two_coordinate_matrix as e

ROOT = Path(__file__).resolve().parents[1]
PROTOCOL = 'review/exploration/P77_TWO_COORD_NUMERIC_PROTOCOL.json'
PROTOCOL_SHA = '47bdfebb335890d1aa369c6dc40aa3a30de97de5d7732de2e9b6a51dbb2f1c6c'
BUNDLE = 'review/exploration/P77_TWO_COORD_KERNEL_BUNDLE.json'
BUNDLE_SHA = '2587a4e991749441d12a5c7c74be0c62faaaf282e77a3d2ffeba44a8e373dc8d'
PRODUCER = 'review/exploration/P77_TWO_COORD_NUMERIC_PRODUCER.py'
PRODUCER_SHA = '0c5abb8e55116e63aa8bf3f2666afdc5ae2b29ff1b2f1d628aa3ba7a0554e5a8'
MODEL = 'review/exploration/P77_TWO_COORD_NUMERIC_MODELS.json'
ARITHMETIC = 'src/six_birds_bh/partial_cut_arithmetic.py'
ARITHMETIC_SHA = 'edd2f1d5e1169d41d0819dacede1c18af1dc9da045715699978a3708111bb57c'
FIXTURES = [
    dict(id='n1_idle', n=1, diary_width=1, formation_width=0, blank_width=0,
         first_word=[], emission=[0]),
    dict(id='n2_bell_phase', n=2, diary_width=1, formation_width=0, blank_width=1,
         first_word=[['h', 0], ['cx', 0, 1]], emission=[0, 1]),
    dict(id='n2_copying', n=2, diary_width=1, formation_width=0, blank_width=1,
         first_word=[['cx', 0, 1]], emission=[1, 0]),
    dict(id='n2_unknown_formation_cz', n=2, diary_width=1, formation_width=1, blank_width=0,
         first_word=[['h', 1], ['cx', 0, 1], ['h', 1]], emission=[0, 1]),
]


class AuditError(ValueError):
    pass


def need(condition, path, message):
    if not condition:
        raise AuditError(path+': '+message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def unique_pairs(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, '$', 'duplicate JSON key '+key)
        out[key] = value
    return out


def reject_float(value):
    raise AuditError('$: floating/nonfinite JSON token '+value)


def strict_parse(text):
    return json.loads(text, object_pairs_hook=unique_pairs,
                      parse_float=reject_float, parse_constant=reject_float)


def strict_load(path):
    return strict_parse(Path(path).read_text())


def source_protocol():
    pins = {PROTOCOL: PROTOCOL_SHA, BUNDLE: BUNDLE_SHA, ARITHMETIC: ARITHMETIC_SHA,
            PRODUCER: PRODUCER_SHA}
    for name, digest in pins.items():
        need(sha(ROOT/name) == digest, '$authority', 'changed frozen input '+name)
    protocol = strict_load(ROOT/PROTOCOL)
    need(protocol['status'] == 'ACCEPTED_SOURCE_CONTRACT_FROZEN_BEFORE_PRODUCER',
         '$authority', 'source contract was not frozen')
    need(protocol['fixtures'] == FIXTURES, '$authority', 'independent literal source list')
    return pins


def spectrum(matrix):
    bits, purity = e.flat_entropy(matrix)
    return dict(purity=e.rational(purity), flat=True, flat_rank=1 << bits, entropy_bits=bits)


def decoupling(ket, total, n, observed):
    ok, actual, product, complement, first = e.quantum_decoupling(ket, total, n, observed)
    delta = actual-product
    norm = e.clean(s.trace(delta.H*delta))
    assert norm >= 0 and (norm == 0) == ok
    defect = None if first is None else dict(row=first[0], column=first[1],
                                           difference=e.complex_json(delta[first[0], first[1]]))
    return ok, dict(kept_order=[n]+complement, complement_order=complement,
        reference_density=e.matrix_json(e.reduced(ket, total, [n])),
        complement_density=e.matrix_json(e.reduced(ket, total, complement)),
        actual=e.matrix_json(actual), product=e.matrix_json(product),
        first_defect=defect, defect_squared_norm=e.rational(norm))


def derive_cut(fixture, clock):
    n, fw = fixture['n'], fixture['formation_width']
    count = 1 << fw
    word = fixture['first_word'] if clock else []
    radiation = fixture['emission'][:clock]
    hole = [q for q in range(n) if q not in radiation]
    h = sum(g[0] == 'h' for g in word)
    classical = {(d, f): e.classical_ket(n, fw, d, f, word)
                 for d in [0, 1] for f in range(count)}
    conditioned = {f: e.quantum_ket(n, fw, word, formation=f) for f in range(count)}
    purified, total = e.quantum_ket(n, fw, word)
    access_rows = []
    spectra_at_radiation = None
    for interior in e.subsets(hole):
        observed = sorted(set(radiation+interior))
        unobserved = [q for q in range(n) if q not in observed]
        matrices = {(d, f): e.reduced(ket, n, observed) for (d, f), ket in classical.items()}
        average = {d: sum((matrices[d, f] for f in range(count)), s.zeros(1 << len(observed)))/count
                   for d in [0, 1]}
        cross = [dict(formation_left=f, formation_right=g,
                      equal=e.equal(matrices[0, f], matrices[1, g]),
                      overlap=e.rational(s.trace(matrices[0, f]*matrices[1, g])))
                 for f in range(count) for g in range(count)]
        descriptive = all(not row['equal'] for row in cross)
        operational = e.clean(s.trace(average[0]*average[1])) == 0
        assert descriptive == operational
        assert operational == all(row['overlap'] == '0' for row in cross)
        quantum_conditioned = {f: e.reduced(ket, size, [n]+observed)
                               for f, (ket, size) in conditioned.items()}
        quantum_average = e.reduced(purified, total, [n]+observed)
        expected_average = sum(quantum_conditioned.values(), s.zeros(1 << (1+len(observed))))/count
        average_identity = e.equal(quantum_average, expected_average)
        assert average_identity
        coherent, certificate = decoupling(purified, total, n, observed)
        access_rows.append(dict(interior=interior, observed=observed, unobserved=unobserved,
            classical_conditioned=[dict(diary=d, formation=f, density=e.matrix_json(matrices[d, f]))
                                   for d in [0, 1] for f in range(count)],
            classical_averaged=[dict(diary=d, density=e.matrix_json(average[d])) for d in [0, 1]],
            cross_diary_pairs=cross, classical_descriptive_success=descriptive,
            classical_operational_success=operational,
            quantum_conditioned_ref_access=[dict(formation=f, density=e.matrix_json(quantum_conditioned[f]))
                                            for f in range(count)],
            quantum_averaged_ref_access=e.matrix_json(quantum_average),
            quantum_formation_average_identity=average_identity,
            coherent_decoupling=certificate, coherent_success=coherent))
        if not interior:
            spectra_at_radiation = dict(
                classical_conditioned=[dict(diary=d, formation=f, **spectrum(matrices[d, f]))
                                       for d in [0, 1] for f in range(count)],
                classical_formation_averaged=[dict(diary=d, **spectrum(average[d])) for d in [0, 1]],
                quantum_conditioned=[dict(formation=f, **spectrum(e.reduced(ket, size, observed)))
                                     for f, (ket, size) in conditioned.items()],
                quantum_formation_averaged=spectrum(e.reduced(purified, total, observed)))
    flags = dict(descriptive='classical_descriptive_success', operational='classical_operational_success',
                 coherent='coherent_success')
    budgets, minimizers, excluded = {}, {}, {}
    for name, flag in flags.items():
        smallest = min(len(row['interior']) for row in access_rows if row[flag])
        budgets[name] = smallest
        minimizers[name] = [row['interior'] for row in access_rows
                            if row[flag] and len(row['interior']) == smallest]
        excluded[name] = [dict(grade=b, interiors=[row['interior'] for row in access_rows
                                                   if len(row['interior']) == b])
                          for b in range(smallest)]
        assert all(not row[flag] for row in access_rows if len(row['interior']) < smallest)
    budgets.update(minimal_interiors=minimizers, excluded_below=excluded)
    return dict(clock=clock, executed_word=word, radiation=radiation, hole=hole,
        classical_sources=[dict(diary=d, formation=f, ket=e.ket_json(classical[d, f], h))
                           for d in [0, 1] for f in range(count)],
        quantum_conditioned_sources=[dict(formation=f, ket=e.ket_json(conditioned[f][0], 1+h))
                                     for f in range(count)],
        quantum_purified_source=e.ket_json(purified, 1+fw+h), access_rows=access_rows,
        radiation_entropies=spectra_at_radiation, budgets=budgets)


def partitions(values):
    result = []
    for i, value in enumerate(values):
        if not any(value == values[group[0]] for group in result):
            result.append([j for j, other in enumerate(values) if other == value])
    return result


def prediction(fixture, cuts, quantum=False):
    n, count = fixture['n'], 1 << fixture['formation_width']
    keys = [(f,) for f in range(count)] if quantum else [(d, f) for d in [0, 1] for f in range(count)]
    field = 'quantum_conditioned' if quantum else 'classical_conditioned'
    paths = []
    for i, key in enumerate(keys):
        row = dict(formation=key[-1], entropy_bits=[c['radiation_entropies'][field][i]['entropy_bits'] for c in cuts])
        if not quantum:
            row['diary'] = key[0]
        paths.append(row)
    assert all(row['entropy_bits'] == paths[0]['entropy_bits'] for row in paths)
    baseline = paths[0]['entropy_bits']
    laws = {name: [] for name in ['true', 'hawking', 'swapped_true']}
    for c in range(n+1):
        for entropy in range(n+1):
            if c == n:
                choices = {name: [c, entropy] for name in laws}
            else:
                choices = dict(true=[c+1, baseline[c+1]], hawking=[c+1, min(entropy+1, n)],
                               swapped_true=[c+1, (baseline[c+1]+1) % (n+1)])
            for name, nxt in choices.items():
                laws[name].append([c, entropy]+nxt)
    scores = []
    for c in range(n+1):
        views = [[c, path['entropy_bits'][c]] for path in paths]
        next_views = [[min(c+1, n), path['entropy_bits'][min(c+1, n)]] for path in paths]
        losses, advice_partitions, fiber = {}, {}, {}
        for name, rows in laws.items():
            table = {(a, b): [cc, ee] for a, b, cc, ee in rows}
            advice = [[view, table[tuple(view)]] for view in views]
            advice_partitions[name] = partitions(advice)
            losses[name] = '0' if all(table[tuple(view)] == nxt for view, nxt in zip(views, next_views)) else 'inf'
            if not quantum:
                fiber[name] = all(len({keys[i][0] for i in group}) <= 1 for group in advice_partitions[name])
        score = dict(clock=c, views=views, next_views=next_views, loss=losses, advice_partitions=advice_partitions)
        if not quantum:
            score['diary_fiber_constant'] = fiber
        scores.append(score)
    return dict(source_variant='conditioned_quantum_formation' if quantum else 'conditioned_classical_catalog',
                paths=paths, laws=laws, cut_scores=scores)


def fixture_expected(spec):
    cuts = [derive_cut(spec, c) for c in range(spec['n']+1)]
    count = 1 << spec['formation_width']
    return dict(spec, catalog_prior=[dict(diary=d, formation=f, mass=str(Fraction(1, 2*count)))
                                    for d in [0, 1] for f in range(count)],
        formation_prior=[dict(formation=f, mass=str(Fraction(1, count))) for f in range(count)],
        cuts=cuts, prediction=dict(classical=prediction(spec, cuts), quantum=prediction(spec, cuts, True)))


def controls(fixtures):
    out = {key: [] for key in ['illegal_diary_advice', 'point_prior', 'law_fix_without_recovery',
                               'terminal_physical_vs_spectral', 'formation_variant_separation']}
    for fixture in fixtures:
        name, n = fixture['id'], fixture['n']
        scores = fixture['prediction']['classical']['cut_scores']
        factorable = scores[0]['diary_fiber_constant']['true']
        prior = fixture['catalog_prior']
        guess, point_label = 0, [0, 0]
        full_success = sum(Fraction(row['mass']) for row in prior if row['diary'] == guess)
        true_table = {(c, entropy): [cc, ee]
                      for c, entropy, cc, ee in fixture['prediction']['classical']['laws']['true']}
        injected = [[view, true_table[tuple(view)], row['diary']]
                    for view, row in zip(scores[0]['views'], prior)]
        injected_groups = partitions(injected)
        injected_factorable = all(len({prior[i]['diary'] for i in group}) == 1 for group in injected_groups)
        injected_success = sum(Fraction(row['mass']) for row, advice in zip(prior, injected)
                               if advice[-1] == row['diary'])
        out['illegal_diary_advice'].append(dict(fixture=name, clock=0,
            legal_advice_diary_factorable=factorable, injected_advice_diary_factorable=injected_factorable,
            constant_guess_full_prior_success=str(full_success), diary_injected_success=str(injected_success)))
        out['point_prior'].append(dict(fixture=name, clock=0, point_label=point_label, constant_guess=guess,
            on_point_success=str(Fraction(int(guess == point_label[0]))), on_full_prior_success=str(full_success),
            full_catalog_radiation_recovery=fixture['cuts'][0]['access_rows'][0]['classical_operational_success']))
        for cut, score in zip(fixture['cuts'], scores):
            if cut['budgets']['operational'] > 0 and score['loss']['hawking'] == 'inf' and score['loss']['true'] == '0':
                out['law_fix_without_recovery'].append(dict(fixture=name, clock=cut['clock'],
                    hawking_loss=score['loss']['hawking'], true_loss=score['loss']['true'], operational_budget=cut['budgets']['operational'],
                    coherent_budget=cut['budgets']['coherent']))
        last = fixture['cuts'][-1]['access_rows'][0]
        originals = {(row['diary'], row['formation']): row['density'] for row in last['classical_conditioned']}
        pair_distinct = originals[0, 0] != originals[1, 0]
        out['terminal_physical_vs_spectral'].append(dict(fixture=name, clock=n,
            radiation_classical_operational=last['classical_operational_success'],
            spectral_diary_factorable=scores[-1]['diary_fiber_constant']['true'],
            physical_diary_pair_distinct=pair_distinct))
        conditioned = fixture['prediction']['quantum']['paths'][0]['entropy_bits']
        average = [cut['radiation_entropies']['quantum_formation_averaged']['entropy_bits'] for cut in fixture['cuts']]
        out['formation_variant_separation'].append(dict(fixture=name,
            conditioned_quantum_entropy_path=conditioned, formation_averaged_quantum_entropy_path=average,
            different=conditioned != average))
    return out


@functools.lru_cache(maxsize=1)
def expected_json():
    source_protocol()
    protocol = strict_load(ROOT/PROTOCOL)
    fixtures = [fixture_expected(spec) for spec in FIXTURES]
    metadata = dict(producer_sha256=sha(ROOT/PRODUCER), protocol_sha256=PROTOCOL_SHA,
        kernel_bundle_sha256=BUNDLE_SHA, arithmetic_source=ARITHMETIC, arithmetic_source_sha256=ARITHMETIC_SHA,
        arithmetic_reuse=protocol['producer_reuse_policy'], independence_claim=protocol['metadata_independence_claim'],
        compiler_invocations=0, scope=protocol['scope'])
    return json.dumps(dict(schema=protocol['artifact_schema'], conventions=protocol['conventions'],
        fixtures=fixtures, controls=controls(fixtures), metadata=metadata), indent=2, sort_keys=True)+'\n'


def expected():
    return strict_parse(expected_json())


def compare(actual, wanted, path='$'):
    need(type(actual) is type(wanted), path, 'incorrect exact JSON type')
    if isinstance(wanted, dict):
        need(set(actual) == set(wanted), path, 'closed object keys')
        for name in wanted:
            compare(actual[name], wanted[name], path+'.'+name)
    elif isinstance(wanted, list):
        need(len(actual) == len(wanted), path, 'incorrect complete list length')
        for i, value in enumerate(wanted):
            compare(actual[i], value, path+'['+str(i)+']')
    else:
        need(actual == wanted, path, 'does not match independent matrix/law reconstruction')


def audit(model):
    source_protocol()
    compare(model, expected())
    return True


def get_path(value, path):
    for key in path:
        value = value[key]
    return value


def set_path(value, path, new):
    for key in path[:-1]:
        value = value[key]
    value[path[-1]] = new


def corruption_cases():
    """Actual scientific factor changes, distinct from JSON syntax guards."""
    cases = []

    def add(name, path, change):
        cases.append((name, path, change))

    root = ('fixtures',)
    add('first_source_H_chronology', root+(1, 'first_word', 0, 0), lambda _: 'x')
    add('emission_exposes_wrong_wire', root+(2, 'emission', 0), lambda _: 0)
    add('unphysical_extra_formation', root+(0, 'formation_width'), lambda _: 1)
    add('prior_loses_normalization', root+(0, 'catalog_prior', 0, 'mass'), lambda _: '1')
    add('conditioning_forged_as_uniform', root+(3, 'formation_prior', 0, 'mass'), lambda _: '1')
    add('initial_cut_executes_future_word', root+(1, 'cuts', 0, 'executed_word'), lambda _: [['h', 0]])
    add('normalized_source_relative_phase', root+(1, 'cuts', 1, 'classical_sources', 0, 'ket', 'numerator', 1, 1), lambda x: -x)
    add('literal_H_denominator_power', root+(3, 'cuts', 1, 'quantum_purified_source', 'hadamard_denominator_power'), lambda x: x-1)
    add('Ref_formation_purification_amplitude', root+(3, 'cuts', 1, 'quantum_purified_source', 'numerator', 0, 2), lambda _: 1)
    ar = root+(3, 'cuts', 1, 'access_rows', 0)
    add('access_to_hole_is_free', ar+('observed', 0), lambda _: 1)
    add('hidden_purifier_erased', ar+('coherent_decoupling', 'complement_order'), lambda x: x[:-1])
    add('Ref_coordinate_forged', ar+('coherent_decoupling', 'kept_order', 0), lambda _: 0)
    add('actual_complement_correlation', ar+('coherent_decoupling', 'actual', 0, 0, 0), lambda x: str(Fraction(x)+Fraction(1, 8)))
    add('target_product_correlation', ar+('coherent_decoupling', 'product', 0, 0, 0), lambda x: str(Fraction(x)+Fraction(1, 8)))
    add('nonzero_defect_hidden', ar+('coherent_decoupling', 'defect_squared_norm'), lambda _: '0')
    add('first_defect_wrong_sign', ar+('coherent_decoupling', 'first_defect', 'difference', 0), lambda x: str(-Fraction(x)))
    add('coherent_false_success', ar+('coherent_success',), lambda _: True)
    add('formation_average_identity_denied', ar+('quantum_formation_average_identity',), lambda _: False)
    add('classical_unknown_formation_density', ar+('classical_conditioned', 1, 'density', 0, 0, 0), lambda x: str(Fraction(x)+Fraction(1, 4)))
    add('averaged_class_density_forged', ar+('classical_averaged', 0, 'density', 0, 0, 0), lambda x: str(Fraction(x)-Fraction(1, 4)))
    add('conditioned_Bell_coherence_forged', ar+('quantum_conditioned_ref_access', 0, 'density', 0, 3, 0), lambda x: str(-Fraction(x)) if x != '0' else '1/2')
    add('averaged_Ref_access_coherence_forged', ar+('quantum_averaged_ref_access', 0, 3, 0), lambda _: '1/2')
    initial = root+(0, 'cuts', 0, 'access_rows', 0)
    add('equal_classical_pair_hidden', initial+('cross_diary_pairs', 0, 'equal'), lambda _: False)
    add('nonorthogonal_classical_pair_hidden', initial+('cross_diary_pairs', 0, 'overlap'), lambda _: '0')
    add('classical_descriptive_false_success', initial+('classical_descriptive_success',), lambda _: True)
    add('classical_operational_false_success', initial+('classical_operational_success',), lambda _: True)
    add('quantum_budget_collapsed_too_early', root+(2, 'cuts', 1, 'budgets', 'coherent'), lambda _: 0)
    add('classical_budget_overcharged', root+(2, 'cuts', 1, 'budgets', 'operational'), lambda _: 1)
    add('minimum_witness_is_illegal', root+(0, 'cuts', 0, 'budgets', 'minimal_interiors', 'coherent', 0, 0), lambda _: 1)
    add('smaller_budget_exclusion_omitted', root+(2, 'cuts', 1, 'budgets', 'excluded_below', 'coherent', 0, 'interiors'), lambda _: [])
    add('conditioned_purity_forged', root+(3, 'cuts', 2, 'radiation_entropies', 'quantum_conditioned', 0, 'purity'), lambda _: '1/4')
    add('conditional_and_averaged_entropy_confused', root+(3, 'cuts', 2, 'radiation_entropies', 'quantum_formation_averaged', 'entropy_bits'), lambda _: 1)
    add('primary_quantum_source_variant_confused', root+(3, 'prediction', 'quantum', 'source_variant'), lambda _: 'formation_average')
    add('true_law_predicts_wrong_entropy', root+(0, 'prediction', 'classical', 'laws', 'true', 0, 3), lambda _: 1)
    add('Hawking_law_installed_as_true', root+(0, 'prediction', 'classical', 'laws', 'hawking', 0, 3), lambda _: 0)
    add('terminal_absorption_broken', root+(0, 'prediction', 'classical', 'laws', 'hawking', 2, 3), lambda _: 1)
    add('loss_infinity_erased', root+(0, 'prediction', 'classical', 'cut_scores', 0, 'loss', 'hawking'), lambda _: '0')
    add('exact_zero_prediction_lost', root+(0, 'prediction', 'classical', 'cut_scores', 0, 'loss', 'true'), lambda _: 'inf')
    add('law_advice_splits_secret_labels', root+(0, 'prediction', 'classical', 'cut_scores', 0, 'advice_partitions', 'true'), lambda _: [[0], [1]])
    add('spectral_diary_factor_forged', root+(0, 'prediction', 'classical', 'cut_scores', 1, 'diary_fiber_constant', 'true'), lambda _: True)
    add('illegal_advice_mislabeled_as_legal', ('controls', 'illegal_diary_advice', 0, 'legal_advice_diary_factorable'), lambda _: True)
    add('point_prior_lifted_to_full_catalog', ('controls', 'point_prior', 0, 'on_full_prior_success'), lambda _: '1')
    add('law_repair_false_interior_collapse', ('controls', 'law_fix_without_recovery', 0, 'operational_budget'), lambda _: 0)
    add('terminal_physical_diary_erased', ('controls', 'terminal_physical_vs_spectral', 0, 'physical_diary_pair_distinct'), lambda _: False)
    add('formation_variant_fence_erased', ('controls', 'formation_variant_separation', 3, 'different'), lambda _: False)
    return cases


def mutation_checks(model):
    audit(model)
    rejected = []
    for name, path, change in corruption_cases():
        mutant = copy.deepcopy(model)
        before = get_path(mutant, path)
        after = change(before)
        need(after != before, '$mutations.'+name, 'no-op scientific corruption')
        set_path(mutant, path, after)
        prefix = '$'+''.join('['+str(key)+']' if type(key) is int else '.'+key for key in path)
        try:
            audit(mutant)
        except AuditError as error:
            message = str(error)
            need(any(message.startswith(prefix+suffix) for suffix in [':', '.', '[']),
                 '$mutations.'+name, 'rejected at an unrelated baseline/authority path: '+message)
            rejected.append(name)
        else:
            raise AuditError('$mutations.'+name+': scientific corruption accepted')
    return rejected


def parser_and_baseline_guards(model):
    audit(model)
    rejected = []
    for name, text in [('duplicate_key', '{"x":0,"x":1}'),
                       ('floating_numeric_token', '{"x":1.0}'), ('nonfinite_constant', '{"x":NaN}')]:
        try:
            strict_parse(text)
        except AuditError:
            rejected.append(name)
        else:
            raise AuditError('$guards.'+name+': unaccepted JSON token was parsed')
    guards = [
        ('boolean_is_not_wire', ('fixtures', 0, 'n'), True),
        ('noncanonical_rational', ('fixtures', 0, 'catalog_prior', 0, 'mass'), '2/4'),
        ('integer_is_not_success_flag', ('fixtures', 0, 'cuts', 0, 'access_rows', 0, 'coherent_success'), 0),
        ('forged_source_authority', ('metadata', 'producer_sha256'), '0'*64),
    ]
    for name, path, value in guards:
        mutant = copy.deepcopy(model)
        set_path(mutant, path, value)
        try:
            audit(mutant)
        except AuditError:
            rejected.append(name)
        else:
            raise AuditError('$guards.'+name+': malformed scientific type/authority accepted')
    for name, modify in [('unknown_object_key', lambda d: d.update(extra_authority=True)),
                          ('missing_scientific_field', lambda d: d['fixtures'][0]['cuts'][0].pop('access_rows'))]:
        mutant = copy.deepcopy(model)
        modify(mutant)
        try:
            audit(mutant)
        except AuditError:
            rejected.append(name)
        else:
            raise AuditError('$guards.'+name+': open scientific schema accepted')
    bad = copy.deepcopy(model)
    bad['metadata']['producer_sha256'] = '0'*64
    try:
        mutation_checks(bad)
    except AuditError as error:
        need(str(error).startswith('$.metadata.producer_sha256:'), '$guards.baseline',
             'mutation API did not reject its supplied corrupt baseline first')
        rejected.append('public_mutation_API_checks_baseline_first')
    else:
        raise AuditError('$guards.baseline: corrupt baseline accepted')
    return rejected


def report(model, mutations, guards):
    rows = [row for f in model['fixtures'] for cut in f['cuts'] for row in cut['access_rows']]
    coverage = dict(fixtures=len(model['fixtures']), cuts=sum(len(f['cuts']) for f in model['fixtures']),
        legal_access_rows=len(rows), classical_access_matrices=sum(len(r['classical_conditioned']) for r in rows),
        conditioned_quantum_reference_access_matrices=sum(len(r['quantum_conditioned_ref_access']) for r in rows))
    need(tuple(coverage.values()) == (4, 11, 24, 62, 31), '$coverage', 'complete independent fixture coverage')
    return dict(schema='p79-independent-two-coordinate-audit-v1', status='PASS',
        auditor_source=str(Path(__file__).relative_to(ROOT)), auditor_sha256=sha(__file__),
        engine_source='review/exploration/P79_TWO_COORD_MATRIX_ENGINE.py',
        engine_sha256=sha(ROOT/'review/exploration/P79_TWO_COORD_MATRIX_ENGINE.py'),
        model_source=MODEL, model_sha256=sha(ROOT/MODEL), source_protocol=source_protocol(),
        arithmetic=dict(library='SymPy', version=s.__version__, exact_field='Q(sqrt(2),i)',
                        producer_or_Gaussian_engine_imported_or_executed=False,
                        normalized_full_native_matrices=True, flatness_earned_before_entropy=True),
        independently_reconstructed=coverage, mathematical_corruptions_rejected=mutations,
        mathematical_corruption_count=len(mutations), parser_and_baseline_guards=guards,
        parser_and_baseline_guard_count=len(guards),
        science_scope='Finite four-source corroboration; generic proof and owned checkpoint are separate.',
        full_goal_complete=False, original_row_complete=False)



# P83 metadata-only expected-value adapter; original scientific functions remain verbatim.
_RAW_EXPECTED = expected
OWNED_PRODUCER = 'src/six_birds_bh/two_coordinate_repair.py'
OWNED_PRODUCER_SHA = 'a0877616c8a10d20a5d84ff0eecc10191f9b5416eea88623e251ad55b0ab1bf0'
def expected_owned():
    need(sha(ROOT/OWNED_PRODUCER) == OWNED_PRODUCER_SHA, '$authority', 'changed owned producer')
    data = copy.deepcopy(_RAW_EXPECTED())
    data['metadata']['producer_sha256'] = OWNED_PRODUCER_SHA
    return data
expected = expected_owned
