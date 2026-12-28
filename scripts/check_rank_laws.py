#!/usr/bin/env python3
"""Independent Source-defined rank/fit/time audit; Root alone runs this file.

The optimized profiles require their prior independent budget validation.
Here their exact source is joined, their witnesses are rechecked, and NEW
rank-law outputs are audited. Supported ranks use coefficient CONSTRAINT
rows, not the producer's elimination of restricted generator columns.
Signed operator images and small certificate primitives reuse the earlier
independent checkers; this is not a second authorship vote on those sources.
No rank/budget producer or paired-kernel implementation is imported.
"""
import hashlib
import json
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_ensemble_models import alphabet
from check_budget_profiles import (require, keys, natural, naturals, read_json,
                                   signed_columns, constraint_rows, base_constraints,
                                   in_span, check_positive, SCOPE as OPTIMIZED_SCOPE,
                                   CONVENTIONS as OPTIMIZED_CONVENTIONS)

ROOT = Path(__file__).resolve().parents[1]
MODEL = 'certificates/recovery/rank_v1/models.json'
OPTIMIZED = 'certificates/recovery/optimized_v1/models.json'
ENSEMBLE = 'certificates/ensemble_v1/models.json'
NAMES = ('descriptive', 'operational_classical', 'operational_coherent')
SCOPE = ('Qualified finite128-index empirical rank/budget/linear/order tests; '
         'analytic uniform-channel1/9 law kept separate')
CONVENTIONS = dict(pure_rank='ALL transported initial Z generators; baseline V|0>',
                   conditioned_quantum_rank='NONdiary initial Z; formation conditioned',
                   common_blank_rank='BLANK initial Z only; physical D/F both mixed',
                   linear_curve='max(0,intercept-time); positive clocks only',
                   tolerance='one entropy/access qubit uniformly across positive clocks',
                   ties='smallest integer intercept; same offset for whole trajectory/cohort',
                   saturation='first pure-baseline entropy >= n-time-1; not Page/maxmix')
FIT_SCOPE = 'one intercept fixed across positive clocks; candidate domain0..n; smallest-intercept ties'


def same(actual, expected, where):
    """Exact finite scientific values, including bool/int distinction."""
    require(type(actual) is type(expected), where + ': type')
    if isinstance(expected, dict):
        keys(actual, expected, where)
        for name in expected:
            same(actual[name], expected[name], where + '/' + name)
    elif isinstance(expected, list):
        require(len(actual) == len(expected), where + ': length')
        for value, target in zip(actual, expected, strict=True):
            same(value, target, where)
    else:
        require(actual == expected, where)


def digest_text(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None,
            'full SHA256 text')


def supported_nullity(n, columns, generators, access):
    """Kernel dimension in GENERATOR-COEFFICIENT space via outside-wire rows."""
    pivots = {}
    outside = set(range(n)) - set(access)
    for wire in sorted(outside):
        for coordinate in (wire, n + wire):
            row = {j for j, q in enumerate(generators) if (columns[n + q] >> coordinate) & 1}
            while row:
                pivot = min(row)
                if pivot in pivots:
                    row.symmetric_difference_update(pivots[pivot])
                else:
                    pivots[pivot] = row
                    break
    return len(generators) - len(pivots)


def check_access(record, n, m, k, columns, access):
    access = sorted(access)
    pure = supported_nullity(n, columns, list(range(n)), access)
    conditioned = supported_nullity(n, columns, list(range(m, n)), access)
    blank = supported_nullity(n, columns, list(range(m + k, n)), access)
    size = len(access)
    lower = max(0, 2 * size - n)
    require(lower <= pure <= size and 0 <= blank <= conditioned <= pure,
            'actual-access pure bound and nested distinct source subgroups')
    expected = dict(access=access, size=size,
                    pure_baseline=dict(rank=pure, entropy_bits=size - pure,
                                       universal_lower=lower, excess=pure - lower),
                    conditioned_quantum=dict(rank=conditioned, entropy_bits=size - conditioned),
                    common_blank=dict(rank=blank, mixed_diary_formation_entropy_bits=size - blank))
    same(record, expected, 'actual source/access supported ranks')
    return pure, conditioned, blank


def fit_table(curves, n):
    """Recount positive-clock observations, then score every candidate."""
    observations = [Counter(curve[t] for curve in curves) for t in range(1, n + 1)]
    candidates = []
    for a in range(n + 1):
        signed, total = [], 0
        for t, values in enumerate(observations, start=1):
            predicted = a - t if a > t else 0
            residual = Counter({b - predicted: count for b, count in values.items()})
            signed.append([[difference, count] for difference, count in sorted(residual.items())])
            total += sum(abs(difference) * count for difference, count in residual.items())
        errors = Counter()
        for curve in curves:
            largest = 0
            for t in range(1, n + 1):
                predicted = a - t if a > t else 0
                largest = max(largest, abs(curve[t] - predicted))
            errors[largest] += 1
        candidates.append(dict(intercept=a, delta=a - (n + 1) // 2,
                               total_l1=total, linf=max(errors, default=0),
                               exact_profiles=errors[0],
                               profile_linf_counts=[errors[j] for j in range(n + 1)],
                               signed_residual_counts=signed))
    l1 = min(range(n + 1), key=lambda a: (candidates[a]['total_l1'], a))
    linf = min(range(n + 1), key=lambda a: (candidates[a]['linf'], a))
    return dict(candidates=candidates, chosen_l1_intercept=l1, chosen_linf_intercept=linf,
                feasible_single_intercepts=[a for a in range(n + 1) if candidates[a]['linf'] <= 1],
                declared_uniform_error_bits=1, scope=FIT_SCOPE)


def trajectory_fit(curve, n):
    scores = fit_table([curve], n)
    return dict(chosen_l1_intercept=scores['chosen_l1_intercept'],
                chosen_linf_intercept=scores['chosen_linf_intercept'],
                minimum_l1=scores['candidates'][scores['chosen_l1_intercept']]['total_l1'],
                minimum_linf=scores['candidates'][scores['chosen_linf_intercept']]['linf'],
                feasible_intercepts=scores['feasible_single_intercepts'])


def original_saturation(entropies, n):
    return next(t for t, entropy in enumerate(entropies) if entropy >= n - t - 1)


def check_cohort(data, source, n, m, k, regime, frames):
    keys(data, ('n', 'm', 'k', 'regime', 'members', 'joint_rank_budget_counts',
                'joint_recovery_saturation_counts', 'cohort_linear_fit',
                'profiles_with_some_tolerance_one_fit', 'empirical_denominator'), 'rank cohort')
    for name, value in [('n', n), ('m', m), ('k', k), ('regime', regime), ('empirical_denominator', 128)]:
        same(data[name], value, 'rank cohort ' + name)
    for name, value in [('n', n), ('m', m), ('k', k), ('regime', regime),
                        ('sample_size', 128), ('empirical_denominator', 128)]:
        same(source[name], value, 'accepted budget cohort ' + name)
    same(source['formation'], 'uniform unknown formation; coherent criterion retains inaccessible E_F',
         'accepted unknown-formation source')
    require(type(data['members']) is list and len(data['members']) == 128 and
            type(source['profiles']) is list and len(source['profiles']) == 128, 'all128 source/member indices')
    identity = [1 << q for q in range(2 * n)]
    joint_rank = [Counter() for _ in range(n + 1)]
    joint_times, curves, some_fits = Counter(), {name: [] for name in NAMES}, {name: 0 for name in NAMES}
    for i, (member, profile) in enumerate(zip(data['members'], source['profiles'], strict=True)):
        keys(member, ('schedule_index', 'clocks', 'recovery_times', 'classical_saturation_time',
                      'early_classical', 'early_coherent_vs_classical_saturation', 'trajectory_linear_fit'), 'member')
        same(member['schedule_index'], i, 'rank index')
        same(profile['schedule_index'], i, 'budget index')
        same(profile['next_schedule_index'], i, 'retained same-word index')
        require(type(member['clocks']) is list and len(member['clocks']) == n + 1 and
                type(profile['clocks']) is list and len(profile['clocks']) == n + 1, 'all clocks, including original zero')
        entropies, member_curves = [], {name: [] for name in NAMES}
        for t, (row, budget) in enumerate(zip(member['clocks'], profile['clocks'], strict=True)):
            keys(row, ('time', 'radiation', 'witness_access'), 'rank clock')
            same(row['time'], t, 'rank clock order')
            same(budget['time'], t, 'accepted budget clock order')
            same(budget['radiation'], list(range(t)), 'actual radiation chart')
            same(budget['active'], list(range(t, n)), 'actual active-wire chart')
            columns = identity if t == 0 else frames[i]
            ranks = check_access(row['radiation'], n, m, k, columns, list(range(t)))
            entropies.append(t - ranks[0])
            keys(row['witness_access'], ('classical', 'coherent'), 'both selected access witnesses')
            keys(budget['minima'], NAMES, 'three accepted minima')
            minima = []
            for name in NAMES:
                minima.append(natural(budget['minima'][name], n - t + 1, 'accepted budget bound'))
                member_curves[name].append(minima[-1])
            require(minima[0] == minima[1] <= minima[2], 'accepted primary source ordering')
            for name, coherent, b in [('classical', False, minima[1]), ('coherent', True, minima[2])]:
                mask = check_positive(budget['witnesses'][name], coherent, n, m, k, columns,
                                      list(range(t, n)), list(range(t)), b)
                access = list(range(t)) + [q for j, q in enumerate(range(t, n)) if (mask >> j) & 1]
                check_access(row['witness_access'][name], n, m, k, columns, access)
            joint_rank[t][ranks + tuple(minima)] += 1
            if t == 0:
                require(minima == [m, m, m], 'actual before-word initial budgets')
        times = tuple(next(t for t, b in enumerate(member_curves[name]) if b == 0) for name in NAMES)
        expected_times = dict(zip(NAMES, times))
        same(profile['collapse_times'], expected_times, 'accepted actual FIRST-zero fields')
        same(member['recovery_times'], expected_times, 'same member recovery-time join')
        require(times[0] == times[1] <= times[2], 'three recovery-time order')
        saturation = original_saturation(entropies, n)
        same(member['classical_saturation_time'], saturation, 'actual classical entropy saturation')
        same(member['early_classical'], times[1] < saturation, 'actual early classical event')
        # A deliberately named cross-source comparison, NOT quantum saturation.
        same(member['early_coherent_vs_classical_saturation'], times[2] < saturation,
             'coherent recovery vs CLASSICAL saturation diagnostic')
        joint_times[times + (saturation,)] += 1
        keys(member['trajectory_linear_fit'], NAMES, 'three trajectory fits')
        for name in NAMES:
            expected = trajectory_fit(member_curves[name], n)
            same(member['trajectory_linear_fit'][name], expected, 'all-clock single-trajectory fit')
            some_fits[name] += bool(expected['feasible_intercepts'])
            curves[name].append(member_curves[name])
    expected_joint = [dict(time=t, bins=[dict(ranks_and_budgets=list(v), count=count)
                                        for v, count in sorted(counts.items())])
                      for t, counts in enumerate(joint_rank)]
    same(data['joint_rank_budget_counts'], expected_joint, 'all same-index rank/budget fibres')
    same(data['joint_recovery_saturation_counts'],
         [dict(times=list(v), count=count) for v, count in sorted(joint_times.items())],
         'all same-index recovery/saturation fibres')
    keys(data['cohort_linear_fit'], NAMES, 'three cohort fits')
    for name in NAMES:
        same(data['cohort_linear_fit'][name], fit_table(curves[name], n),
             'all candidates/positive-clock scores/ties/EXISTS common intercept')
    same(data['profiles_with_some_tolerance_one_fit'], some_fits,
         'FORALL member EXISTS intercept count, distinct from common intercept feasibility')
    return 128


def transported(columns, v):
    output = 0
    while v:
        bit = v & -v
        output ^= columns[bit.bit_length() - 1]
        v ^= bit
    return output


def check_k0_correction(correction, axis, n, columns, t):
    natural(correction, 1 << (n - 1), 'k0 blank-Z correction')
    v = 1 << axis
    for j in range(n - 1):
        if (correction >> j) & 1:
            v ^= 1 << (n + 1 + j)
    output = transported(columns, v)
    outside = ((1 << n) - 1) ^ ((1 << t) - 1)
    require(((output | (output >> n)) & outside) == 0, 'k0 actual positive axis support')


def check_k0_bad(v, classical, n, columns, t):
    natural(v, 1 << (2 * n), 'k0 negative input label')
    require((v & (((1 << n) - 1) ^ 1)) == 0, 'k0 bad input preserves ALL blank X zeros')
    output = transported(columns, v)
    access = (1 << t) - 1
    require(((output | (output >> n)) & access) == 0, 'k0 bad input has zero actual accessible output')
    require(bool(v & 1) if classical else bool((v | (v >> n)) & 1), 'k0 bad diary coordinate')


def check_k0(data, n, frames):
    keys(data, ('m', 'k', 'members', 'empirical_denominator', 'early_classical_count',
                'successful_prehalf_count'), 'k0 radiation-only cohort')
    same(data['m'], 1, 'k0 one diary')
    same(data['k'], 0, 'k0 NO formation (not k1 reuse)')
    same(data['empirical_denominator'], 128, 'k0 finite word denominator')
    require(type(data['members']) is list and len(data['members']) == 128, 'k0 all128 words')
    identity = [1 << q for q in range(2 * n)]
    early_count = prehalf_count = cells = 0
    for i, member in enumerate(data['members']):
        keys(member, ('schedule_index', 'clocks', 'recovery_times', 'classical_saturation_time',
                      'early_classical', 'successful_at_prehalf_cut'), 'k0 member')
        same(member['schedule_index'], i, 'k0 retained word index')
        require(type(member['clocks']) is list and len(member['clocks']) == n + 1, 'k0 all clocks')
        classical_flags, coherent_flags, entropies = [], [], []
        for t, row in enumerate(member['clocks']):
            columns = identity if t == 0 else frames[i]
            outputs = constraint_rows(n, columns)
            basis = base_constraints(n, 1, 0, outputs, list(range(t)))
            classical = in_span(basis, 1)
            coherent = classical and in_span(basis, 1 << n)
            fields = ['time', 'classical_success', 'coherent_success', 'radiation']
            fields += ['classical_z_correction'] if classical else ['classical_bad_input']
            fields += ['coherent_z_correction', 'coherent_x_correction'] if coherent else ['coherent_bad_input']
            keys(row, fields, 'k0 success-dependent exact certificate fields')
            same(row['time'], t, 'k0 original clock')
            same(row['classical_success'], classical, 'k0 classical independent row span')
            same(row['coherent_success'], coherent, 'k0 coherent independent row span')
            ranks = check_access(row['radiation'], n, 1, 0, columns, list(range(t)))
            entropies.append(t - ranks[0])
            if classical:
                check_k0_correction(row['classical_z_correction'], n, n, columns, t)
            else:
                check_k0_bad(row['classical_bad_input'], True, n, columns, t)
            if coherent:
                check_k0_correction(row['coherent_z_correction'], n, n, columns, t)
                check_k0_correction(row['coherent_x_correction'], 0, n, columns, t)
            else:
                check_k0_bad(row['coherent_bad_input'], False, n, columns, t)
            classical_flags.append(classical)
            coherent_flags.append(coherent)
            cells += 1
        tc, tq = classical_flags.index(True), coherent_flags.index(True)
        require(tc <= tq and all(classical_flags[tc:]) and all(coherent_flags[tq:]), 'k0 first-zero/order/persistence')
        same(member['recovery_times'], dict(descriptive=tc, operational_classical=tc, operational_coherent=tq),
             'k0 three actual FIRST-zero times')
        ts = original_saturation(entropies, n)
        require(ts >= n // 2, 'k0 actual classical saturation lower bound')
        same(member['classical_saturation_time'], ts, 'k0 actual classical saturation')
        early = tc < ts
        prehalf = classical_flags[n // 2 - 1]
        same(member['early_classical'], early, 'k0 actual early event')
        same(member['successful_at_prehalf_cut'], prehalf, 'k0 exact prehalf cut event')
        require(not prehalf or early, 'k0 supported-prehalf event implies actual early event')
        early_count += early
        prehalf_count += prehalf
    same(data['early_classical_count'], early_count, 'exact k0 early-event fibre count')
    same(data['successful_prehalf_count'], prehalf_count, 'exact k0 prehalf fibre count')
    return cells


def check_payload(data, optimized, ensemble, optimized_sha256, ensemble_sha256):
    """Bounded in-memory scientific entry for Root corruption tests.

    Hash arguments describe the supplied INPUT files, not the tested output.
    Prior optimized-profile validation is required, not repeated here.
    """
    keys(data, ('schema_version', 'scope', 'optimized_source', 'conventions', 'experiments'), 'rank payload')
    same(data['schema_version'], 1, 'rank schema')
    same(data['scope'], SCOPE, 'qualified finite-law scope')
    same(data['conventions'], CONVENTIONS, 'source/fit/time meanings')
    keys(optimized, ('schema_version', 'scope', 'source_ensemble', 'conventions', 'experiments'),
         'accepted optimized input schema')
    same(optimized['schema_version'], 1, 'accepted optimized schema version')
    same(optimized['scope'], OPTIMIZED_SCOPE, 'accepted optimized scope')
    same(optimized['conventions'], OPTIMIZED_CONVENTIONS, 'accepted optimized input conventions')
    digest_text(optimized_sha256)
    digest_text(ensemble_sha256)
    same(data['optimized_source'], dict(path=OPTIMIZED, sha256=optimized_sha256), 'exact optimized input')
    same(optimized['source_ensemble'], dict(path=ENSEMBLE, sha256=ensemble_sha256), 'retained original input join')
    require(type(data['experiments']) is list and len(data['experiments']) == 3 and
            type(optimized['experiments']) is list and len(optimized['experiments']) == 3 and
            type(ensemble['experiments']) is list and len(ensemble['experiments']) == 3, 'all3 n values')
    profiles = k0_cells = 0
    for n, result, base, retained in zip((8, 10, 12), data['experiments'], optimized['experiments'],
                                        ensemble['experiments'], strict=True):
        keys(result, ('n', 'cohorts', 'k0_radiation_only', 'analytic_uniform_channel_bound'), 'rank experiment')
        for value in (result['n'], base['n'], retained['n']):
            same(value, n, 'same n across all sources')
        gates = alphabet(n)
        same(retained['gate_alphabet'], gates, 'actual retained alphabet')
        same(retained['sample_size'], 128, 'all128 retained words')
        same(retained['word_length'], 8 * n * n, 'literal finite word length')
        same(retained['seed'], 20261023 + n, 'retained PRNG label, not IID certificate')
        require(type(retained['words']) is list and len(retained['words']) == 128 and
                type(base['frames']) is list and len(base['frames']) == 128, 'all128 signed frames')
        frames = []
        for indices, frame in zip(retained['words'], base['frames'], strict=True):
            naturals(indices, 8 * n * n, len(gates), 'actual retained word indices')
            columns, phases = signed_columns(n, [gates[j] for j in indices])
            same(frame, dict(packed_columns=columns, phase_columns=phases), 'independent full signed operator images')
            frames.append(columns)
        require(type(result['cohorts']) is list and len(result['cohorts']) == 4 and
                type(base['cohorts']) is list and len(base['cohorts']) == 4, 'all4 original cohorts')
        parameters = [(m, k, regime) for m in (1, 2) for regime, k in [('low', 1), ('extensive', n // 2)]]
        for cohort, source, (m, k, regime) in zip(result['cohorts'], base['cohorts'], parameters, strict=True):
            profiles += check_cohort(cohort, source, n, m, k, regime, frames)
        k0_cells += check_k0(result['k0_radiation_only'], n, frames)
        x = 1 << n
        same(result['analytic_uniform_channel_bound'],
             dict(cut=n // 2 - 1, finite_lower=str(Fraction((x - 4) * (x + 2), 9 * (x * x - 1))),
                  explicit_error_lower=str(Fraction(1, 9) - Fraction(1, x)), asymptotic_lower='1/9',
                  law='actual uniform physical normalizer channel/shrinking-hole suffix law',
                  empirical_word_panel_is_this_law=False),
             'distinct analytic-law rational bounds; NO comparison to empirical word frequencies')
    require(profiles == 1536 and k0_cells == 4224, 'complete profile/radiation-only coverage')
    return dict(original_profiles=profiles, k0_profiles=384, k0_radiation_cells=k0_cells,
                signed_word_frames=384, coefficient_constraint_rank_returns=True,
                all_candidate_fit_scores=True, empirical_joint_fibres=True,
                analytic_and_empirical_laws_distinct=True)


def checked_manifest(path, source_names, artifact):
    manifest = read_json(ROOT / path)
    keys(manifest, ('sources', 'artifacts'), 'manifest')
    keys(manifest['sources'], source_names, 'exact manifest source domain')
    keys(manifest['artifacts'], (artifact,), 'exact manifest artifact domain')
    for domain in ('sources', 'artifacts'):
        for name, digest in manifest[domain].items():
            digest_text(digest)
            require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, 'full source/artifact SHA: ' + name)
    return manifest


def main():
    rank_manifest = checked_manifest('certificates/recovery/rank_v1/manifest.json',
        ('scripts/run_rank_laws.py', 'src/six_birds_bh/rank_laws.py',
         'src/six_birds_bh/budget_profiles.py', 'src/six_birds_bh/stabilizer.py', OPTIMIZED,
         'certificates/recovery/optimized_v1/manifest.json', ENSEMBLE, 'certificates/ensemble_v1/manifest.json'), MODEL)
    optimized_manifest = checked_manifest('certificates/recovery/optimized_v1/manifest.json',
        ('scripts/run_budget_profiles.py', 'src/six_birds_bh/budget_profiles.py',
         'src/six_birds_bh/stabilizer.py', ENSEMBLE, 'certificates/ensemble_v1/manifest.json'), OPTIMIZED)
    ensemble_manifest = checked_manifest('certificates/ensemble_v1/manifest.json',
        ('scripts/run_ensemble_models.py', 'src/six_birds_bh/ensembles.py',
         'src/six_birds_bh/stabilizer.py', 'src/six_birds_bh/circuits.py',
         'src/six_birds_bh/information.py'), ENSEMBLE)
    same(rank_manifest['sources'][OPTIMIZED], optimized_manifest['artifacts'][OPTIMIZED], 'optimized manifest join')
    same(rank_manifest['sources'][ENSEMBLE], optimized_manifest['sources'][ENSEMBLE], 'retained input joins')
    same(rank_manifest['sources'][ENSEMBLE], ensemble_manifest['artifacts'][ENSEMBLE], 'ensemble manifest join')
    result = check_payload(read_json(ROOT / MODEL), read_json(ROOT / OPTIMIZED), read_json(ROOT / ENSEMBLE),
                           rank_manifest['sources'][OPTIMIZED], rank_manifest['sources'][ENSEMBLE])
    print('PASS qualified empirical rank/linear/order check:', json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
