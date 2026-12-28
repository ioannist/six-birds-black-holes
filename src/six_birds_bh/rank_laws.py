"""Same-source rank, optimized-budget, linear-residual and ordering readouts."""
from collections import Counter
from fractions import Fraction

from .budget_profiles import rank, restrict_wire

NAMES = ('descriptive', 'operational_classical', 'operational_coherent')


def supported_rank(n, columns, generators, access):
    outside = ((1 << n) - 1) ^ sum(1 << q for q in access)
    return len(generators) - rank(columns[n + q] & (outside | (outside << n))
                                  for q in generators)


def access_record(n, m, k, columns, access):
    access = sorted(access)
    c = len(access)
    pure = supported_rank(n, columns, list(range(n)), access)
    conditioned = supported_rank(n, columns, list(range(m, n)), access)
    common = supported_rank(n, columns, list(range(m + k, n)), access)
    lower = max(0, 2 * c - n)
    if not 0 <= common <= conditioned <= pure <= c or pure < lower:
        raise AssertionError('source rank/purity bounds failed')
    return dict(access=access, size=c,
                pure_baseline=dict(rank=pure, entropy_bits=c - pure,
                                   universal_lower=lower, excess=pure - lower),
                conditioned_quantum=dict(rank=conditioned, entropy_bits=c - conditioned),
                common_blank=dict(rank=common, mixed_diary_formation_entropy_bits=c - common))


def fit_scores(curves, n):
    """One intercept per whole positive-clock trajectory or whole cohort."""
    candidates = []
    for a in range(n + 1):
        residuals = [[b[t] - max(0, a - t) for t in range(1, n + 1)] for b in curves]
        l1 = [sum(map(abs, row)) for row in residuals]
        linf = [max(map(abs, row), default=0) for row in residuals]
        candidates.append(dict(intercept=a, delta=a - (n + 1) // 2,
                               total_l1=sum(l1), linf=max(linf, default=0),
                               exact_profiles=sum(v == 0 for v in linf),
                               profile_linf_counts=[sum(v == j for v in linf) for j in range(n + 1)],
                               signed_residual_counts=[
                                   [[value, count] for value, count in sorted(
                                       Counter(row[t - 1] for row in residuals).items())]
                                   for t in range(1, n + 1)]))
    return dict(candidates=candidates,
                chosen_l1_intercept=min(candidates, key=lambda x: (x['total_l1'], x['intercept']))['intercept'],
                chosen_linf_intercept=min(candidates, key=lambda x: (x['linf'], x['intercept']))['intercept'],
                feasible_single_intercepts=[x['intercept'] for x in candidates if x['linf'] <= 1],
                declared_uniform_error_bits=1,
                scope='one intercept fixed across positive clocks; candidate domain0..n; smallest-intercept ties')


def trajectory_fit(curve, n):
    scores = fit_scores([curve], n)
    return dict(chosen_l1_intercept=scores['chosen_l1_intercept'],
                chosen_linf_intercept=scores['chosen_linf_intercept'],
                minimum_l1=min(s['total_l1'] for s in scores['candidates']),
                minimum_linf=min(s['linf'] for s in scores['candidates']),
                feasible_intercepts=scores['feasible_single_intercepts'])


def cohort_record(cohort, frames):
    n, m, k = cohort['n'], cohort['m'], cohort['k']
    members = []
    joint_rank = [Counter() for _ in range(n + 1)]
    joint_times = Counter()
    curves = {name: [] for name in NAMES}
    identity = [1 << j for j in range(2 * n)]
    for profile in cohort['profiles']:
        i = profile['schedule_index']
        clocks = []
        for t, budget in enumerate(profile['clocks']):
            columns = identity if t == 0 else frames[i]['packed_columns']
            radiation = list(range(t))
            radiation_record = access_record(n, m, k, columns, radiation)
            witnesses = {}
            for name in ('classical', 'coherent'):
                mask = budget['witnesses'][name]['interior_mask']
                access = radiation + [q for j, q in enumerate(range(t, n)) if mask & (1 << j)]
                witnesses[name] = access_record(n, m, k, columns, access)
            clocks.append(dict(time=t, radiation=radiation_record, witness_access=witnesses))
            joint_rank[t][(radiation_record['pure_baseline']['rank'],
                           radiation_record['conditioned_quantum']['rank'],
                           radiation_record['common_blank']['rank'],
                           *(budget['minima'][name] for name in NAMES))] += 1
        saturation = next(t for t, row in enumerate(clocks)
                          if row['radiation']['pure_baseline']['entropy_bits'] >= n - t - 1)
        times = tuple(profile['collapse_times'][name] for name in NAMES)
        joint_times[times + (saturation,)] += 1
        fits = {}
        for name in NAMES:
            curve = [row['minima'][name] for row in profile['clocks']]
            curves[name].append(curve)
            fits[name] = trajectory_fit(curve, n)
        members.append(dict(schedule_index=i, clocks=clocks,
                            recovery_times=profile['collapse_times'], classical_saturation_time=saturation,
                            early_classical=times[1] < saturation,
                            early_coherent_vs_classical_saturation=times[2] < saturation,
                            trajectory_linear_fit=fits))
    return dict(n=n, m=m, k=k, regime=cohort['regime'], members=members,
                joint_rank_budget_counts=[dict(time=t, bins=[dict(ranks_and_budgets=list(v), count=c)
                                                           for v, c in sorted(hist.items())])
                                          for t, hist in enumerate(joint_rank)],
                joint_recovery_saturation_counts=[dict(times=list(v), count=c)
                                                   for v, c in sorted(joint_times.items())],
                cohort_linear_fit={name: fit_scores(curves[name], n) for name in NAMES},
                profiles_with_some_tolerance_one_fit={name: sum(bool(p['trajectory_linear_fit'][name]['feasible_intercepts'])
                                                               for p in members) for name in NAMES},
                empirical_denominator=128)


def correction_span(n, columns):
    span = [0]
    for j in range(1, n):
        span += [v ^ columns[n + j] for v in span]
    return span


def radiation_only(n, frame, i):
    identity = [1 << j for j in range(2 * n)]
    span = correction_span(n, frame['packed_columns'])
    clocks = []
    for t in range(n + 1):
        columns = identity if t == 0 else frame['packed_columns']
        basis = ((1, columns[0]),) + tuple((1 << (n + j), columns[n + j]) for j in range(n))
        for q in range(t):
            basis = restrict_wire(basis, q, n)
        classical = all(not (v & 1) for v, _ in basis)
        coherent = classical and all(not ((v >> n) & 1) for v, _ in basis)
        outside = ((1 << n) - 1) ^ ((1 << t) - 1)
        options = [0] if t == 0 else span
        def correction(axis):
            return next(c for c, delta in enumerate(options)
                        if not (((columns[axis] ^ delta) | ((columns[axis] ^ delta) >> n)) & outside))
        record = dict(time=t, classical_success=classical, coherent_success=coherent,
                      radiation=access_record(n, 1, 0, columns, list(range(t))))
        if classical:
            record['classical_z_correction'] = correction(n)
        else:
            record['classical_bad_input'] = next(v for v, _ in basis if v & 1)
        if coherent:
            record['coherent_z_correction'] = correction(n)
            record['coherent_x_correction'] = correction(0)
        else:
            record['coherent_bad_input'] = next(v for v, _ in basis if (v | (v >> n)) & 1)
        clocks.append(record)
    tc = next(row['time'] for row in clocks if row['classical_success'])
    tq = next(row['time'] for row in clocks if row['coherent_success'])
    ts = next(row['time'] for row in clocks
              if row['radiation']['pure_baseline']['entropy_bits'] >= n - row['time'] - 1)
    return dict(schedule_index=i, clocks=clocks,
                recovery_times=dict(descriptive=tc, operational_classical=tc, operational_coherent=tq),
                classical_saturation_time=ts, early_classical=tc < ts,
                successful_at_prehalf_cut=clocks[n // 2 - 1]['classical_success'])


def experiment(data):
    n, frames = data['n'], data['frames']
    k0 = [radiation_only(n, f, i) for i, f in enumerate(frames)]
    x = 2 ** n
    bound = Fraction((x - 4) * (x + 2), 9 * (x * x - 1))
    return dict(n=n, cohorts=[cohort_record(c, frames) for c in data['cohorts']],
                k0_radiation_only=dict(m=1, k=0, members=k0, empirical_denominator=128,
                                      early_classical_count=sum(p['early_classical'] for p in k0),
                                      successful_prehalf_count=sum(p['successful_at_prehalf_cut'] for p in k0)),
                analytic_uniform_channel_bound=dict(cut=n // 2 - 1, finite_lower=str(bound),
                                                     explicit_error_lower=str(Fraction(1, 9) - Fraction(1, 2 ** n)),
                                                     asymptotic_lower='1/9',
                                                     law='actual uniform physical normalizer channel/shrinking-hole suffix law',
                                                     empirical_word_panel_is_this_law=False))
