"""A.6 costs on each fixed, source-bound evaporation experiment.

The schedule index is never averaged out here. The separately exported
ensemble conditional rows retain their own intrinsic deficit.
"""
from fractions import Fraction

from .information import LogValue


def cost_palette(n, eta):
    eta = Fraction(eta)
    if not 0 < eta < 1:
        raise ValueError('regularization must lie strictly between zero and one')
    match = LogValue.log(1 - eta + eta / (n + 1)).scale(-1)
    miss = LogValue.log(Fraction(n + 1) / eta)
    return {
        'zero': LogValue().json(),
        'infinite': LogValue(infinite=True).json(),
        'regularized_match': match.json(),
        'regularized_mismatch': miss.json(),
        'regularized_excess': (miss + match.scale(-1)).json(),
    }


def point_record(actual, predicted, substrate):
    mismatch = [t for t, (a, p) in enumerate(zip(actual, predicted, strict=True)) if a != p]
    costs = ['infinite' if a != p else 'zero'
             for a, p in zip(actual, predicted, strict=True)]
    return dict(predicted_next_entropy=predicted, mismatch_times=mismatch,
                intrinsic_deficit=['zero'] * len(actual),
                misspecification=costs, predictive_loss=costs.copy(),
                substrate=substrate)


def instance_ledger(n, m, instance, eta=Fraction(1, 4)):
    s = instance['entropy_bits']
    if len(s) != n + 1 or s[0] != 0 or any(type(x) is not int or not 0 <= x <= t
                                           for t, x in enumerate(s)):
        raise ValueError('not an exact radiation-entropy trajectory')
    actual = s[1:] + [s[-1]]
    h = [min(s[t] + 1, n) for t in range(n)] + [s[-1]]
    island = [min(n, t + 1, n - t - 1 + m) for t in range(n)] + [s[-1]]
    original = dict(name='original unitary evaporation', changed=False,
                    discarded_emitted_qubits=0, prepared_mixed_qubits=0)
    hawking = point_record(actual, h, original)
    smoothed = {
        'eta': str(Fraction(eta)),
        'mismatch_times': hawking['mismatch_times'].copy(),
        'intrinsic_deficit': ['zero'] * (n + 1),
        'misspecification': ['regularized_mismatch' if t in hawking['mismatch_times']
                            else 'regularized_match' for t in range(n)] + ['zero'],
        'regularization_baseline': ['regularized_match'] * n + ['zero'],
        'excess_above_baseline': ['regularized_excess' if t in hawking['mismatch_times']
                                else 'zero' for t in range(n)] + ['zero'],
        'substrate': original,
    }
    smoothed['predictive_loss'] = smoothed['misspecification'].copy()
    remnants = []
    for r in range(n + 1):
        cutoff = n - r
        predicted = [h[t] if t < cutoff else s[t] for t in range(n)] + [s[-1]]
        record = point_record(actual, predicted, original)
        record.update(r=r, cutoff=cutoff,
                      before_cut_mismatches=[t for t in record['mismatch_times'] if t < cutoff],
                      frozen_part_mismatches=[t for t in record['mismatch_times'] if cutoff <= t < n],
                      interpretation='macro kernel on the original substrate; no physical remnant added')
        remnants.append(record)
    return dict(schedule_index=instance['schedule_index'],
                next_schedule_index=instance['next_schedule_index'],
                entropy_bits=s, actual_next_entropy=actual,
                maximal_mixedness_cuts=[t for t in range(n + 1) if s[t] == t],
                hawking=hawking, hawking_regularized=smoothed,
                island=point_record(actual, island, original), remnants=remnants,
                nonunitary_hawking_table='experiment.nonunitary_hawking')


def experiment_ledger(experiment, eta=Fraction(1, 4)):
    n = experiment['n']
    s = list(range(n + 1))
    actual = s[1:] + [n]
    changed = dict(name='emitted-qubit replacement evaporation', changed=True,
                   discarded_emitted_qubits_by_clock=s,
                   prepared_mixed_qubits_by_clock=s,
                   primitive='trace emitted qubit; prepare fresh I/2; retain old radiation',
                   unitary=False,
                   energy_or_minimal_environment_cost_claimed=False)
    hawking = [min(value + 1, n) for value in s[:-1]] + [s[-1]]
    dagger = point_record(actual, hawking, changed)
    dagger.update(entropy_bits=s, maximal_mixedness_cuts=s,
                  applicability='same original hole-local words, followed by replacement at every emission')
    return dict(n=n, sample_size=experiment['sample_size'],
                cost_palette=cost_palette(n, eta), nonunitary_hawking=dagger,
                branches=[dict(quantum_diary=b['quantum_diary'], m=b['m'], k=b['k'],
                               formation_conditioned=b['formation_conditioned'],
                               fixed_catalog_intrinsic_deficit='zero by catalog spectral invariance',
                               instances=[instance_ledger(n, int(b['quantum_diary']), i, eta)
                                          for i in b['instances']])
                          for b in experiment['branches']])
