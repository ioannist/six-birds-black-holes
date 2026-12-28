#!/usr/bin/env python3
"""Independent actual-density/two-time-law check for the frozen P5 panel.

No new producer or its audit is imported. Pauli coordinates use sparse bit
action, entropy bins use integer binary search, and losses use the pooled
joint table. The old independent checker validates exact prime-log readouts.
This module only supplies checking functions; the parent owns provenance/run.
"""
from fractions import Fraction
import json

import sympy as sp

from check_coherent_models import read_matrix
from check_information_models import decode_log, symbolic_equal


def require(test, message):
    if not test:
        raise ValueError(message)


def same(actual, expected, where):
    require(type(actual) is type(expected), where + ': exact JSON type')
    if type(expected) is dict:
        require(actual.keys() == expected.keys(), where + ': closed fields')
        for name in expected:
            same(actual[name], expected[name], where + '/' + name)
    elif type(expected) is list:
        require(len(actual) == len(expected), where + ': full ordered list')
        for a, b in zip(actual, expected, strict=True):
            same(a, b, where)
    else:
        require(actual == expected, where)


def rational(text):
    require(type(text) is str, 'rational string')
    value = Fraction(text)
    require(str(value) == text, 'canonical rational')
    return value


def symrat(value):
    value = Fraction(value)
    return sp.Rational(value.numerator, value.denominator)


def scalar_json(value):
    """Recover rational coordinates by the sqrt(2) field involution."""
    value = sp.simplify(value)
    coefficients = []
    for component in (sp.re(value), sp.im(value)):
        component = sp.expand(sp.radsimp(sp.simplify(component)))
        conjugate = component.xreplace({sp.sqrt(2): -sp.sqrt(2)})
        a = sp.simplify((component + conjugate) / 2)
        b = sp.simplify((component - conjugate) / (2 * sp.sqrt(2)))
        require(a.is_Rational is True and b.is_Rational is True,
                'actual observation stays in Q(sqrt(2),i)')
        coefficients.extend((a, b))
    a, b, c, d = coefficients
    require(sp.simplify(value - a - b * sp.sqrt(2) - sp.I * (c + d * sp.sqrt(2))) == 0,
            'complete complex scalar coordinates')
    return [str(q) for q in coefficients]


def matrix_json(matrix):
    return [[scalar_json(matrix[i, j]) for j in range(matrix.cols)] for i in range(matrix.rows)]


def label_key(label):
    return json.dumps(label, sort_keys=True, separators=(',', ':'))


def actual_radiation(clock, row):
    width = len(clock['radiation'])
    rho = read_matrix(row['radiation_density'], 1 << width, 1 << width)
    require(rho == rho.conjugate().T and sp.trace(rho) == 1, 'actual radiation density')
    purity = sp.simplify(sp.trace(rho * rho))
    require(purity.is_Rational is True and 0 < purity <= 1, 'actual rational radiation purity')
    p = Fraction(int(purity.p), int(purity.q))
    same(row['purity'], str(p), 'density-derived purity')
    return rho, p


def entropy_cell(purity, epsilon, n):
    """Largest j with p^b * 2^(a*j) <= 1, for epsilon=a/b."""
    p, e = Fraction(purity), Fraction(epsilon)
    require(0 < p <= 1 and e > 0, 'physical purity and positive grid')
    lo, hi = 0, n * e.denominator // e.numerator
    left, right = p.numerator ** e.denominator, p.denominator ** e.denominator
    while lo < hi:
        middle = (lo + hi + 1) // 2
        if left * (1 << (e.numerator * middle)) <= right:
            lo = middle
        else:
            hi = middle - 1
    return lo


def local_coordinates(rho, width, ell):
    """Tr(rho P) by P|b> = i^ny (-1)^<z,b> |b xor x>."""
    result = []
    letters = ('i', 'x', 'y', 'z')
    for encoded in range(4 ** width):
        word = [letters[(encoded // (4 ** (width - q - 1))) % 4] for q in range(width)]
        if not 1 <= sum(letter != 'i' for letter in word) <= ell:
            continue
        xmask = sum(1 << q for q, letter in enumerate(word) if letter in ('x', 'y'))
        zmask = sum(1 << q for q, letter in enumerate(word) if letter in ('z', 'y'))
        phase = sp.I ** word.count('y')
        expectation = sp.simplify(sum(rho[b, b ^ xmask] * phase *
                                     (-1) ** ((b & zmask).bit_count())
                                     for b in range(1 << width)))
        require(sp.simplify(sp.im(expectation)) == 0, 'actual Hermitian Pauli expectation')
        result.append(dict(word=word, value=scalar_json(expectation)))
    return result


def observation(clock, row, view, n):
    rho, purity = actual_radiation(clock, row)
    kind, t = view['kind'], clock['time']
    if kind == 'constant':
        return 0
    if kind == 'density_exact':
        return dict(clock=t, density=matrix_json(rho))
    epsilon = view.get('epsilon', view.get('base_epsilon', '1'))
    cell = entropy_cell(purity, rational(epsilon), n)
    if kind == 'entropy_without_clock':
        return cell
    if kind in ('entropy_grid', 'entropy_with_clock'):
        return [t, cell]
    require(kind == 'pauli_local', 'known frozen observation')
    return dict(clock=t, entropy_bin=cell,
                pauli_expectations=local_coordinates(rho, len(clock['radiation']), view['ell']))


def alphabet_and_observations(physics, view):
    n = physics['n']
    require(type(n) is int and 1 <= n <= 3, 'declared finite physical scope')
    same([c['time'] for c in physics['clocks']], list(range(n + 1)), 'all physical clocks')
    cohort = [(r['diary'], r['formation_label'], r['weight'])
              for r in physics['clocks'][0]['conditioned']]
    observed = []
    for clock in physics['clocks']:
        require([(r['diary'], r['formation_label'], r['weight']) for r in clock['conditioned']] == cohort,
                'same complete source cohort at every clock')
        observed.append([observation(clock, row, view, n) for row in clock['conditioned']])
    if view['kind'] in ('entropy_grid', 'entropy_with_clock', 'entropy_without_clock'):
        e = rational(view.get('epsilon', '1'))
        bound = n * e.denominator // e.numerator
        alphabet = (list(range(bound + 1)) if view['kind'] == 'entropy_without_clock' else
                    [[t, j] for t in range(n + 1) for j in range(bound + 1)])
    else:
        by_key = {label_key(label): label for rows in observed for label in rows}
        alphabet = [by_key[k] for k in sorted(by_key)]
    return alphabet, observed


def delta(size, at):
    return tuple(Fraction(int(i == at)) for i in range(size))


def pooled(weights, current, future, size):
    joint = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for weight, y, z in zip(weights, current, future, strict=True):
        joint[y][z] += weight
    marginal = tuple(sum(row) for row in joint)
    conditional = tuple(tuple(q / total for q in row) if total else delta(size, 0)
                        for row, total in zip(joint, marginal, strict=True))
    return joint, marginal, conditional


def joint_metrics(joint, marginal, kernel):
    loss, intrinsic, misspecification = sp.Integer(0), sp.Integer(0), sp.Integer(0)
    for y, row in enumerate(joint):
        for z, mass in enumerate(row):
            if not mass:
                continue
            weight = symrat(mass)
            conditional = mass / marginal[y]
            intrinsic += weight * sp.log(1 / symrat(conditional))
            if kernel[y][z] == 0:
                loss = misspecification = sp.oo
            else:
                loss += weight * sp.log(1 / symrat(kernel[y][z]))
                misspecification += weight * sp.log(symrat(conditional / kernel[y][z]))
    require(symbolic_equal(loss, intrinsic + misspecification), 'independent two-term joint-law identity')
    return dict(predictive_loss=loss, intrinsic_deficit=intrinsic, misspecification=misspecification)


def check_log(actual, expected, where):
    require(type(actual) is dict and type(actual.get('infinite')) is bool, where + ': log schema')
    if actual['infinite']:
        require(set(actual) == {'infinite'}, where + ': infinity carries no terms')
    else:
        require(set(actual) == {'infinite', 'log_prime_coefficients'} and
                type(actual['log_prime_coefficients']) is dict, where + ': finite log fields')
        for p, coefficient in actual['log_prime_coefficients'].items():
            require(type(p) is str and rational(coefficient) != 0, where + ': canonical nonzero coefficient')
    require(symbolic_equal(decode_log(actual), expected), where + ': exact positive-rational log product')


def check_audit(actual, weights, current, future, kernel, size, where):
    require(type(actual) is dict and set(actual) == {
        'weights', 'observations', 'micro_rows', 'kernel', 'marginal', 'conditional_rows',
        'predictive_loss', 'intrinsic_deficit', 'misspecification'}, where + ': closed audit')
    joint, marginal, conditional = pooled(weights, current, future, size)
    expected = dict(weights=[str(q) for q in weights], observations=current,
                    micro_rows=[[str(q) for q in delta(size, z)] for z in future],
                    kernel=[[str(q) for q in row] for row in kernel],
                    marginal=[str(q) for q in marginal],
                    conditional_rows=[[str(q) for q in row] for row in conditional])
    for name, value in expected.items():
        same(actual[name], value, where + '/' + name)
    require(all(len(row) == size and min(row) >= 0 and sum(row) == 1 for row in kernel),
            where + ': total nonnegative kernel')
    metrics = joint_metrics(joint, marginal, kernel)
    for name, value in metrics.items():
        check_log(actual[name], value, where + '/' + name)
    return metrics


def metric_zero(value):
    return symbolic_equal(value, sp.Integer(0))


def metric_typing(metrics):
    hidden = not metric_zero(metrics['intrinsic_deficit'])
    wrong = not metric_zero(metrics['misspecification'])
    return ('hiddenness_and_misspecification' if hidden and wrong else
            'hiddenness_only' if hidden else 'misspecification_only' if wrong else 'exact')


def check_information_record(physics, view, clock_law, record):
    """Check one complete declared record, including its unsupported rows."""
    require(type(record) is dict and set(record) == {
        'case_id', 'view', 'clock_law', 'alphabet', 'samples', 'star_audit', 'hawking_audit',
        'regularized_audit', 'regularization', 'typing', 'intrinsic_zero'}, 'closed information record')
    same(record['case_id'], physics['id'], 'actual case')
    same(record['view'], view, 'declared view')
    same(record['clock_law'], clock_law, 'same clock prior')
    alphabet, observations = alphabet_and_observations(physics, view)
    same(record['alphabet'], alphabet, 'fixed complete future alphabet')
    ids = {label_key(label): i for i, label in enumerate(alphabet)}
    size, n = len(alphabet), physics['n']
    weights, current, future, hypothesis_data, samples = [], [], [], [], []
    require(sum(rational(atom['weight']) for atom in clock_law) == 1, 'normalized clock law')
    hawking = view['kind'] == 'entropy_grid'
    for atom in clock_law:
        t, clock_weight = atom['time'], rational(atom['weight'])
        require(type(t) is int and 0 <= t < n and clock_weight >= 0, 'supported emitting clock atom')
        now, later = physics['clocks'][t], physics['clocks'][t + 1]
        for index, source in enumerate(now['conditioned']):
            weight = clock_weight * rational(source['weight'])
            require(weight >= 0, 'nonnegative actual source mass')
            y, z = ids[label_key(observations[t][index])], ids[label_key(observations[t + 1][index])]
            sample = dict(time=t, diary=source['diary'], formation_label=source['formation_label'],
                          weight=str(weight), current=y, next=z)
            if hawking:
                # The hypothesis path deliberately has NO later density/outcome input.
                _, p = actual_radiation(now, source)
                h = ids[label_key([t + 1, entropy_cell(p / 2, rational(view['epsilon']), n)])]
                sample['hypothesis_next'] = h
                hypothesis_data.append((weight, y, h))
            samples.append(sample)
            weights.append(weight)
            current.append(y)
            future.append(z)
    require(bool(weights) and sum(weights) == 1, 'complete normalized source/clock law')
    same(record['samples'], samples, 'all actual weighted two-time records')
    _, marginal, conditional = pooled(weights, current, future, size)
    star = tuple(conditional[i] if marginal[i] else delta(size, i) for i in range(size))
    optimal = check_audit(record['star_audit'], weights, current, future, star, size, 'actual Kstar')
    same(record['intrinsic_zero'], metric_zero(optimal['intrinsic_deficit']), 'exact intrinsic zero')
    if not hawking:
        for field in ('hawking_audit', 'regularized_audit', 'regularization'):
            same(record[field], None, 'no Hawking on non-entropy view/' + field)
        same(record['typing'], metric_typing(optimal), 'actual non-Hawking typing')
        return dict(samples=len(samples), alphabet=size)
    e, eta = rational(view['epsilon']), Fraction(1, 8)
    bound = n * e.denominator // e.numerator
    predicted_mass = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for weight, y, h in hypothesis_data:
        predicted_mass[y][h] += weight
    predicted_current = tuple(sum(row) for row in predicted_mass)
    require(predicted_current == marginal, 'hypothesis uses the same current law')
    kernel, smooth = [], []
    for i, (t, j) in enumerate(alphabet):
        if t == n:
            row = delta(size, i)
            smoothed = row
        else:
            representative = min(bound, (j * e.numerator + e.denominator) // e.numerator)
            row = (tuple(q / predicted_current[i] for q in predicted_mass[i]) if predicted_current[i] else
                   delta(size, ids[label_key([t + 1, representative])]))
            smoothed = tuple((1 - eta) * row[z] +
                             (eta / (bound + 1) if label[0] == t + 1 else 0)
                             for z, label in enumerate(alphabet))
        kernel.append(row)
        smooth.append(smoothed)
    original = check_audit(record['hawking_audit'], weights, current, future, kernel, size,
                           'current-source projected Hawking')
    regularized = check_audit(record['regularized_audit'], weights, current, future, smooth, size,
                              'clock-preserving regularized Hawking')
    regularization = record['regularization']
    require(type(regularization) is dict and set(regularization) == {
        'eta', 'next_clock_bins', 'baseline', 'excess_loss'}, 'closed regularization readout')
    same(regularization['eta'], str(eta), 'fixed declared eta')
    same(regularization['next_clock_bins'], bound + 1, 'all grid bins, not just reached bins')
    baseline = -sp.log(symrat(1 - eta + eta / (bound + 1)))
    check_log(regularization['baseline'], baseline, 'point-row regularization baseline')
    check_log(regularization['excess_loss'], regularized['predictive_loss'] - baseline,
              'regularized predictive excess, not macro KL')
    same(record['typing'], metric_typing(original), 'actual raw Hawking typing')
    return dict(samples=len(samples), alphabet=size)


def check_information(physics_packets, analysis, records):
    """Check the complete ordered information cohort prescribed by analysis."""
    require(type(records) is list, 'complete ordered information records')
    packets = {packet['id']: packet for packet in physics_packets}
    require(len(packets) == len(physics_packets), 'unique physical cases')
    expected = []
    for packet in physics_packets:
        for t in range(packet['n']):
            expected.append((packet, dict(kind='entropy_grid', epsilon='1'), [dict(time=t, weight='1')]))
    for spec in analysis['additional_views']:
        packet = packets[spec['case']]
        view = {name: value for name, value in spec.items() if name != 'case'}
        for t in range(packet['n']):
            expected.append((packet, view, [dict(time=t, weight='1')]))
    probe = analysis['clock_probe']
    for kind in probe['views']:
        expected.append((packets[probe['case']], dict(kind=kind, epsilon='1'), probe['clock_law']))
    require(len(records) == len(expected), 'every and only declared information record')
    samples = 0
    for (physics, view, clock_law), record in zip(expected, records, strict=True):
        samples += check_information_record(physics, view, clock_law, record)['samples']
    return dict(information_records=len(expected), information_samples=samples,
                independent_joint_laws=True, current_source_only_hawking=True)
