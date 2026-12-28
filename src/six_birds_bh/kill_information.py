"""Actual finite observation laws for the frozen paired controls.

Uses the existing exact rational/prime-log KL engine. Observations are derived
from physical densities. Coarse Hawking rows project the fine hypothesis
through CURRENT source fibres; actual future observations never fit that row.
"""
from fractions import Fraction
from itertools import product
import json

import sympy as sp

from .classical_adequacy import read_matrix
from .information import LogValue, audit, conditional_rows, point
from .recovery import scalar


def need(value, message):
    if not value:
        raise ValueError(message)


def key(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'))


def entropy_bin(purity, epsilon, n):
    """floor(-log2(purity)/epsilon) by rational powers, with exact boundaries."""
    p, e = Fraction(purity), Fraction(epsilon)
    need(0 < p <= 1 and e > 0, 'positive physical purity and entropy grid')
    bound = (n * e.denominator) // e.numerator
    return sum(p ** e.denominator <= Fraction(1, 2 ** (e.numerator * j))
               for j in range(1, bound + 1))


def observe(clock, row, view, n):
    t, kind = clock['time'], view['kind']
    if kind == 'constant':
        return 0
    if kind == 'density_exact':
        return dict(clock=t, density=row['radiation_density'])
    epsilon = view.get('epsilon', view.get('base_epsilon', '1'))
    value = entropy_bin(row['purity'], epsilon, n)
    if kind == 'entropy_without_clock':
        return value
    if kind in ('entropy_grid', 'entropy_with_clock'):
        return [t, value]
    need(kind == 'pauli_local', 'declared finite observation kind')
    rho = read_matrix(row['radiation_density'])
    r, ell = len(clock['radiation']), view['ell']
    local = dict(i=sp.eye(2), x=sp.Matrix([[0, 1], [1, 0]]),
                 y=sp.Matrix([[0, -sp.I], [sp.I, 0]]), z=sp.diag(1, -1))
    expectations = []
    for word in product(('i', 'x', 'y', 'z'), repeat=r):
        if not 1 <= sum(letter != 'i' for letter in word) <= ell:
            continue
        operator = sp.ones(1, 1)
        for letter in reversed(word):
            operator = sp.kronecker_product(operator, local[letter])
        value_exact = sp.simplify(sp.trace(rho * operator))
        need(sp.simplify(sp.im(value_exact)) == 0, 'Hermitian local expectation is real')
        expectations.append(dict(word=list(word), value=scalar(value_exact)))
    return dict(clock=t, entropy_bin=value, pauli_expectations=expectations)


def view_alphabet(physics, view):
    n, kind = physics['n'], view['kind']
    if kind in ('entropy_grid', 'entropy_with_clock', 'entropy_without_clock'):
        e = Fraction(view.get('epsilon', '1'))
        bound = n * e.denominator // e.numerator
        if kind == 'entropy_without_clock':
            return list(range(bound + 1))
        return [[t, j] for t in range(n + 1) for j in range(bound + 1)]
    observed = {key(observe(c, row, view, n)): observe(c, row, view, n)
                for c in physics['clocks'] for row in c['conditioned']}
    return [observed[k] for k in sorted(observed)]


def log_zero(value):
    return not value['infinite'] and not value['log_prime_coefficients']


def log_object(value):
    return LogValue(infinite=True) if value['infinite'] else LogValue(tuple(
        (int(p), Fraction(c)) for p, c in sorted(
            value['log_prime_coefficients'].items(), key=lambda item: int(item[0]))))


def typing(result):
    intrinsic = not log_zero(result['intrinsic_deficit'])
    mis = not log_zero(result['misspecification'])
    return ('hiddenness_and_misspecification' if intrinsic and mis else
            'hiddenness_only' if intrinsic else 'misspecification_only' if mis else 'exact')


def information_record(physics, view, clock_law):
    n, alphabet = physics['n'], view_alphabet(physics, view)
    ids = {key(label): i for i, label in enumerate(alphabet)}
    size = len(alphabet)
    samples, weights, current, futures, proposed = [], [], [], [], []
    need(sum(Fraction(v['weight']) for v in clock_law) == 1, 'normalized actual clock law')
    hawking = view['kind'] == 'entropy_grid'
    for atom in clock_law:
        t = atom['time']
        now, following = physics['clocks'][t:t + 2]
        need(now['time'] == t and following['time'] == t + 1, 'actual emission transition')
        for row, later in zip(now['conditioned'], following['conditioned'], strict=True):
            need((row['diary'], row['formation_label'], row['weight']) ==
                 (later['diary'], later['formation_label'], later['weight']), 'same source retained')
            weight = Fraction(atom['weight']) * Fraction(row['weight'])
            y = ids[key(observe(now, row, view, n))]
            z = ids[key(observe(following, later, view, n))]
            sample = dict(time=t, diary=row['diary'], formation_label=row['formation_label'],
                          weight=str(weight), current=y, next=z)
            if hawking:
                predicted = [t + 1, entropy_bin(Fraction(row['purity']) / 2, view['epsilon'], n)]
                h = ids[key(predicted)]
                sample['hypothesis_next'] = h
                proposed.append(h)
            samples.append(sample)
            weights.append(weight)
            current.append(y)
            futures.append(point(size, z))
    need(sum(weights) == 1, 'full source/clock probability retained')
    marginal, rows = conditional_rows(weights, current, futures, size)
    # Unreached rows have an explicit identity extension. No uniqueness there
    # is inferred from the supported-row return.
    star = [rows[i] if marginal[i] else point(size, i) for i in range(size)]
    optimal = audit(weights, current, futures, star)
    result = dict(case_id=physics['id'], view=view, clock_law=clock_law,
                  alphabet=alphabet, samples=samples, star_audit=optimal,
                  hawking_audit=None, regularized_audit=None, regularization=None,
                  typing=typing(optimal), intrinsic_zero=log_zero(optimal['intrinsic_deficit']))
    if not hawking:
        return result
    _, prospective = conditional_rows(weights, current, [point(size, h) for h in proposed], size)
    e = Fraction(view['epsilon'])
    bound = n * e.denominator // e.numerator
    total = []
    smooth = []
    eta = Fraction(1, 8)
    for i, (t, j) in enumerate(alphabet):
        if t == n:
            row = point(size, i)
            regularized = row
        else:
            # A declared representative extension only on unsupported rows.
            next_bin = min(bound, j + e.denominator // e.numerator)
            row = prospective[i] if marginal[i] else point(size, ids[key([t + 1, next_bin])])
            regularized = tuple((1 - eta) * row[z] +
                                (eta / (bound + 1) if label[0] == t + 1 else 0)
                                for z, label in enumerate(alphabet))
        total.append(row)
        smooth.append(regularized)
    original = audit(weights, current, futures, total)
    regularized = audit(weights, current, futures, smooth)
    baseline = LogValue.log(1 - eta + eta / (bound + 1)).scale(-1)
    excess = log_object(regularized['predictive_loss']) + baseline.scale(-1)
    result.update(hawking_audit=original, regularized_audit=regularized,
                  regularization=dict(eta=str(eta), next_clock_bins=bound + 1,
                                      baseline=baseline.json(), excess_loss=excess.json()),
                  typing=typing(original))
    return result


def build_information(physics_packets, analysis):
    """Only the frozen analysis specification is read; expectations are absent."""
    packets = {p['id']: p for p in physics_packets}
    result = []
    for packet in physics_packets:
        for t in range(packet['n']):
            result.append(information_record(packet, dict(kind='entropy_grid', epsilon='1'),
                                             [dict(time=t, weight='1')]))
    for spec in analysis['additional_views']:
        view = {k: v for k, v in spec.items() if k != 'case'}
        packet = packets[spec['case']]
        for t in range(packet['n']):
            result.append(information_record(packet, view, [dict(time=t, weight='1')]))
    probe = analysis['clock_probe']
    packet = packets[probe['case']]
    for kind in probe['views']:
        result.append(information_record(packet, dict(kind=kind, epsilon='1'), probe['clock_law']))
    return result
