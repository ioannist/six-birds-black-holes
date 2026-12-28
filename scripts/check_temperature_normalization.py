#!/usr/bin/env python3
"""Independently reconstruct the finite normalization/units certificate.

No producer imports. Rational and symbolic identities prove equality; strict
inequalities use the validated real-number enclosures, never formal inequality
of two distinct symbolic expressions.
"""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import itertools
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT/'bridges/temperature/normalization/CONTRACT.json'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def rational(s):
    need(isinstance(s, str), 'rational must be a string')
    x = Q(s)
    need(str(x) == s, 'noncanonical rational')
    return x


def monomial(v):
    need(isinstance(v, list) and len(v) == 3, 'monomial shape')
    c = rational(v[0])
    need(c > 0 and type(v[1]) is int and type(v[2]) is int, 'positive monomial')
    return c, v[1], v[2]


def multiply(a, b):
    return a[0]*b[0], a[1]+b[1], a[2]+b[2]


def quotient(a, b):
    return a[0]/b[0], a[1]-b[1], a[2]-b[2]


def form(v):
    need(isinstance(v, list) and len(v) == 4, 'linear form shape')
    return tuple(map(rational, v))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def as_form(m):
    c, l, p = m
    positions = {(1, 0): 0, (0, 1): 2, (0, 0): 3}
    need((l, p) in positions, 'monomial is not a supported linear form')
    v = [Q(0)]*4
    v[positions[l, p]] = c
    return tuple(v)


def mono_bounds(m, logs):
    c, l, p = m
    low = high = c
    for exponent, pair in [(l, logs['2']), (p, (Q(3), Q(4)))]:
        left, right = pair
        if exponent < 0:
            left, right = right, left
        low *= left**exponent
        high *= right**exponent
    return low, high


def form_bounds(v, logs):
    low = high = v[3]
    for c, bounds in zip(v[:3], [logs['2'], logs['3'], (Q(3), Q(4))]):
        a, b = bounds if c >= 0 else bounds[::-1]
        low += c*a
        high += c*b
    return low, high


def check_root(pair, square_interval):
    low, high = map(rational, pair)
    left, right = square_interval
    step = Q(1, 2**80)
    need(0 < low < high and low*low <= left <= right <= high*high, 'sqrt enclosure')
    need((low+step)**2 > left and (high-step)**2 <= right, 'sqrt grid adjacency')
    need((low/step).denominator == (high/step).denominator == 1, 'sqrt grid')
    return low, high


def check_logs(data):
    need(data['log_terms'] == 14 and data['sqrt_grid_bits'] == 80, 'precision protocol')
    need(data['pi_bounds'] == ['3', '4'], 'established pi bounds')
    logs = {}
    for x in [2, 3]:
        z = Q(x-1, x+1)
        z2, power, total = z*z, z, Q(0)
        for odd in range(1, 28, 2):
            total += 2*power/odd
            power *= z2
        lower, upper = map(rational, data['log_bounds'][str(x)])
        need(lower == total and upper-lower == 2*power/(29*(1-z2)), 'log series/remainder')
        need(0 < lower < upper, 'positive log enclosure')
        logs[str(x)] = lower, upper
    need(logs['2'][1] < 1 < logs['3'][0], 'log inequalities')
    return logs


def audit(data):
    contract = json.loads(CONTRACT.read_text())
    protocol = contract['frozen_exact_model_protocol']
    need(data['schema'] == 'bh-temperature-normalization-v1', 'schema')
    need(data['scope'] == 'relative_conditional_normalization_not_absolute_C4', 'scope')
    need(data['parent_evidence'] == contract['parent_evidence'], 'frozen parent identities')
    for item in data['parent_evidence']:
        need(hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest() == item['sha256'],
             'current accepted parent identity')
    logs = check_logs(data)
    need(len(data['families']) == len(protocol['families']) == 6, 'family coverage')
    by_name, state_count, states, edges = {}, 0, 0, 0
    for f, spec in zip(data['families'], protocol['families']):
        for key in ['name', 'role', 'a', 'D', 'unit_hawking_match']:
            need(f[key] == spec[key], 'frozen family parameter '+key)
        need(f['charge'] == f['angular_momentum'] == '0', 'neutral fixed charges')
        a = monomial(f['a']); d = f['D']
        need(type(d) is int and d in [1, 3], 'positive controlled degeneracy')
        slope = quotient((Q(1), 1, 0), a)
        need(monomial(f['slope']) == slope, 'source slope from counts/area')
        need(len(f['rows']) == 3 and len(f['edges']) == 2, 'shell/edge coverage')
        for row, n in zip(f['rows'], [1, 2, 3]):
            need(row['n'] == n, 'source shell index')
            actual = {(j, bits) for j in range(d)
                      for bits in itertools.product([0, 1], repeat=n)}
            encoded = [(v[0], tuple(v[1])) for v in row['catalog']]
            need(len(encoded) == len(actual) and len(set(encoded)) == len(encoded)
                 and set(encoded) == actual, 'actual product catalog')
            weights = list(map(rational, row['density_diagonal']))
            size = len(actual)
            need(len(weights) == size and all(w == Q(1, size) for w in weights)
                 and sum(weights) == 1, 'normalized uniform diagonal density')
            # Its eigenvalues are 1/size. -sum p*log(p)=log(size);
            # factor the ACTUAL dimension to identify the natural-log entropy.
            remaining, e2, e3 = size, 0, 0
            while remaining % 2 == 0:
                remaining //= 2; e2 += 1
            while remaining % 3 == 0:
                remaining //= 3; e3 += 1
            need(remaining == 1 and e2 == n and e3 == int(d == 3), 'dimension factorization')
            s = (Q(e2), Q(e3), Q(0), Q(0))
            need(form(row['entropy']) == s, 'entropy from actual eigenvalues')
            area = multiply(a, (Q(n), 0, 0))
            need(monomial(row['area']) == area, 'independent area readout')
            mass2 = quotient(area, (Q(16), 0, 1))
            need(monomial(row['mass_squared']) == mass2, 'independent Schwarzschild mass')
            check_root(row['mass_enclosure'], mono_bounds(mass2, logs))
            ref = add(s, scale(-1, as_form(multiply(slope, area))))
            need(form(row['reference_constant']) == ref == (0, int(d == 3), 0, 0),
                 'actual reference subtraction')
            state_count += 1; states += size
        for e, lo, hi in zip(f['edges'], f['rows'], f['rows'][1:]):
            need((e['lower_n'], e['upper_n']) == (lo['n'], hi['n']), 'actual adjacent edge')
            ds = add(form(hi['entropy']), scale(-1, form(lo['entropy'])))
            need(form(e['entropy_difference']) == ds == (1, 0, 0, 0), 'actual entropy increment')
            need(monomial(e['area_difference']) == a, 'actual area increment')
            dm2 = quotient(a, (Q(16), 0, 1))
            need(monomial(e['mass_squared_difference']) == dm2, 'mass-square increment')
            # beta/(8*pi*Mmid) = DeltaS/(4*pi*Delta(M^2)). Both
            # actual masses are positive, and the enclosure proves DeltaM>0.
            ratio = quotient((Q(1), 1, 0), multiply((Q(4), 0, 1), dm2))
            need(monomial(e['beta_over_8pi_midpoint']) == ratio, 'finite midpoint normalization')
            ml, mu = list(map(rational, lo['mass_enclosure'])), list(map(rational, hi['mass_enclosure']))
            need(0 < mu[0]-ml[1] <= mu[1]-ml[0], 'actual positive mass increment')
            enclosure = tuple(map(rational, e['finite_beta_enclosure']))
            need(enclosure == (logs['2'][0]/(mu[1]-ml[0]), logs['2'][1]/(mu[0]-ml[1])),
                 'actual finite entropy/mass quotient enclosure')
            if f['unit_hawking_match']:
                need(ratio == (1, 0, 0), 'conditional exact quarter match')
            else:
                need(mono_bounds(ratio, logs)[1] < 1, 'rigorous wrong-coefficient control')
            edges += 1
        by_name[f['name']] = f
    need(len(data['unit_fixtures']) == len(protocol['unit_fixtures']) == 3, 'unit coverage')
    unit_rows = 0
    for u, spec in zip(data['unit_fixtures'], protocol['unit_fixtures']):
        for key in spec:
            need(u[key] == spec[key], 'frozen unit fixture '+key)
        need(u['role'] == 'conditional_hypothesis_fixture_not_C4_delivery', 'unit scope')
        c, alpha, mu, sigma, g, hbar, offset = (rational(u[k]) for k in
            ['c', 'alpha', 'mu', 'sigma', 'G', 'hbar', 'offset'])
        need(min(c, alpha, mu, sigma, g, hbar) > 0, 'positive units')
        need(alpha == g*g*mu*mu, 'area/mass unit relation')
        slope, target = sigma/(alpha*c), 1/(4*g*hbar)
        need(rational(u['physical_slope']) == slope == rational(u['external_slope']) == target,
             'source versus external coefficient')
        need(rational(u['beta_over_pi_Mphys']) == 32*sigma/(c*mu*mu)
             == rational(u['target_beta_over_pi_Mphys']) == 8*g/hbar, 'physical beta conversion')
        need(len(u['rows']) == 3, 'unit source points')
        for row, n in zip(u['rows'], [1, 2, 3]):
            need(row['n'] == n, 'unit shell index')
            source = form(by_name['original_a4pi']['rows'][n-1]['entropy'])
            need(form(row['source_entropy']) == source, 'same actual source counts')
            pa = (alpha*c*n, 1, 0); pm2 = (mu*mu*c*n/16, 1, -1)
            need(monomial(row['physical_area']) == pa
                 and monomial(row['physical_mass_squared']) == pm2, 'physical readouts')
            need(multiply((16*g*g, 0, 1), pm2) == pa, 'physical geometry')
            recognized = add(scale(sigma, source), (0, 0, 0, offset))
            external = add(scale(target, as_form(pa)), (0, 0, 0, offset))
            need(form(row['recognized_entropy']) == recognized
                 == form(row['external_entropy']) == external, 'two-shell recognition/law fixture')
            need(form(row['reference_constant']) == add(external, scale(-target, as_form(pa)))
                 == (0, 0, 0, offset), 'external reference constant')
            unit_rows += 1
    controls = data['controls']
    names = ['degeneracy_reference', 'one_reference_masks_wrong_slope',
             'coefficient_without_geometry', 'missing_mass_argument_conversion',
             'bits_need_nats', 'zero_mass_hides_coefficient', 'empty_catalog',
             'lower_endpoint_correction', 'finite_points_do_not_fix_curve']
    need([c['name'] for c in controls] == names, 'control coverage')
    c = controls[0]
    need(c['source'] == 'original_a4pi' and c['changed'] == 'changed_degeneracy_a4pi', 'degeneracy pair')
    old, new = by_name[c['source']], by_name[c['changed']]
    for r, s in zip(old['rows'], new['rows']):
        need(add(form(s['entropy']), scale(-1, form(r['entropy'])))
             == form(c['entropy_shift']) == (0, 1, 0, 0), 'changed actual entropy baseline')
    need([e['beta_over_8pi_midpoint'] for e in old['edges']]
         == [e['beta_over_8pi_midpoint'] for e in new['edges']], 'same temperature')
    c = controls[1]
    need(c['reference_n'] == 1 and c['next_n'] == 2, 'reference control points')
    wrong_refs = [add(form(r['entropy']), scale(-Q(1, 4), as_form(monomial(r['area']))))
                  for r in old['rows']]
    need(list(map(form, c['wrong_quarter_constants'])) == wrong_refs, 'wrong-coefficient reference values')
    residual = add(wrong_refs[1], scale(-1, wrong_refs[0]))
    need(form(c['next_shell_residual']) == residual and form_bounds(residual, logs)[1] < 0,
         'one-reference masking fails at next actual shell')
    c = controls[2]
    v, alpha, mu, sigma, g, hbar = (rational(c[k]) for k in ['c', 'alpha', 'mu', 'sigma', 'G', 'hbar'])
    need((v, alpha, mu, sigma, g, hbar) == (2, 2, 1, 1, 1, 1), 'geometry ablation source')
    need(rational(c['physical_slope']) == sigma/(alpha*v) == 1/(4*g*hbar), 'quarter coefficient survives')
    need(c['geometry_matches'] is False and alpha != g*g*mu*mu, 'actual missing geometry premise')
    need(rational(c['beta_over_pi_Mphys']) == 32*sigma/(v*mu*mu)
         != rational(c['target']) == 8*g/hbar, 'actual beta failure without geometry')
    c = controls[3]; u = data['unit_fixtures'][1]
    need(c['unit_fixture'] == u['name'], 'mass-conversion control')
    v, mu, sigma = [rational(u[k]) for k in ['c', 'mu', 'sigma']]
    need(rational(c['incorrect_beta_over_pi_Mphys']) == 32*sigma/(v*mu)
         != rational(c['correct_beta_over_pi_Mphys']) == 32*sigma/(v*mu*mu), 'missing argument conversion')
    c = controls[4]
    need(list(map(rational, c['bits'])) == [1, 2, 3], 'bit values')
    need(list(map(form, c['converted_entropy'])) == [form(r['entropy']) for r in old['rows']], 'nats conversion')
    need(monomial(c['wrong_to_correct_slope']) == (1, -1, 0)
         and mono_bounds((1, -1, 0), logs)[0] > 1, 'wrong log-unit slope')
    c = controls[5]; lam = rational(c['lambda_value'])
    need(lam == Q(1, 2) and rational(c['beta_at_zero']) == rational(c['target_at_zero']) == 0,
         'zero-mass equality')
    need(rational(c['beta_over_pi_at_mass_one']) == 32*lam
         != rational(c['target_over_pi_at_mass_one']) == 8, 'positive mass identifies coefficient')
    c = controls[6]
    need(c['D'] == 0 and c['n'] == 1 and c['catalog'] == c['density_diagonal'] == [], 'empty source')
    need(rational(c['trace']) == sum(map(rational, c['density_diagonal'])) == 0 != 1, 'unnormalized empty source')
    c = controls[7]; need(c['n'] == 1, 'lower-end shell')
    left, right = check_root(c['sqrt_ratio'], (Q(2), Q(2)))
    err = tuple(map(rational, c['relative_error']))
    need(err == ((left-1)/2, (right-1)/2) and 0 < err[0] <= err[1]
         <= rational(c['upper_bound']) == Q(1, 4), 'finite lower-end correction remains')
    c = controls[8]
    need(c['source'] == old['name'], 'curve perturbation source')
    points = list(map(rational, c['mass_squared']))
    need(points == [monomial(r['mass_squared'])[0] for r in old['rows']]
         and all(monomial(r['mass_squared'])[1:] == (0, 0) for r in old['rows']), 'actual source mass squares')
    coeff = list(map(rational, c['perturbation_in_mass_squared']))
    need(len(coeff) == 4 and coeff[-1] == 1, 'cubic perturbation')
    need(all(sum(v*x**i for i, v in enumerate(coeff)) == 0 for x in points), 'all sampled entropy values unchanged')
    m = rational(c['first_mass'])
    derivative = 2*m*sum(i*v*points[0]**(i-1) for i, v in enumerate(coeff) if i)
    need(m > 0 and m*m == points[0] and derivative
         == rational(c['derivative_extra_at_first']) == Q(1, 8) != 0, 'source-point derivative changes')
    return dict(source_shells=state_count, actual_density_eigenvalues=states,
                actual_finite_quotients=edges, unit_fixtures=3, unit_source_returns=unit_rows,
                controls=len(controls), parent_identities=len(data['parent_evidence']))


def rejection_checks(original):
    changes = [
        lambda d: d['families'][0]['rows'][0]['density_diagonal'].__setitem__(0, '0'),
        lambda d: d['families'][0]['rows'][0]['catalog'].pop(),
        lambda d: d['families'][0]['rows'][0]['entropy'].__setitem__(0, '2'),
        lambda d: d['families'][0]['rows'][0]['mass_squared'].__setitem__(0, '1'),
        lambda d: d['families'][2]['rows'][0]['reference_constant'].__setitem__(1, '0'),
        lambda d: d['families'][0]['edges'][0]['beta_over_8pi_midpoint'].__setitem__(0, '2'),
        lambda d: d['families'][0]['edges'][0]['entropy_difference'].__setitem__(0, '2'),
        lambda d: d['families'][0]['rows'][0]['mass_enclosure'].__setitem__(1, '0'),
        lambda d: d['unit_fixtures'][1].__setitem__('mu', '3'),
        lambda d: d['unit_fixtures'][0]['rows'][0]['external_entropy'].__setitem__(0, '2'),
        lambda d: d['controls'][1]['next_shell_residual'].__setitem__(0, '0'),
        lambda d: d.__setitem__('pi_bounds', ['1', '2']),
        lambda d: d['controls'][8].__setitem__('derivative_extra_at_first', '0'),
        lambda d: d['families'][3].__setitem__('role', 'physical_C4_derivation'),
        lambda d: d['parent_evidence'][0].__setitem__('sha256', '0'*64),
        lambda d: d['families'][0].__setitem__('unit_hawking_match', True)
    ]
    for number, change in enumerate(changes, 1):
        mutated = deepcopy(original); change(mutated)
        try:
            audit(mutated)
        except (ValueError, KeyError, IndexError, ZeroDivisionError):
            continue
        raise ValueError(f'corruption {number} was accepted')
    return len(changes)


if __name__ == '__main__':
    source = Path(sys.argv[1])
    data = json.loads(source.read_text())
    report = audit(data)
    report['corruptions_rejected'] = rejection_checks(data)
    print(json.dumps(dict(status='PASS', **report), sort_keys=True))
