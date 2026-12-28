"""Exact finite controls for the relative temperature normalization payload.

This produces fresh normalization data, carrying the accepted quantum-source
audit by identity. Conditional matching fixtures do not calibrate physical area.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = 'bridges/temperature/normalization/CONTRACT.json'
GRID = 1 << 80


def mono(c=1, l=0, p=0):
    return [str(F(c)), l, p]


def mul(a, b):
    return mono(F(a[0]) * F(b[0]), a[1] + b[1], a[2] + b[2])


def div(a, b):
    return mono(F(a[0]) / F(b[0]), a[1] - b[1], a[2] - b[2])


def linear(l2=0, l3=0, pi=0, constant=0):
    return [str(F(x)) for x in [l2, l3, pi, constant]]


def log_bounds(x):
    z = F(x - 1, x + 1)
    lower = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(14))
    tail = 2*z**29 / (29*(1-z*z))
    return [str(lower), str(lower + tail)]


def interval(m, logs):
    c, l, p = F(m[0]), m[1], m[2]
    low = high = c
    for power, bounds in [(l, logs['2']), (p, ['3', '4'])]:
        a, b = map(F, bounds)
        v, w = (a**power, b**power) if power >= 0 else (b**power, a**power)
        low, high = low*v, high*w
    return low, high


def sqrt_enclosure(bounds):
    a, b = bounds
    low = isqrt(a.numerator * GRID**2 // a.denominator)
    high = isqrt(b.numerator * GRID**2 // b.denominator) + 1
    return [str(F(low, GRID)), str(F(high, GRID))]


def family(spec, logs):
    a, d = spec['a'], spec['D']
    slope = div(mono(1, 1), a)
    rows = []
    for n in [1, 2, 3]:
        catalog = [[j, list(map(int, format(word, f'0{n}b')))]
                   for j in range(d) for word in range(2**n)]
        area = mul(a, mono(n))
        m2 = div(area, mono(16, 0, 1))
        rows.append(dict(n=n, catalog=catalog,
            density_diagonal=[str(F(1, len(catalog)))]*len(catalog),
            entropy=linear(n, int(d == 3)), area=area, mass_squared=m2,
            mass_enclosure=sqrt_enclosure(interval(m2, logs)),
            reference_constant=linear(0, int(d == 3))))
    edges = []
    for lo, hi in zip(rows, rows[1:]):
        ml, mu = list(map(F, lo['mass_enclosure'])), list(map(F, hi['mass_enclosure']))
        sl, su = map(F, logs['2'])
        edges.append(dict(lower_n=lo['n'], upper_n=hi['n'],
            entropy_difference=linear(1), area_difference=a,
            mass_squared_difference=div(a, mono(16, 0, 1)),
            beta_over_8pi_midpoint=mul(mono(4), slope),
            finite_beta_enclosure=[str(sl/(mu[1]-ml[0])), str(su/(mu[0]-ml[1]))]))
    return dict(name=spec['name'], role=spec['role'], a=a, D=d, charge='0',
                angular_momentum='0', slope=slope, rows=rows, edges=edges,
                unit_hawking_match=spec['unit_hawking_match'])


def unit_fixture(spec):
    c, alpha, mu, sigma, g, hbar, off = (F(spec[k]) for k in
        ['c', 'alpha', 'mu', 'sigma', 'G', 'hbar', 'offset'])
    slope = sigma / (alpha*c)
    rows = []
    for n in [1, 2, 3]:
        area = mono(alpha*c*n, 1)
        m2 = mono(mu*mu*c*n/16, 1, -1)
        rows.append(dict(n=n, source_entropy=linear(n), physical_area=area,
                         physical_mass_squared=m2,
                         recognized_entropy=linear(sigma*n, constant=off),
                         external_entropy=linear(alpha*c*n/(4*g*hbar), constant=off),
                         reference_constant=linear(constant=off)))
    return dict(**spec, role='conditional_hypothesis_fixture_not_C4_delivery',
                physical_slope=str(slope), external_slope=str(1/(4*g*hbar)),
                beta_over_pi_Mphys=str(32*sigma/(c*mu*mu)),
                target_beta_over_pi_Mphys=str(8*g/hbar), rows=rows)


def controls(logs):
    sqrt2 = sqrt_enclosure((F(2), F(2)))
    lo, hi = map(F, sqrt2)
    return [
        dict(name='degeneracy_reference', source='original_a4pi',
             changed='changed_degeneracy_a4pi', entropy_shift=linear(l3=1)),
        dict(name='one_reference_masks_wrong_slope', reference_n=1, next_n=2,
             wrong_quarter_constants=[linear(n, pi=-n) for n in [1, 2, 3]],
             next_shell_residual=linear(1, pi=-1)),
        dict(name='coefficient_without_geometry', c='2', alpha='2', mu='1',
             sigma='1', G='1', hbar='1', physical_slope='1/4',
             geometry_matches=False, beta_over_pi_Mphys='16', target='8'),
        dict(name='missing_mass_argument_conversion', unit_fixture='mass_unit_two',
             incorrect_beta_over_pi_Mphys='16', correct_beta_over_pi_Mphys='8'),
        dict(name='bits_need_nats', bits=['1', '2', '3'],
             converted_entropy=[linear(n) for n in [1, 2, 3]],
             wrong_to_correct_slope=mono(1, -1)),
        dict(name='zero_mass_hides_coefficient', lambda_value='1/2',
             beta_at_zero='0', target_at_zero='0',
             beta_over_pi_at_mass_one='16', target_over_pi_at_mass_one='8'),
        dict(name='empty_catalog', D=0, n=1, catalog=[], density_diagonal=[], trace='0'),
        dict(name='lower_endpoint_correction', n=1, sqrt_ratio=sqrt2,
             relative_error=[str((lo-1)/2), str((hi-1)/2)], upper_bound='1/4'),
        dict(name='finite_points_do_not_fix_curve',
             source='original_a4pi', mass_squared=['1/4', '1/2', '3/4'],
             perturbation_in_mass_squared=['-3/32', '11/16', '-3/2', '1'],
             first_mass='1/2', derivative_extra_at_first='1/8')
    ]


def build():
    contract = json.loads((ROOT/CONTRACT).read_text())
    protocol = contract['frozen_exact_model_protocol']
    logs = {str(x): log_bounds(x) for x in [2, 3]}
    return dict(schema='bh-temperature-normalization-v1',
                scope='relative_conditional_normalization_not_absolute_C4',
                parent_evidence=contract['parent_evidence'],
                log_bounds=logs, log_terms=14, pi_bounds=['3', '4'],
                sqrt_grid_bits=80,
                families=[family(s, logs) for s in protocol['families']],
                unit_fixtures=[unit_fixture(s) for s in protocol['unit_fixtures']],
                controls=controls(logs))
