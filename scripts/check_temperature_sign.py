#!/usr/bin/env python3
"""Independent exact interval audit; source differences determine every beta."""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import sys


def need(b, message):
    if not b:
        raise AssertionError(message)


def q(x):
    need(isinstance(x, list) and len(x) == 2 and all(type(v) is int for v in x)
         and x[1] > 0, "rational encoding")
    value = F(*x)
    need([value.numerator, value.denominator] == x, "canonical rational")
    return value


def interval(x):
    need(isinstance(x, list) and len(x) == 2, "interval encoding")
    lo, hi = q(x[0]), q(x[1])
    need(lo <= hi, "interval order")
    return lo, hi


def product(a, b):
    return min(x*y for x in a for y in b), max(x*y for x in a for y in b)


def difference(a, b):
    return a[0]-b[1], a[1]-b[0]


def quotient(a, b):
    need(b[0] > 0, "positive physical denominator")
    return product(a, (1/b[1], 1/b[0]))


def point(x):
    return F(x), F(x)


def encloses(claim, actual, label):
    need(claim[0] <= actual[0] <= actual[1] <= claim[1], label)


def squared_root_bounds(bounds, squared):
    lo, hi = bounds
    need(0 < lo <= hi and lo*lo <= squared <= hi*hi, "positive root meaning")
    need(hi-lo <= F(1, 2**70), "root enclosure resolution")


def source(row, n, scale, charge):
    need(row['quanta'] == n and row['interior_dimension'] == 2**n, 'actual qubit count')
    need(row['interior_dimension'].bit_length()-1 == row['entropy_log2'] == n, 'actual log dimension')
    r2 = scale*scale*n
    need(q(row['radius_squared']) == r2 and q(row['charge']) == charge, 'original geometric inputs')
    radius, mass = interval(row['radius']), interval(row['mass'])
    squared_root_bounds(radius, r2)
    # Independently solve the positive RN horizon mass and compare M^2.
    # This avoids sharing the producer's radical coefficient formula.
    mass_squared = (r2+2*charge*charge+charge**4/r2)/4
    squared_root_bounds(mass, mass_squared)
    coefficient = q(row['mass_coefficient_sqrt_n'])
    need(coefficient > 0 and coefficient**2*n == mass_squared, 'RN source mass')
    need(charge*charge < r2 and row['strict_outer'] is True, 'actual outer horizon')
    return radius, mass


def verify(data):
    need(data['schema'] == 'actual-shell-temperature-sign-v1' and data['root_enclosure_bits'] == 80, 'schema')
    need(data['units'] == {'entropy': 'nats', 'beta_report': 'divided by positive ln(2)',
         'area_quantum': '4*pi*radius_unit^2', 'absolute_coefficient_fitted': False}, 'units')
    parameters = [('neutral', F(1), F(0), 6), ('neutral_changed_area', F(3, 2), F(0), 6),
                  ('charged_far', F(1), F(1, 2), 6), ('charged_near', F(1), F(9, 10), 6),
                  ('charged_spacing_control', F(1), F(7, 10), 3)]
    need(len(data['families']) == len(parameters), 'source family coverage')
    counts = {'source_rows': 0, 'actual_finite_quotients': 0, 'finite_threshold_returns': 0,
              'neutral_relative_error_returns': 0, 'cavity_rows': 0, 'cavity_finite_quotients': 0,
              'cavity_sign_comparisons': 0, 'increasing_comparisons': 0, 'decreasing_comparisons': 0}
    for family, (name, scale, charge, length) in zip(data['families'], parameters):
        need(family['name'] == name and q(family['radius_unit']) == scale and q(family['charge']) == charge,
             'frozen parameter family')
        need(len(family['rows']) == length and len(family['betas_div_log2']) == length-1 and
             len(family['comparisons']) == length-2, 'all original source edges')
        radii, masses = [], []
        for n, row in enumerate(family['rows'], 1):
            r, m = source(row, n, scale, charge); radii.append(r); masses.append(m)
            counts['source_rows'] += 1
        betas = []
        for i, encoded in enumerate(family['betas_div_log2']):
            beta = interval(encoded)
            sigma = family['rows'][i+1]['entropy_log2']-family['rows'][i]['entropy_log2']
            encloses(beta, quotient(point(sigma), difference(masses[i+1], masses[i])), 'actual entropy/mass quotient')
            need(beta[0] > 0, 'positive actual inverse temperature')
            betas.append(beta); counts['actual_finite_quotients'] += 1
        errors = family['neutral_relative_errors']
        need(len(errors) == (length-1 if charge == 0 else 0), 'neutral error coverage')
        for i, error in enumerate(errors):
            n = i+1
            need(error['lower_quanta'] == n and q(error['upper_bill']) == F(1, 4*n), 'relative error bill')
            e = interval(error['relative_error'])
            continuum = product(point(8/(scale*scale)), masses[i])
            encloses(e, difference(quotient(betas[i], continuum), point(1)), 'source-to-continuum ratio')
            need(0 < e[0] <= e[1] <= F(1, 4*n), 'quantitative neutral error')
            counts['neutral_relative_error_returns'] += 1
        for i, comparison in enumerate(family['comparisons']):
            n = i+1
            need(comparison['lower_quanta'] == n, 'comparison source index')
            r0, r1, r2 = radii[i:i+3]
            threshold = interval(comparison['threshold'])
            sums = r0[0]+r1[0]+r2[0], r0[1]+r1[1]+r2[1]
            encloses(threshold, quotient(product(product(r0, r1), r2), sums), 'finite three-radius threshold')
            r02, r22 = scale*scale*n, scale*scale*(n+2)
            need(r02/3 < threshold[0] <= threshold[1] < r22/3, 'strict finite threshold bounds')
            e = interval(comparison['threshold_error_over_radius_squared'])
            encloses(e, quotient(difference(threshold, point(r02/3)), point(r02)), 'radius-normalized threshold error')
            need(0 < e[0] <= e[1] < F(2, 3*n), 'finite threshold error bill')
            et = interval(comparison['threshold_error_over_continuum_threshold'])
            encloses(et, product(point(3), e), 'factor three threshold normalization')
            need(et[1] < F(2, n), 'continuum-threshold-relative bill')
            if charge*charge < threshold[0]:
                expected = 'increasing'
                need(betas[i][1] < betas[i+1][0], 'actual increasing finite quotient')
            else:
                need(threshold[1] < charge*charge, 'unresolved finite turnover')
                expected = 'decreasing'
                need(betas[i+1][1] < betas[i][0], 'actual decreasing finite quotient')
            need(comparison['direction'] == expected and
                 q(comparison['continuum_lower_slope_numerator']) == r02-3*charge*charge, 'finite/continuum sign labels')
            counts[expected+'_comparisons'] += 1
            counts['finite_threshold_returns'] += 1
    near, shift = data['families'][3:5]
    need(near['comparisons'][0]['direction'] == 'decreasing' and near['rows'][0]['strict_outer'], 'outer is insufficient for thermal sign')
    need(shift['comparisons'][0]['direction'] == 'increasing' and
         q(shift['comparisons'][0]['continuum_lower_slope_numerator']) < 0, 'finite-spacing opposite-sign control')
    need(len(data['cavities']) == 2, 'cavity coverage')
    for cavity, branch, wall, ns in zip(data['cavities'], ['small', 'stable'], [F(10), F(5, 2)], [[1, 2, 3], [3, 4, 5]]):
        need(cavity['branch'] == branch and q(cavity['wall_radius']) == wall and len(cavity['rows']) == 3, 'independent wall')
        energies = []
        for n, row in zip(ns, cavity['rows']):
            _, mass = source(row, n, F(1), F(0))
            need(0 < mass[0] <= mass[1] < wall/2, 'proper-wall domain')
            if branch == 'small':need(mass[1] < wall/3, 'small branch source')
            else:need(wall/3 < mass[0], 'stable branch source')
            lapse = interval(row['lapse'])
            encloses(lapse, difference(point(1), quotient(product(point(2), mass), point(wall))), 'independent wall lapse')
            redshift = interval(row['redshift'])
            need(0 < redshift[0] <= redshift[1] and redshift[0]**2 <= lapse[0] <= lapse[1] <= redshift[1]**2,
                 'proper-wall redshift enclosure')
            energy = interval(row['wall_energy'])
            encloses(energy, product(point(wall), difference(point(1), redshift)), 'actual Brown-York energy')
            need(energy[0] > 0, 'positive wall energy')
            energies.append(energy)
            encloses(interval(row['wall_beta_div_log2']), product(product(point(8), mass), redshift), 'derived continuum proper-wall beta')
            counts['cavity_rows'] += 1
        need(len(cavity['finite_betas_div_log2']) == 2, 'actual finite cavity edges')
        betas = []
        for i, encoded in enumerate(cavity['finite_betas_div_log2']):
            b = interval(encoded)
            encloses(b, quotient(point(1), difference(energies[i+1], energies[i])), 'actual entropy/wall-energy quotient')
            betas.append(b); counts['cavity_finite_quotients'] += 1
        expected = 'increasing' if branch == 'small' else 'decreasing'
        need(cavity['finite_direction'] == expected, 'cavity branch label')
        need(betas[0][1] < betas[1][0] if branch == 'small' else betas[1][1] < betas[0][0], 'actual cavity finite sign')
        counts['cavity_sign_comparisons'] += 1
    need(data['controls'] == {'outer_charged_decreasing': 'charged_near at lower quanta1',
        'finite_continuum_opposite_sign': 'charged_spacing_control at lower quanta1',
        'proper_wall_energy_changes_sign': True, 'neutral_error_is_nonzero': True}, 'paired controls')
    return {'status': 'PASS', **counts, 'paired_controls': 4}


def corruptions(data):
    mutations = [lambda x: x['units'].__setitem__('entropy', 'bits'),
        lambda x: x['families'][0]['rows'][0].__setitem__('interior_dimension', 4),
        lambda x: x['families'][0]['rows'][0].__setitem__('mass', [[1, 1], [1, 1]]),
        lambda x: x['families'][3]['rows'][0].__setitem__('strict_outer', False),
        lambda x: x['families'][3]['comparisons'][0].__setitem__('direction', 'increasing'),
        lambda x: x['families'][4]['comparisons'][0].__setitem__('threshold', [[1, 3], [1, 3]]),
        lambda x: x['families'][0]['neutral_relative_errors'][0].__setitem__('relative_error', [[0, 1], [0, 1]]),
        lambda x: x['families'][1]['comparisons'][0].__setitem__('threshold_error_over_continuum_threshold', [[0, 1], [0, 1]]),
        lambda x: x['families'][1]['betas_div_log2'].__setitem__(0, [[0, 1], [0, 1]]),
        lambda x: x['cavities'][1].__setitem__('finite_direction', 'increasing'),
        lambda x: x['cavities'][0]['rows'][0].__setitem__('wall_energy', [[1, 2], [1, 2]]),
        lambda x: x['cavities'][0]['rows'][0].__setitem__('redshift', [[1, 1], [1, 1]])]
    for mutation in mutations:
        bad = deepcopy(data); mutation(bad)
        try: verify(bad)
        except (AssertionError, KeyError, ValueError, ZeroDivisionError):continue
        raise AssertionError('corruption was accepted')
    return len(mutations)


def main():
    path = Path(sys.argv[1]); data = json.loads(path.read_text()); report = verify(data)
    root = Path(__file__).resolve().parents[1]
    # Carry the accepted quantum source audit; do not repeat its matrices or model.
    p = root/'review/execution/P7_SHELLS_v01/SHELL_TOY_a1.json'; prior = json.loads(p.read_text())
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    need(prior['actual_wait_exit_code'] == 0 and prior['reaped'] and
         data['parent_certificate'] == prior['certificate'] and
         sha(root/prior['certificate']) == prior['certificate_sha256'], 'accepted source identity')
    for s, h in prior['source_sha256'].items():need(sha(root/s) == h == prior['source_after_sha256'][s], 'unchanged quantum source code')
    report['rejected_corruptions'] = corruptions(data)
    report['source_sha256'] = {s: sha(root/s) for s in ['src/six_birds_bh/temperature_sign.py', 'scripts/check_temperature_sign.py']}
    report['accepted_source_certificate_sha256'] = prior['certificate_sha256']
    report['prior_quantum_audit_repeated'] = False
    print(json.dumps(report))


if __name__ == '__main__':main()
