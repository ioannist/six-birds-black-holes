#!/usr/bin/env python3
"""Reconstruct the original RN source and exact charge-work controls.

No producer imports. Pairs denote a+b*sqrt(2). All comparisons reduce to exact
rational square comparisons using sqrt(2)>0 and sqrt(2)^2=2.
"""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def rational(v):
    need(isinstance(v, str), 'rational encoding')
    x = F(v)
    need(str(x) == v, 'canonical rational')
    return x


def scalar(x):
    return F(x), F(0)


def read(v):
    need(isinstance(v, list) and len(v) == 2, 'quadratic pair')
    return tuple(map(rational, v))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def scale(c, x):
    return c*x[0], c*x[1]


def mul(x, y):
    a, b = x; c, d = y
    return a*c+2*b*d, a*d+b*c


def div(x, y):
    c, d = y
    norm = c*c-2*d*d
    need(norm != 0, 'nonzero field denominator')
    return scale(1/norm, mul(x, (c, -d)))


def square(x):
    return mul(x, x)


def sign(x):
    a, b = x
    s = lambda v: (v > 0)-(v < 0)
    if b == 0: return s(a)
    if a == 0: return s(b)
    if a > 0 and b > 0: return 1
    if a < 0 and b < 0: return -1
    return s(a*a-2*b*b) if a > 0 else s(2*b*b-a*a)


def check_pair(actual, expected, label):
    need(read(actual) == expected, label)


def independent_mass(r, q):
    return scale(F(1, 2), add(r, div(square(q), r)))


def density(row, bits):
    actual = set(product([0, 1], repeat=bits))
    encoded = list(map(tuple, row['catalog']))
    need(len(encoded) == len(actual) and len(set(encoded)) == len(actual)
         and set(encoded) == actual, 'actual bit catalog')
    weights = list(map(rational, row['density_diagonal']))
    need(len(weights) == 2**bits and all(w == F(1, 2**bits) for w in weights)
         and sum(weights) == 1, 'actual uniform density eigenvalues')
    need(row['entropy_over_log2'] == bits, 'entropy from eigenvalue count')
    return len(weights)


def audit(data):
    contract = json.loads((ROOT/'bridges/temperature/first_law/CONTRACT.json').read_text())
    protocol = contract['frozen_exact_model_protocol']
    need(data['schema'] == 'bh-charge-work-v1' and data['scope'] == 'stationary_RN_declared_source', 'scope')
    need(data['field'] == 'a+b*sqrt(2), sqrt(2)>0, sqrt(2)^2=2', 'field semantics')
    need(data['entropy_units'] == 'nats; displayed coefficients retain log(2)', 'entropy units')
    need(data['parent_evidence'] == contract['parent_evidence'], 'frozen parent evidence')
    for item in data['parent_evidence']:
        need(hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest() == item['sha256'], 'parent identity')
    need(len(data['families']) == len(protocol['families']) == 5, 'family coverage')
    cases, shells, eigenvalues, edges, curves = {}, 0, 0, 0, 0
    for case, spec in zip(data['families'], protocol['families']):
        for key, value in spec.items(): need(case[key] == value, 'frozen source parameter '+key)
        g, h, cap = rational(case['gamma']), rational(case['h']), case['C']
        need(g > 0 and abs(h)*cap < g and (h != 0 or cap == 0), 'whole-fiber strict-outer source')
        need(case['strictly_outer'] is True, 'outer applicability flag')
        need(case['work_path'] == 'radial_Q0_then_charge_upper', 'finite path convention')
        need(rational(case['a_over_pi']) == 4*g*g
             and rational(case['lambda_times_pi_over_log2']) == 1/(4*g*g), 'free source area/coefficient')
        need(len(case['rows']) == 2*(cap+1), 'source point coverage')
        points = {}
        for row, (n, slot) in zip(case['rows'], product([1, 2], range(cap+1))):
            need((row['n'], row['slot']) == (n, slot), 'actual source indices')
            eigenvalues += density(row, n)
            r, q = ((g, F(0)) if n == 1 else (F(0), g)), scalar(h*slot)
            check_pair(row['radius'], r, 'independent areal radius')
            check_pair(row['charge'], q, 'actual central charge')
            need(square(r) == scalar(g*g*n) and rational(row['area_over_pi']) == 4*g*g*n,
                 'independent area/radius relation')
            need(sign(r) > 0 and sign(sub(square(r), square(q))) > 0, 'strict outer point')
            m = independent_mass(r, q)
            check_pair(row['mass'], m, 'independent RN lapse mass')
            # Differentiate r/2+Q^2/(2r) directly, then divide by the
            # independently source-matching S/log2=r^2/gamma^2 derivative.
            mr = sub(scalar(F(1, 2)), div(square(q), scale(2, square(r))))
            sr = scale(2/(g*g), r)
            t, phi = div(mr, sr), div(q, r)
            need(sign(t) > 0, 'positive continuum temperature')
            check_pair(row['mass_radius_derivative'], mr, 'mass radius derivative')
            check_pair(row['entropy_radius_derivative_over_log2'], sr, 'actual entropy radius derivative')
            check_pair(row['temperature_times_log2'], t, 'earned T from derivatives')
            check_pair(row['potential'], phi, 'conjugate charge derivative')
            check_pair(row['inverse_temperature_over_log2'], div(scalar(1), t), 'earned inverse')
            need(len(row['curves']) == 4, 'curve tangent coverage')
            for flow, (dr0, dq0) in zip(row['curves'], protocol['curve_tangents']):
                dr, dq = scalar(rational(dr0)), scalar(rational(dq0))
                check_pair(flow['dr'], dr, 'radial tangent')
                check_pair(flow['dQ'], dq, 'charge tangent')
                dm = sub(add(scale(F(1, 2), dr), div(mul(q, dq), r)),
                         div(mul(square(q), dr), scale(2, square(r))))
                ds = scale(2/(g*g), mul(r, dr))
                check_pair(flow['dM'], dm, 'direct RN mass derivative')
                check_pair(flow['dS_over_log2'], ds, 'source entropy derivative')
                check_pair(flow['first_law_rhs'], add(mul(t, ds), mul(phi, dq)), 'curve first law RHS')
                need(read(flow['first_law_rhs']) == dm, 'actual continuum first law')
                curves += 1
            points[n, slot] = (r, q, m)
            shells += 1
        need(len(case['edges']) == (cap+1)**2, 'all charge-pair edges')
        edge_map = {}
        for edge, (q0slot, q1slot) in zip(case['edges'], product(range(cap+1), repeat=2)):
            need((edge['q0'], edge['q1']) == (q0slot, q1slot), 'actual charge-pair edge')
            r0, q0, m0 = points[1, q0slot]; r1, q1, m1 = points[2, q1slot]
            radial_mass = sub(points[2, q0slot][2], m0)
            dm, dq = sub(m1, m0), sub(q1, q0)
            need(sign(radial_mass) > 0, 'actual positive radial mass increment')
            # The ORIGINAL entropy increment is log2. Derive T_f from
            # actual mass/entropy data, independently of its closed formula.
            t = radial_mass
            closed_t = scale(g*g/2, div(sub(scalar(1), div(square(q0), mul(r0, r1))), add(r0, r1)))
            need(t == closed_t, 'finite coefficient source/formula agreement')
            phi = div(add(q0, q1), scale(2, r1))
            work = sub(m1, points[2, q0slot][2])
            need(mul(phi, dq) == work, 'work from actual fixed-radius mass difference')
            need(edge['delta_entropy_over_log2'] == 1, 'actual entropy increment')
            for key, value in [('delta_mass', dm), ('delta_charge', dq),
                ('finite_temperature_times_log2', t), ('beta_over_log2', div(scalar(1), radial_mass)),
                ('finite_potential', phi), ('work', work), ('corrected_energy', sub(dm, work))]:
                check_pair(edge[key], value, key)
            rhs = div(sub(dm, work), radial_mass)
            check_pair(edge['entropy_first_law_rhs'], rhs, 'original beta first-law return')
            need(rhs == scalar(1) and dm == add(t, work), 'exact finite first law')
            edge_map[q0slot, q1slot] = dict(t=t, phi=phi, work=work, dm=dm, dq=dq, r0=r0, r1=r1, q0=q0, q1=q1)
            edges += 1
        cases[case['name']] = dict(points=points, edges=edge_map)
    ctl = data['controls']
    names = ['omit_charge_work', 'lower_charge_endpoint', 'mixed_path_coefficients',
             'reverse_path', 'finite_vs_lower_derivative', 'charge_dependent_reference', 'extremal', 'inner_root']
    need([v['name'] for v in ctl] == names, 'control coverage')
    e = cases['positive_charge']['edges'][0, 1]
    t, phi, dm, dq, r0, r1, q0, q1 = [e[k] for k in ['t','phi','dm','dq','r0','r1','q0','q1']]
    c = ctl[0]; residual = sub(dm, t)
    check_pair(c['energy_residual'], residual, 'omitted charge-work residual')
    check_pair(c['expected_work'], e['work'], 'actual omitted work')
    need(residual == e['work'] and sign(residual) > 0, 'work omission actually fails')
    c = ctl[1]; lower_phi = div(q0, r1)
    residual = sub(sub(dm, t), mul(lower_phi, dq)); bill = div(square(dq), scale(2, r1))
    check_pair(c['lower_potential'], lower_phi, 'lower charge potential')
    check_pair(c['energy_residual'], residual, 'lower charge potential residual')
    check_pair(c['quadratic_bill'], bill, 'quadratic remainder')
    need(residual == bill and sign(bill) > 0, 'endpoint substitution actually fails')
    reverse_phi = div(add(q0, q1), scale(2, r0))
    c = ctl[2]; residual = sub(sub(dm, t), mul(reverse_phi, dq))
    check_pair(c['wrong_potential'], reverse_phi, 'wrong path potential')
    check_pair(c['energy_residual'], residual, 'mixed path residual')
    need(sign(residual) < 0, 'mixed path actually fails')
    reverse_t = sub(independent_mass(r1, q1), independent_mass(r0, q1))
    c = ctl[3]
    check_pair(c['temperature_times_log2'], reverse_t, 'reverse radial coefficient')
    check_pair(c['potential'], reverse_phi, 'reverse charge chord')
    check_pair(c['energy_rhs'], add(reverse_t, mul(reverse_phi, dq)), 'reverse energy sum')
    need(read(c['energy_rhs']) == dm, 'consistent reverse path succeeds')
    check_pair(c['temperature_difference'], sub(reverse_t, t), 'path temperature difference')
    check_pair(c['potential_difference'], sub(reverse_phi, phi), 'path potential difference')
    need(sign(sub(reverse_t, t)) != 0 and sign(sub(reverse_phi, phi)) != 0, 'path coefficients differ')
    c = ctl[4]; neutral = cases['neutral']['edges'][0, 0]
    check_pair(c['finite_temperature_times_log2'], neutral['t'], 'neutral finite T')
    check_pair(c['lower_temperature_times_log2'], scalar(F(1, 4)), 'neutral lower derivative T')
    check_pair(c['energy_residual'], sub(neutral['dm'], scalar(F(1, 4))), 'finite versus derivative residual')
    need(sign(read(c['energy_residual'])) < 0, 'lower derivative substitution fails')
    c = ctl[5]
    need(c['role'] == 'changed_source_extra_slot_qubits' and len(c['rows']) == 4, 'changed source scope')
    changed_eigenvalues = 0
    for row, (n, slot) in zip(c['rows'], product([1, 2], [0, 1])):
        need((row['n'], row['slot']) == (n, slot), 'changed source indices')
        changed_eigenvalues += density(row, n+slot)
    kappa = rational(c['reference_slope_over_log2'])
    need(kappa == 2 and c['delta_entropy_over_log2'] == 2, 'actual extra-slot entropy/reference')
    corrected_phi = sub(phi, scale(kappa, t))
    check_pair(c['corrected_potential'], corrected_phi, 'reference-corrected potential')
    check_pair(c['energy_rhs'], add(scale(2, t), mul(corrected_phi, dq)), 'reference-corrected first law')
    need(read(c['energy_rhs']) == dm, 'changed source law succeeds with correction')
    check_pair(c['old_potential_residual'], sub(dm, add(scale(2, t), mul(phi, dq))), 'old potential reference failure')
    need(sign(read(c['old_potential_residual'])) < 0, 'old potential actually fails after source change')
    c = ctl[6]
    check_pair(c['radius'], scalar(1), 'extremal radius');check_pair(c['charge'], scalar(1), 'extremal charge')
    check_pair(c['temperature_times_log2'], scalar(0), 'extremal continuum zero')
    need(c['continuum_inverse_valid'] is False, 'extremal inverse forbidden')
    ext_t = sub(independent_mass(r1, scalar(1)), independent_mass(r0, scalar(1)))
    check_pair(c['finite_temperature_times_log2'], ext_t, 'distinct extremal finite chord')
    need(sign(ext_t) > 0, 'extremal finite chord is not continuum zero')
    c = ctl[7]
    check_pair(c['radius'], scalar(1), 'inner radius');check_pair(c['charge'], scalar(F(6,5)), 'inner charge')
    wrong_t = scale(F(1,4), sub(scalar(1), square(scalar(F(6,5)))))
    check_pair(c['temperature_times_log2'], wrong_t, 'negative inner temperature')
    need(c['strictly_outer'] is False and sign(wrong_t) < 0, 'inner source fails outer condition')
    return dict(source_shells=shells, source_density_eigenvalues=eigenvalues,
                exact_finite_rectangles=edges, continuum_tangent_returns=curves,
                controls=len(ctl), changed_reference_states=4,
                changed_reference_eigenvalues=changed_eigenvalues, parent_identities=4)


def rejections(original):
    mutations = [
        lambda d: d['families'][0]['rows'][0]['radius'].__setitem__(0, '2'),
        lambda d: d['families'][1]['rows'][1]['charge'].__setitem__(0, '0'),
        lambda d: d['families'][0]['rows'][0]['mass'].__setitem__(0, '1'),
        lambda d: d['families'][0]['rows'][0]['density_diagonal'].__setitem__(0, '0'),
        lambda d: d['families'][0]['rows'][0].__setitem__('entropy_over_log2', 2),
        lambda d: d['families'][0].__setitem__('lambda_times_pi_over_log2', '1/2'),
        lambda d: d['families'][0]['rows'][0]['temperature_times_log2'].__setitem__(0, '0'),
        lambda d: d['families'][1]['rows'][1]['potential'].__setitem__(0, '0'),
        lambda d: d['families'][0]['rows'][0]['curves'][0]['dM'].__setitem__(0, '0'),
        lambda d: d['families'][1]['edges'][1]['delta_mass'].__setitem__(0, '0'),
        lambda d: d['families'][1]['edges'][1]['finite_potential'].__setitem__(1, '0'),
        lambda d: d['families'][1]['edges'][1]['work'].__setitem__(1, '0'),
        lambda d: d['controls'][5]['corrected_potential'].__setitem__(0, '0'),
        lambda d: d['families'][0].__setitem__('strictly_outer', False),
        lambda d: d['parent_evidence'][0].__setitem__('sha256', '0'*64),
        lambda d: d['controls'][6].__setitem__('continuum_inverse_valid', True)
    ]
    for index, mutate in enumerate(mutations, 1):
        bad = deepcopy(original);mutate(bad)
        try:
            audit(bad)
        except (ValueError, KeyError, IndexError, ZeroDivisionError):
            continue
        raise ValueError(f'corruption {index} accepted')
    return len(mutations)


if __name__ == '__main__':
    data = json.loads(Path(sys.argv[1]).read_text())
    report = audit(data);report['corruptions_rejected'] = rejections(data)
    print(json.dumps(dict(status='PASS', **report),sort_keys=True))
