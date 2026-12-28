#!/usr/bin/env python3
"""Independently compare physical qutrit outputs to logical qubit evolution."""
import argparse
from copy import deepcopy
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/dual_rail_endpoint_v1.json'


def read_scalar(v):
    assert len(v) == 4
    a, b, c, d = map(sp.Rational, v)
    return a+b*sp.sqrt(2)+sp.I*(c+d*sp.sqrt(2))


def read(a):
    return sp.Matrix([[read_scalar(x) for x in row] for row in a])


def eq(a, b):
    assert a.shape == b.shape and all(sp.simplify(x-y) == 0 for x, y in zip(a, b))


def logical_gate(ket, token):
    name, *wires = token
    one = {'h': sp.Matrix([[1, 1], [1, -1]])/sp.sqrt(2),
           's': sp.diag(1, sp.I), 't': sp.diag(1, (1+sp.I)/sp.sqrt(2))}
    out = {}
    for key, value in ket.items():
        if name == 'cx':
            target = list(key)
            target[wires[1]] ^= key[wires[0]]
            out[tuple(target)] = out.get(tuple(target), 0)+value
        else:
            for row in range(2):
                target = list(key)
                target[wires[0]] = row
                out[tuple(target)] = out.get(tuple(target), 0)+one[name][row, key[wires[0]]]*value
    return {k: sp.simplify(v) for k, v in out.items() if sp.simplify(v) != 0}


def partial(ket, keep):
    d = 2**len(keep)
    out = sp.zeros(d)
    lost = tuple(j for j in range(len(next(iter(ket)))) if j not in keep)
    for a, x in ket.items():
        i = sum(a[q] << (len(keep)-1-j) for j, q in enumerate(keep))
        for b, y in ket.items():
            if any(a[q] != b[q] for q in lost):
                continue
            j = sum(b[q] << (len(keep)-1-k) for k, q in enumerate(keep))
            out[i, j] += x*sp.conjugate(y)
    return out.applyfunc(sp.simplify)


def check(data):
    assert data['schema'] == 'bh-dual-rail-endpoint-v1'
    assert data['cell_order'] == ['vacuum', 'occupied_0', 'occupied_1']
    eye = sp.eye(3)
    n = sp.diag(0, 1, 1)
    p1 = sp.diag(0, 0, 1)
    x = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    h = sp.Matrix([[0, 0, 0], [0, 1, 1], [0, 1, -1]])/sp.sqrt(2)
    projectors = {'h': (n-h)/2, 's': p1, 't': p1,
                  'cx': sp.kronecker_product(p1, (n-x)/2)}
    angles = {'h': 1, 's': -sp.Rational(1, 2),
              't': -sp.Rational(1, 4), 'cx': 1}
    phases = {'h': -1, 's': sp.I, 't': (1+sp.I)/sp.sqrt(2), 'cx': -1}
    for name in projectors:
        p = projectors[name]
        eq(p*p, p)
        eq(p.conjugate().T, p)
        record = data['local_native'][name]
        a, u = read(record['generator_div_pi']), read(record['propagator'])
        eq(a, angles[name]*p)
        eq(u, sp.eye(p.rows)+(phases[name]-1)*p)
        eq(u.conjugate().T*u, sp.eye(p.rows))
        number = n if p.rows == 3 else sp.kronecker_product(n, eye)+sp.kronecker_product(eye, n)
        eq(number*u, u*number)
    q, u = read(data['exchange_generator']), read(data['exchange_pulse'])
    expected = sp.zeros(9)
    for s in (1, 2):
        expected[3*s, s] = expected[s, 3*s] = 1
    eq(q, expected)
    eq(q.conjugate().T, q)
    eq(q*q, sp.diag(0, 1, 1, 1, 0, 0, 1, 0, 0))
    eq(q**3, q)
    eq(u, sp.eye(9)-q*q-sp.I*q)
    eq(u.conjugate().T*u, sp.eye(9))
    eq(u*sp.eye(9)[:, 3], -sp.I*sp.eye(9)[:, 1])
    eq(u*sp.eye(9)[:, 6], -sp.I*sp.eye(9)[:, 2])
    number = sp.kronecker_product(n, eye)+sp.kronecker_product(eye, n)
    eq(number*u, u*number)
    assert [c['name'] for c in data['cases']] == [
        'original_CDBA_order', 'reverse_two_wire', 'empty_boundary']
    assert [c['n'] for c in data['cases']] == [4, 2, 0]
    expected_orders = [[2, 3, 1, 0], [1, 0], []]
    expected_words = [
        [[['h', 0], ['cx', 0, 1], ['t', 1], ['s', 3]],
         [['cx', 1, 3], ['h', 0], ['t', 3]],
         [['h', 1], ['cx', 1, 0]], [['t', 0]]],
        [[['h', 0], ['cx', 0, 1]], [['t', 0]]], []]
    cuts = reference_cuts = 0
    for case, order, words in zip(data['cases'], expected_orders, expected_words, strict=True):
        width = case['n']
        assert case['emission_order'] == order and case['words'] == words
        assert case['references'] == (['Ref', 'E_F'] if width else [])
        ket = {}
        for r, e in product(range(2), repeat=2) if width else [(0, 0)]:
            key = (r, e)+(0,)*(width-2)+(r, e) if width else ()
            ket[key] = sp.Rational(1, 2) if width else sp.Integer(1)
        assert len(case['cuts']) == width+1
        native_count = t_count = 0
        for t, cut in enumerate(case['cuts']):
            assert cut['clock'] == t
            emitted = set(order[:t])
            physical = {tuple(entry['config']): read_scalar(entry['amplitude'])
                        for entry in cut['physical_ket']}
            assert len(physical) == len(cut['physical_ket'])
            expected = {}
            for b, amplitude in ket.items():
                memory = tuple(0 if w in emitted else b[w]+1 for w in range(width))
                outgoing = tuple(b[w]+1 if w in emitted else 0 for w in range(width))
                expected[memory+outgoing+b[width:]] = (-sp.I)**t*amplitude
            assert set(physical) == set(expected)
            for k in physical:
                assert sp.simplify(physical[k]-expected[k]) == 0
                assert sum(v != 0 for v in k[:width]) == width-t
                assert sum(v != 0 for v in k[width:2*width]) == t
            eq(read(cut['radiation']), partial(ket, order[:t]))
            assert cut['memory_particles'] == width-t and cut['outgoing_particles'] == t
            assert cut['additional_exchange_pulses'] == t
            assert cut['logical_native_gates'] == native_count and cut['logical_T_gates'] == t_count
            cuts += 1
            reference_cuts += bool(width)
            if t < width:
                for token in words[t]:
                    assert set(token[1:]) <= set(order[t:])
                    ket = logical_gate(ket, token)
                    native_count += 1
                    t_count += int(token[0] == 't')
    eq(read(data['controls']['occupied_output']), sp.eye(9)[:, 5])
    eq(read(data['controls']['both_vacuum']), sp.eye(9)[:, 0])
    eq(read(data['controls']['zero_area_pulse']), sp.eye(9)[:, 3])
    assert data['gravity_port_earned'] is False and data['field_energy_calibrated'] is False
    assert data['old_model_runs'] == 0
    return dict(local_native_generators=4, exchange_carrier_dimension=9,
                finite_histories=3, prefix_returns=cuts, full_reference_cuts=reference_cuts,
                physical_controls=3, old_model_runs=0)


def corruptions(data):
    mutations = [
        lambda d: d['local_native']['t']['propagator'][2][2].__setitem__(2, '-1/2'),
        lambda d: d['exchange_generator'][3][1].__setitem__(0, '0'),
        lambda d: d['exchange_pulse'][1][3].__setitem__(2, '1'),
        lambda d: d['cases'][0]['cuts'][1]['physical_ket'][0]['amplitude'].__setitem__(0, '1/3'),
        lambda d: d['cases'][0]['cuts'][0]['physical_ket'][1]['config'].__setitem__(-1, 0),
        lambda d: d['cases'][0]['cuts'][4].update(memory_particles=1),
        lambda d: d['cases'][0]['cuts'][3].update(additional_exchange_pulses=0),
        lambda d: d['cases'][1]['words'][1][0].__setitem__(1, 1),
        lambda d: d['controls']['occupied_output'][1][0].__setitem__(0, '1'),
        lambda d: d.update(gravity_port_earned=True),
        lambda d: d.update(field_energy_calibrated=True),
    ]
    for mutate in mutations:
        bad = deepcopy(data)
        mutate(bad)
        try:
            check(bad)
        except (AssertionError, KeyError, ValueError):
            continue
        raise AssertionError('corrupted emitter certificate accepted')
    return len(mutations)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write:
        sys.path.insert(0, str(ROOT/'src'))
        from six_birds_bh.dual_rail_endpoint import build_certificate
        CERT.write_text(json.dumps(build_certificate(), indent=2, sort_keys=True)+'\n')
    data = json.loads(CERT.read_text())
    result = check(data)
    result['corruptions_rejected'] = corruptions(data)
    result['certificate_sha256'] = hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
