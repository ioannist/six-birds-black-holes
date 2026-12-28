#!/usr/bin/env python3
"""Independent exact Gram, balanced-moment and coherent-source audit.

Producer: original SymPy native gates and closed Haar swap formulas.
Auditor: literal Fraction-tuple gates, full twirl entries and explicit
four-index Weingarten contraction of the retained Ref/E_F source.
"""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
import check_status_core as e

SOURCES = ('src/six_birds_bh/scrambling_source.py', 'scripts/check_scrambling_source.py',
           'src/six_birds_bh/native_source.py', 'src/six_birds_bh/statuses.py',
           'src/six_birds_bh/circuits.py', 'scripts/check_status_core.py')
SCOPE = dict(continuous_MM_Haar_law_computed=False, exact_finite_control_order=2,
             balanced_unitary_channel=True, finite_Haar_unitaries_have_exact_native_codes=False,
             physical_evaporation_claim=False, hardness_or_smoothness_claim=False,
             full_formation_reference_retained=True, old_models_run=False)
DIMENSIONS = ((2, 1, 1, 1, 2), (2, 1, 1, 2, 1), (1, 2, 2, 2, 2),
              (2, 1, 2, 2, 2), (2, 2, 1, 2, 2), (2, 2, 2, 4, 2),
              (2, 1, 4, 4, 2), (2, 2, 4, 4, 4))


def dec(m):
    return [[tuple(F(x) for x in z) for z in row] for row in m]


def kron(a, b):
    return [[e.mul(a[i // len(b)][j // len(b[0])], b[i % len(b)][j % len(b[0])])
             for j in range(len(a[0]) * len(b[0]))] for i in range(len(a) * len(b))]


def signature(u):
    paulis = ([[e.Z, e.O], [e.O, e.Z]], [[e.Z, e.neg(e.J)], [e.J, e.Z]],
              [[e.O, e.Z], [e.Z, e.neg(e.O)]])
    result = []
    for p in paulis:
        image = e.mm(e.mm(u, p), e.dag(u))
        matches = [sign * (j + 1) for j, q in enumerate(paulis) for sign in (1, -1)
                   if image == e.ms(q, sign)]
        assert len(matches) == 1
        result.append(matches[0])
    return tuple(result)


def frame_data(data):
    p, q, pi, qi = (dec(data[k]) for k in ('P', 'Q', 'Pinv', 'Qinv'))
    assert p == [[e.q(2), e.O], [e.O, e.q(2)]]
    assert q == [[e.q(3), e.J], [e.neg(e.J), e.q(3)]]
    assert e.mm(pi, p) == e.eye(2) and e.mm(qi, q) == e.eye(2)
    assert e.dag(p) == p and e.dag(q) == q
    # Sylvester criterion: these are the positive roots of their actual Grams.
    assert e.rat(e.sub(e.mul(p[0][0], p[1][1]), e.mul(p[0][1], p[1][0]))) == '3'
    assert e.rat(e.sub(e.mul(q[0][0], q[1][1]), e.mul(q[0][1], q[1][0]))) == '8'
    return p, q, pi, qi


def audit_frame(record, normalizers):
    p, q, pi, qi = normalizers
    word = record['word']
    assert set(word) <= {'h', 's'}
    u = e.propagate(1, tuple((g, 0) for g in word))
    assert dec(record['matrix']) == u and e.mm(e.dag(u), u) == e.eye(2)
    assert tuple(record['signature']) == signature(u)
    gauge = e.propagate(1, (('h', 0), ('s', 0)))
    r, c = e.mm(gauge, p), e.mm(e.mm(gauge, u), q)
    assert dec(record['reference']) == r and dec(record['output']) == c
    raw = [r[i] + c[i] for i in range(2)]
    gram = e.mm(e.dag(raw), raw)
    assert dec(record['full_gram']) == gram
    cross = [row[2:] for row in gram[:2]]
    relative = e.mm(e.mm(pi, cross), qi)
    assert dec(record['relative']) == relative == u
    assert e.mm(e.dag(relative), relative) == e.eye(2)
    # Omitting either normalization changes the actual unitary condition.
    assert e.mm(e.dag(cross), cross) != e.eye(2)
    return u


def audit_pairs(data, matrices, normalizers):
    p, q, pi, qi = normalizers
    independent, locked = Counter(), Counter()
    gauge = e.propagate(1, (('s', 0),))
    for left, right in product(matrices, repeat=2):
        r, c = e.mm(left, p), e.mm(right, q)
        cross = e.mm(e.dag(r), c)
        relative = e.mm(e.mm(pi, cross), qi)
        assert relative == e.mm(e.dag(left), right)
        # A common left gauge changes representatives, leaving cross Gram and U.
        assert e.mm(e.dag(e.mm(gauge, r)), e.mm(gauge, c)) == cross
        independent[signature(relative)] += 1
    for u in matrices:
        r, c = e.mm(u, p), e.mm(u, q)
        relative = e.mm(e.mm(pi, e.mm(e.dag(r), c)), qi)
        assert relative == e.eye(2)
        locked[signature(relative)] += 1
    claimed = lambda rows: {tuple(x['signature']): x['count'] for x in rows}
    assert claimed(data['independent_pair_counts']) == dict(independent)
    assert len(independent) == 24 and set(independent.values()) == {24}
    assert claimed(data['locked_pair_counts']) == dict(locked) == {(1, 2, 3): 24}


def audit_twirl(record, matrices):
    # Full two-copy channel, on every matrix unit, not just its state diagonal.
    claimed = dec(record)
    assert len(claimed) == 16 and all(len(row) == 16 for row in claimed)
    copies = [kron(u, u) for u in matrices]
    for p, q, i, j in product(range(4), repeat=4):
        actual = e.scale(e.total(e.mul(v[i][p], e.conj(v[j][q])) for v in copies), F(1, 24))
        trace = F(p == q)
        flip_trace = F(q == 2 * (p % 2) + p // 2)
        alpha, beta = (trace - flip_trace / 2) / 3, (flip_trace - trace / 2) / 3
        haar = alpha * int(i == j) + beta * int(i == 2 * (j % 2) + j // 2)
        assert claimed[4 * i + j][4 * p + q] == actual == e.q(haar)
    assert claimed != e.eye(16)  # locked frames give the identity channel instead


def wick4(n, i, j, k, l, x, y, z, w):
    """Haar E[U_ix bar(U_jy) U_kz bar(U_lw)] for n>1."""
    same_rows = int(i == j and k == l)
    swap_rows = int(i == l and k == j)
    same_cols = int(x == y and z == w)
    swap_cols = int(x == w and z == y)
    return F(same_rows * same_cols + swap_rows * swap_cols, n * n - 1) - F(
        same_rows * swap_cols + swap_rows * same_cols, n * (n * n - 1))


def audit_moment(row):
    r, f, z, a, b = (row[k] for k in ('r', 'f', 'z', 'a', 'b'))
    n = r * f * z
    assert n == a * b == row['N'] and n > 1
    joint = complement = F(0)
    # Expand the ACTUAL source amplitude U_(ab),(r,f,0)/sqrt(r*f).
    # Ref and E_F labels stay separate through each contraction.
    for d, s, h, g, v, w, u, t in product(range(r), range(r), range(f), range(f),
                                         range(b), range(b), range(a), range(a)):
        i, j, k, l = u * b + v, u * b + w, t * b + w, t * b + v
        x, y, zz, ww = (d * f + h) * z, (s * f + g) * z, (s * f + g) * z, (d * f + h) * z
        joint += wick4(n, i, j, k, l, x, y, zz, ww) / (r * f)**2
        x, y, zz, ww = (d * f + h) * z, (d * f + g) * z, (s * f + g) * z, (s * f + h) * z
        complement += wick4(n, i, j, k, l, x, y, zz, ww) / (r * f)**2
    assert F(row['mean_joint_purity']) == joint
    assert F(row['mean_complement_purity']) == complement
    energy = joint - complement / r
    assert F(row['mean_decoupling_energy']) == energy >= 0
    assert F(row['contracted_input_trace_norm']) == 1 - F(1, r * r)
    assert F(row['trace_tail_numerator']) == r * b * f * energy
    assert F(row['formation_omitted_numerator']) == r * b * energy
    if r == 1 or b == 1:
        assert energy == 0
    return energy


def audit_recovery(record, word, u):
    expected = [g for old in reversed(word) for g in ([old] if old == 'h' else ['s'] * 3)]
    assert record['inverse_word'] == expected
    inverse = e.propagate(1, tuple((g, 0) for g in expected))
    bell = [[e.q(0, F(1, 2))], [e.Z], [e.Z], [e.q(0, F(1, 2))]]
    returned = e.mm(kron(e.mm(inverse, u), e.eye(2)), bell)
    assert returned == bell == dec(record['returned'])
    overlap = e.mm(e.dag(bell), returned)[0][0]
    assert F(record['bell_fidelity']) == 1
    assert e.mul(overlap, e.conj(overlap)) == e.O


def audit_state_control(data):
    identity = e.propagate(2, ())
    cnot = e.propagate(2, (('cx', 0, 1),))
    assert e.col(identity, 0) == e.col(cnot, 0) == dec(data['first_column'])
    for name, u, energy in (('identity', identity, F(0)), ('cnot', cnot, F(1, 4))):
        v = [[e.Z] for _ in range(8)]
        for r, a, b in product(range(2), repeat=3):
            v[4 * r + 2 * a + b][0] = e.mul(e.q(0, F(1, 2)), u[2 * a + b][2 * r])
        rc = e.partial(e.pure(v), 3, (0, 2))
        hole = e.partial(rc, 2, (1,))
        defect = [[e.sub(x, y) for x, y in zip(row, target)]
                  for row, target in zip(rc, kron(e.ms(e.eye(2), F(1, 2)), hole))]
        assert rc == dec(data[name]['complement'])
        assert defect == dec(data[name]['defect'])
        assert e.tr(e.mm(defect, defect)) == e.q(energy)
        assert F(data[name]['energy']) == energy


def verify(data):
    assert data['schema'] == 'relative-frame-scrambling-source-v1' and data['scope'] == SCOPE
    normalizers = frame_data(data['positive_frames'])
    assert len(data['cliffords']) == len(data['full_radiation_recovery']) == 24
    matrices = [audit_frame(x, normalizers) for x in data['cliffords']]
    sigs = [signature(u) for u in matrices]
    expected = set()
    for perm in permutations((1, 2, 3)):
        sign_perm = (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
        for signs in product((1, -1), repeat=3):
            if sign_perm * signs[0] * signs[1] * signs[2] == 1:
                expected.add(tuple(x * y for x, y in zip(perm, signs)))
    assert set(sigs) == expected and len(set(sigs)) == 24
    audit_pairs(data, matrices, normalizers)
    audit_twirl(data['two_copy_twirl'], matrices)
    assert [tuple(row[k] for k in ('r', 'f', 'z', 'a', 'b'))
            for row in data['coherent_source_moments']] == list(DIMENSIONS)
    for row in data['coherent_source_moments']:
        audit_moment(row)
    for rec, src, u in zip(data['full_radiation_recovery'], data['cliffords'], matrices):
        audit_recovery(rec, src['word'], u)
    audit_state_control(data['state_column_control'])
    return matrices, normalizers


def corruptions(data, matrices, normalizers):
    checks = []
    def reject(name, value, mutate, check):
        changed = deepcopy(value)
        mutate(changed)
        try:
            check(changed)
        except (AssertionError, ValueError, StopIteration):
            checks.append(name)
        else:
            raise AssertionError('accepted corruption: ' + name)
    for field in ('matrix', 'full_gram', 'relative', 'reference', 'output'):
        reject(field, data['cliffords'][0], lambda x, k=field: x[k][0][0].__setitem__(0, '17'),
               lambda x: audit_frame(x, normalizers))
    reject('normalizer', data['positive_frames'], lambda x: x['Pinv'][0][0].__setitem__(0, '0'), frame_data)
    reject('balanced-twirl', data['two_copy_twirl'], lambda x: x[0][0].__setitem__(0, '1'),
           lambda x: audit_twirl(x, matrices))
    reject('formation-complement', data['coherent_source_moments'][4],
           lambda x: x.__setitem__('mean_complement_purity', '1'), audit_moment)
    reject('defect-energy', data['coherent_source_moments'][3],
           lambda x: x.__setitem__('mean_decoupling_energy', '0'), audit_moment)
    reject('formation-tail-factor', data['coherent_source_moments'][4],
           lambda x: x.__setitem__('trace_tail_numerator', x['formation_omitted_numerator']), audit_moment)
    reject('inverse-word', data['full_radiation_recovery'][1],
           lambda x: x.__setitem__('inverse_word', []),
           lambda x: audit_recovery(x, data['cliffords'][1]['word'], matrices[1]))
    reject('recovery-fidelity', data['full_radiation_recovery'][0],
           lambda x: x.__setitem__('bell_fidelity', '1/2'),
           lambda x: audit_recovery(x, data['cliffords'][0]['word'], matrices[0]))
    reject('state-channel-conflation', data['state_column_control'],
           lambda x: x['cnot'].__setitem__('energy', '0'), audit_state_control)
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    assert (args.output is None) != (args.check is None)
    if args.output:
        from six_birds_bh.scrambling_source import build
        data = build()
    else:
        data = json.loads(args.check.read_text())
    matrices, normalizers = verify(data)
    rejected = corruptions(data, matrices, normalizers)
    audit = dict(status='PASS', exact_unitaries=24, physical_gram_returns=24,
                 independent_frame_pairs=576, locked_frame_pairs=24,
                 full_two_copy_channel_entries=256, coherent_source_moment_cases=8,
                 full_radiation_recoveries=24, state_column_split_pairs=1,
                 rejected_corruptions=len(rejected),
                 source_sha256={p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in SOURCES})
    if args.output:
        assert not args.output.exists()
        data['audit'] = audit
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    else:
        assert data['audit'] == audit
    print(json.dumps(audit))


if __name__ == '__main__':
    main()
