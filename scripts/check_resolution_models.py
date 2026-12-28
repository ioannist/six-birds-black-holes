#!/usr/bin/env python3
"""Independent A.6 cost arithmetic and actual complete-Kraus density replay."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

from check_ensemble_models import check_experiment
from check_information_models import decode_log, require, symbolic_equal

ROOT = Path(__file__).resolve().parents[1]


def matrix(data):
    rows, cols = data['rows'], data['cols']
    require(type(rows) is type(cols) is int and rows > 0 and cols > 0, 'matrix shape')
    entries = data['gaussian_rational_entries']
    require(len(entries) == rows * cols, 'complete matrix, including all zero coordinates')
    return sp.Matrix(rows, cols, [sp.Rational(Fraction(a)) + sp.I * sp.Rational(Fraction(b))
                                 for a, b in entries])


def gate(total, item):
    name, *wires = item
    require(all(type(q) is int and 0 <= q < total for q in wires), 'physical gate positions')
    size = 1 << total
    if name == 'cx':
        a, b = wires
        require(a != b, 'distinct CX wires')
        return sp.SparseMatrix(size, size, {(j ^ (((j >> a) & 1) << b), j): 1
                                          for j in range(size)})
    require(len(wires) == 1 and name in ('h', 's', 'x'), 'declared single gate')
    a = wires[0]
    local = {'h': sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2),
             's': sp.diag(1, sp.I), 'x': sp.Matrix([[0, 1], [1, 0]])}[name]
    return sp.SparseMatrix(size, size, {(i, j): local[(i >> a) & 1, (j >> a) & 1]
                                      for i in range(size) for j in range(size)
                                      if (i & ~(1 << a)) == (j & ~(1 << a))})


def reduced(rho, wires):
    """Independent accumulation by matching discarded physical-bit strings."""
    wires = list(wires)
    mask = sum(1 << q for q in wires)
    result = sp.zeros(1 << len(wires))
    for i in range(rho.rows):
        left = sum(((i >> q) & 1) << a for a, q in enumerate(wires))
        for j in range(rho.cols):
            if (i & ~mask) == (j & ~mask):
                right = sum(((j >> q) & 1) << a for a, q in enumerate(wires))
                result[left, right] += rho[i, j]
    return result.applyfunc(sp.simplify)


def uniform_reset_kraus(total, wire):
    size = 1 << total
    return [sp.SparseMatrix(size, size,
                           {((j & ~(1 << wire)) | (out << wire), j): 1 / sp.sqrt(2)
                            for j in range(size) if ((j >> wire) & 1) == old})
            for out in range(2) for old in range(2)]


def check_replacement(fixtures):
    names = ['basis_zero', 'basis_one', 'classical_formation', 'quantum_reference',
             'purified_classical_formation', 'quantum_reference_and_EF']
    require([f['name'] for f in fixtures] == names, 'full physical-control coverage')
    parameters = [dict(n=1, m=1, k=0), dict(n=1, m=1, k=0, diary=1),
                  dict(n=2, m=1, k=1, diary=1, formation=1),
                  dict(n=2, m=1, k=0, quantum_diary=True),
                  dict(n=3, m=1, k=1, diary=1, purify_formation=True),
                  dict(n=3, m=1, k=1, quantum_diary=True, purify_formation=True)]
    words = [[[]], [[]], [[['h', 0], ['cx', 0, 1]], [['s', 1]]],
             [[['h', 1], ['cx', 1, 0]], [['h', 1]]],
             [[['h', 2], ['cx', 2, 0]], [['h', 1], ['cx', 1, 2]], [['s', 2]]],
             [[['s', 0], ['cx', 0, 2]], [['h', 1], ['cx', 1, 2]], [['h', 2]]]]
    steps = 0
    finals = []
    for f, expected_parameters, expected_words in zip(fixtures, parameters, words, strict=True):
        p = f['parameters']
        require(p == expected_parameters, 'declared classical/quantum/formation source coverage')
        require([step['hole_word'] for step in f['steps']] == expected_words,
                'same literal hole words as the declared physical fixtures')
        n, m, k = p['n'], p.get('m', 0), p.get('k', 0)
        quantum, purified = p.get('quantum_diary', False), p.get('purify_formation', False)
        total = n + (m if quantum else 0) + (k if purified else 0)
        require(f['total_wires'] == total and len(f['steps']) == n, 'whole source dimensions')
        v = sp.zeros(1 << total, 1)
        v[0] = 1
        prepare = []
        for q in range(m):
            if quantum:
                prepare += [['h', q], ['cx', q, n + q]]
            elif (p.get('diary', 0) >> q) & 1:
                prepare.append(['x', q])
        for q in range(k):
            if purified:
                prepare += [['h', m + q], ['cx', m + q, n + (m if quantum else 0) + q]]
            elif (p.get('formation', 0) >> q) & 1:
                prepare.append(['x', m + q])
        for item in prepare:
            v = gate(total, item) * v
        rho = (v * v.conjugate().T).applyfunc(sp.simplify)
        require(matrix(f['initial_density']) == rho, 'actual original preparation, retaining Ref and EF')
        require(matrix(f['radiation_by_clock'][0]) == sp.ones(1), 'empty radiation source')
        require(len(f['radiation_by_clock']) == n + 1, 'all clocks including zero and terminal')
        for t, step in enumerate(f['steps']):
            require(step['time'] == t, 'fixed chronological word')
            old = list(range(t)) + list(range(n, total))
            reference = reduced(rho, old)
            for item in step['hole_word']:
                require(all(t <= q < n for q in item[1:]), 'hole-only evolution')
                u = gate(total, item)
                require(u.conjugate().T * u == sp.eye(1 << total), 'complete physical unitary')
                rho = (u * rho * u.conjugate().T).applyfunc(sp.simplify)
            require(matrix(step['after_hole_word']) == rho, 'whole physical source after actual hole word')
            operators = uniform_reset_kraus(total, t)
            complete = sum((op.conjugate().T * op for op in operators), sp.zeros(1 << total))
            require(complete == sp.eye(1 << total), 'four complete Kraus operators, no postselection')
            rho = sum((op * rho * op.conjugate().T for op in operators),
                      sp.zeros(1 << total)).applyfunc(sp.simplify)
            require(matrix(step['after_replacement']) == rho, 'actual complete reset, including all coherences')
            require(step['old_and_external_wires'] == old, 'reference/cut wire chart')
            require(matrix(step['old_reference_before']) == reference, 'actual old reference marginal')
            returned = reduced(rho, [t] + old)
            require(returned == sp.kronecker_product(reference, sp.eye(2) / 2)
                    and matrix(step['old_reference_plus_new']) == returned,
                    'old radiation and external reference return with fresh uncorrelated I/2')
            radiation = reduced(rho, range(t + 1))
            require(radiation == sp.eye(1 << (t + 1)) / (1 << (t + 1)), 'actual maximally mixed radiation')
            require(matrix(step['radiation']) == matrix(f['radiation_by_clock'][t + 1]) == radiation,
                    'all physical radiation coordinates')
            require(sp.trace(radiation * radiation) == sp.Rational(1, 1 << (t + 1))
                    and step['entropy_bits'] == t + 1, 'entropy from actual purity')
            steps += 1
        require(f['entropy_bits'] == list(range(n + 1)), 'all-time entropy profile')
        require(f['discarded_emitted_qubits'] == f['prepared_mixed_qubits'] == n,
                'actual discard/prepare primitive count')
        finals.append(rho)
    require(matrix(fixtures[0]['initial_density']) != matrix(fixtures[1]['initial_density'])
            and finals[0] == finals[1] == sp.eye(2) / 2, 'explicit noninjectivity control')
    return dict(physical_fixtures=len(fixtures), complete_kraus_steps=steps,
                complete_complex_source_and_reference_EF_matrices_checked=True)


def check_point(record, expected, actual, palette, original=True):
    require(record['predicted_next_entropy'] == expected, 'literal macro successor')
    wrong = [t for t in range(len(actual)) if expected[t] != actual[t]]
    require(record['mismatch_times'] == wrong, 'complete mismatch set, including terminal')
    costs = ['infinite' if t in wrong else 'zero' for t in range(len(actual))]
    require(record['intrinsic_deficit'] == ['zero'] * len(actual), 'fixed-catalog intrinsic term')
    require(record['misspecification'] == record['predictive_loss'] == costs, 'both KL terms and full loss')
    require(all(code in palette for code in costs), 'defined cost code')
    if original:
        substrate = record['substrate']
        require(substrate['changed'] is False and substrate['discarded_emitted_qubits'] == 0
                and substrate['prepared_mixed_qubits'] == 0, 'macro repair keeps original substrate')


def check_payload(data, base, replay_sources=True):
    require(data['schema_version'] == 1 and [e['n'] for e in data['experiments']] == [8, 10, 12],
            'large primary scope')
    require(data['source']['path'] == 'certificates/ensemble_v1/models.json'
            and data['source']['sha256'] == hashlib.sha256(
                (ROOT / data['source']['path']).read_bytes()).hexdigest(), 'exact original ensemble source binding')
    count = rows = 0
    for e, original in zip(data['experiments'], base['experiments'], strict=True):
        if replay_sources:
            check_experiment(original)
        n = original['n']
        require(e['n'] == n and e['sample_size'] == original['sample_size'] == 128, 'fixed sample indexing')
        palette = e['cost_palette']
        eta = sp.Rational(1, 4)
        required = {'zero': sp.Integer(0), 'regularized_match': -sp.log(1 - eta + eta / (n + 1)),
                    'regularized_mismatch': sp.log((n + 1) / eta),
                    'regularized_excess': sp.log((1 - eta + eta / (n + 1)) / (eta / (n + 1)))}
        require(palette['infinite'] == {'infinite': True}, 'explicit infinity, never toReal(infinity)')
        for code, expected in required.items():
            require(symbolic_equal(decode_log(palette[code]), expected), 'exact natural-log cost palette')
        require(len(e['branches']) == len(original['branches']) == 2, 'both source variants')
        for branch, source in zip(e['branches'], original['branches'], strict=True):
            for key in ('quantum_diary', 'm', 'k', 'formation_conditioned'):
                require(branch[key] == source[key], 'original source contract')
            require(len(branch['instances']) == len(source['instances']) == 128, 'every fixed physical trajectory')
            for item, raw in zip(branch['instances'], source['instances'], strict=True):
                s = raw['entropy_bits']
                require(item['schedule_index'] == item['next_schedule_index'] == raw['schedule_index'],
                        'no resampling or averaging over schedule indices')
                require(item['entropy_bits'] == s, 'same physical entropy source')
                actual = s[1:] + s[-1:]
                require(item['actual_next_entropy'] == actual, 'actual future and absorbing terminal')
                require(item['maximal_mixedness_cuts'] == [t for t in range(n + 1) if s[t] == t],
                        'complete maximal-mixedness cuts')
                h = [min(s[t] + 1, n) for t in range(n)] + s[-1:]
                island = [min(n, t + 1, n - t - 1 + int(source['quantum_diary']))
                          for t in range(n)] + s[-1:]
                check_point(item['hawking'], h, actual, palette)
                check_point(item['island'], island, actual, palette)
                regularized = item['hawking_regularized']
                require(regularized['eta'] == '1/4', 'declared regularization')
                wrong = item['hawking']['mismatch_times']
                require(regularized['mismatch_times'] == wrong
                        and regularized['intrinsic_deficit'] == ['zero'] * (n + 1), 'same physical mismatch/intrinsic')
                costs = ['regularized_mismatch' if t in wrong else 'regularized_match' for t in range(n)] + ['zero']
                require(regularized['misspecification'] == regularized['predictive_loss'] == costs,
                        'regularized actual-row KL and decomposition')
                require(regularized['regularization_baseline'] == ['regularized_match'] * n + ['zero']
                        and regularized['excess_above_baseline'] == [
                            'regularized_excess' if t in wrong else 'zero' for t in range(n)] + ['zero'],
                        'baseline retained separately from physical mismatch excess')
                require(regularized['substrate'] == item['hawking']['substrate'], 'regularization changes no substrate')
                require([r['r'] for r in item['remnants']] == list(range(n + 1)), 'all remnant cutoffs, including zero/full')
                for r in item['remnants']:
                    cutoff = n - r['r']
                    predicted = [h[t] if t < cutoff else s[t] for t in range(n)] + s[-1:]
                    require(r['cutoff'] == cutoff, 'original remnant threshold')
                    check_point(r, predicted, actual, palette)
                    require(r['before_cut_mismatches'] == [t for t in wrong if t < cutoff], 'inherited Hawking mismatches')
                    require(r['frozen_part_mismatches'] == [t for t in range(cutoff, n) if s[t + 1] != s[t]],
                            'actual post-cut entropy changes remain charged')
                require(item['nonunitary_hawking_table'] == 'experiment.nonunitary_hawking', 'same-word nonunitary comparison')
                count += 1
                rows += (n + 1) * (3 + len(item['remnants']))
        dagger = e['nonunitary_hawking']
        s = list(range(n + 1))
        require(dagger['entropy_bits'] == s and dagger['maximal_mixedness_cuts'] == s,
                'channel-derived replacement profile')
        expected = [min(t + 1, n) for t in range(n + 1)]
        check_point(dagger, expected, s[1:] + [n], palette, original=False)
        cost = dagger['substrate']
        require(cost['changed'] is True and cost['unitary'] is False
                and cost['discarded_emitted_qubits_by_clock'] == cost['prepared_mixed_qubits_by_clock'] == s
                and cost['energy_or_minimal_environment_cost_claimed'] is False, 'changed substrate and primitive bill')
    return dict(fixed_trajectories=count, clock_law_records=rows,
                primary_sizes=[8, 10, 12], **check_replacement(data['replacement_fixtures']))


def main():
    directory = ROOT / 'certificates/resolutions_v1'
    for manifest in (ROOT / 'certificates/ensemble_v1/manifest.json', directory / 'manifest.json'):
        for group in json.loads(manifest.read_text()).values():
            for name, digest in group.items():
                require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, 'stable source/artifact ' + name)
    data = json.loads((directory / 'models.json').read_text())
    base = json.loads((ROOT / 'certificates/ensemble_v1/models.json').read_text())
    result = check_payload(data, base)
    print('PASS: source-bound A.6 resolution costs and actual replacement:', json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
