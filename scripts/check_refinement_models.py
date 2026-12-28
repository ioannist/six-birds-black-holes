#!/usr/bin/env python3
"""Independent tiny check using full operators and direct partial-trace sums.

Imports no producer, circuit simulator, tableau, or producer packing function.
Serialized scalars are compared with independently computed canonical strings,
never evaluated as code or used to construct a scientific answer.
"""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


def require(test, message):
    if not test:
        raise ValueError(message)


def inputs():
    return [
        dict(id="identity2", n=2, m=1, k=1, padding=1,
             steps=[dict(gates=[], emitted=0), dict(gates=[], emitted=1)]),
        dict(id="swap2", n=2, m=1, k=1, padding=1,
             steps=[dict(gates=[["cx", 0, 1], ["cx", 1, 0], ["cx", 0, 1]], emitted=0),
                    dict(gates=[], emitted=1)]),
        dict(id="scrambled3", n=3, m=1, k=1, padding=1,
             steps=[dict(gates=[["h", 0], ["cx", 0, 1], ["s", 1], ["cx", 1, 2]], emitted=2),
                    dict(gates=[["h", 1], ["cx", 1, 0]], emitted=0),
                    dict(gates=[["s", 1]], emitted=1)]),
    ]


def sources():
    return [dict(id=f"classical/{d}/{f}", diary=d, formation=f)
            for d in range(2) for f in range(2)] + [
        dict(id=f"conditioned_quantum/{f}", quantum_diary=True, formation=f) for f in range(2)] + [
        dict(id="coherent_formation_purified", quantum_diary=True, purify_formation=True)]


def initial(n, option):
    quantum = bool(option.get('quantum_diary'))
    purified = bool(option.get('purify_formation'))
    total = n + int(quantum) + int(purified)
    vector = sp.zeros(1 << total, 1)
    for d, f in product(range(2) if quantum else [option.get('diary', 0)],
                        range(2) if purified else [option.get('formation', 0)]):
        index = d + (f << 1)
        if quantum:
            index += d << n
        if purified:
            index += f << (n + int(quantum))
        vector[index] = 1 / sp.sqrt(2 ** (int(quantum) + int(purified)))
    return total, vector


def operator(total, gate):
    name, *wires = gate
    if name == 'cx':
        result = sp.zeros(1 << total)
        for column in range(1 << total):
            row = column ^ (((column >> wires[0]) & 1) << wires[1])
            result[row, column] = 1
        return result
    single = {'h': sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2),
              's': sp.diag(1, sp.I)}[name]
    return sp.kronecker_product(*(single if q == wires[0] else sp.eye(2)
                                  for q in reversed(range(total))))


def partial(vector, total, kept):
    other = [q for q in range(total) if q not in kept]
    def index(a, c):
        return sum(((a >> j) & 1) << q for j, q in enumerate(kept)) + \
               sum(((c >> j) & 1) << q for j, q in enumerate(other))
    return sp.Matrix(1 << len(kept), 1 << len(kept), lambda a, b:
        sp.simplify(sum(vector[index(a, c)] * sp.conjugate(vector[index(b, c)])
                        for c in range(1 << len(other)))))


def matrix_digest(matrix):
    rows = [[str(matrix[i, j]) for j in range(matrix.cols)] for i in range(matrix.rows)]
    return sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()


def check(payload):
    require(payload['schema'] == 'bh-exact-refinement-models-v1', 'schema')
    require(len(payload['fixtures']) == 3, 'complete declared fixture census')
    counts = dict(fixtures=0, source_clock_returns=0, full_access_matrices=0)
    for expected, case in zip(inputs(), payload['fixtures'], strict=True):
        require(case['spec'] == expected, 'literal source schedule identity')
        require(case['new_random_ensemble_identification'] is False, 'ensemble nonclaim')
        require(case['actual_larger_saturation_or_collapse_clock_identified'] is False, 'clock nonclaim')
        n = expected['n']; padding = expected['padding']
        require(case['extra_emissions'] == list(range(n, n + padding)) and case['extra_words_empty'] is True,
                'fresh terminal zero emission contract')
        variants = sources()
        states = [initial(n, option) for option in variants]
        extensions = [initial(n + padding, option) for option in variants]
        active = set(range(n)); radiation = []
        require(len(case['clocks']) == n + 1, 'every original clock')
        for t, clock in enumerate(case['clocks']):
            require(clock['time'] == t and clock['radiation'] == radiation and clock['active'] == sorted(active),
                    'actual emission prefix/cut')
            require(len(clock['snapshots']) == 7, 'all diary/formation/reference variants')
            for j, (option, snap) in enumerate(zip(variants, clock['snapshots'], strict=True)):
                total, vector = states[j]; larger_total, larger = extensions[j]
                require(snap['source'] == option and snap['original_total_wires'] == total, 'source/purifier chart')
                require(snap['original_vector'] == [str(x) for x in vector], 'original full source vector')
                require(snap['padded_vector'] == [str(x) for x in larger], 'padded full source vector')
                # Independent integer splitting: physical LOW bits stay put;
                # reference/environment HIGH bits move past inserted physical zeros.
                expected_larger = sp.zeros(1 << larger_total, 1)
                for index in range(1 << total):
                    mapped = index % (1 << n) + ((index // (1 << n)) << (n + padding))
                    expected_larger[mapped] = vector[index]
                require(larger == expected_larger, 'full source embedding return')
                interior_sets = [list(a) for size in range(len(active) + 1)
                                 for a in combinations(sorted(active), size)]
                require(len(snap['cuts']) == len(interior_sets), 'complete original access census')
                for interior, cut in zip(interior_sets, snap['cuts'], strict=True):
                    kept = sorted(set(radiation) | set(interior)) + ([n] if option.get('quantum_diary') else [])
                    require(cut['interior'] == interior and cut['kept_original_wires'] == kept, 'access/Ref order')
                    a = partial(vector, total, kept)
                    b = partial(larger, larger_total, [q if q < n else q + padding for q in kept])
                    require(a == b, 'all returned original matrix entries')
                    require(cut['density_sha256'] == matrix_digest(a), 'exact full-matrix binding')
                    require(cut['purity'] == str(sp.simplify(sp.trace(a * a))), 'exact readout')
                    counts['full_access_matrices'] += 1
                require(snap['normalized_clock'] == str(Fraction(t, n)) and
                        snap['padded_normalized_clock'] == str(Fraction(t, n + padding)) and
                        snap['normalization_error_bound'] == str(Fraction(padding, n + padding)),
                        'original-target normalization return')
                counts['source_clock_returns'] += 1
            if t < n:
                step = expected['steps'][t]
                require(step['emitted'] in active, 'active emission')
                for gate in step['gates']:
                    require(set(gate[1:]) <= active, 'legal active physical word')
                    states = [(total, (operator(total, gate) * v).applyfunc(sp.simplify)) for total, v in states]
                    extensions = [(total, (operator(total, gate) * v).applyfunc(sp.simplify)) for total, v in extensions]
                active.remove(step['emitted']); radiation.append(step['emitted'])
        counts['fixtures'] += 1
    c = payload['controls']
    require(c['non_inert_extension'] == dict(original_density=['1/2'] * 4,
            changed_projected_density=['1/2', '0', '0', '1/2'], original_purity='1', changed_purity='1/2'),
            'incompatible physical-extension control')
    require(c['doubled_normalization'] == dict(original_endpoint='1', mapped_endpoint='1/2'),
            'incompatible normalized-target control')
    require(payload['full_goal_complete'] is False, 'full goal nonclaim')
    return counts


if __name__ == '__main__':
    path = ROOT / 'certificates/refinement_v1/models.json'
    data = json.loads(path.read_text())
    for p, digest in data['source_sha256'].items():
        require(sha256((ROOT / p).read_bytes()).hexdigest() == digest, 'source identity: ' + p)
    counts = check(data)
    # Specific corruption guards exercise source identity, reference state and
    # returned readout. They deliberately fail early; no repeated full audit.
    corruptions = []
    for label, mutate in [
        ('changed_source_word', lambda x: x['fixtures'][0]['spec']['steps'][0]['gates'].append(['h', 0])),
        ('reference_state_changed', lambda x: x['fixtures'][0]['clocks'][0]['snapshots'][4]['padded_vector'].__setitem__(0, '1')),
        ('changed_cut_readout', lambda x: x['fixtures'][0]['clocks'][0]['snapshots'][0]['cuts'][0].__setitem__('purity', '0')),
    ]:
        bad = deepcopy(data); mutate(bad)
        try:
            check(bad)
        except ValueError:
            corruptions.append(label)
        else:
            raise ValueError('corruption accepted: ' + label)
    result = dict(status='PASS_INDEPENDENT_EXACT_REFINEMENT_MODELS', counts=counts,
                  rejected_corruptions=corruptions, artifact_sha256=sha256(path.read_bytes()).hexdigest(),
                  checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  original_larger_random_ensemble_or_limit_identified=False, full_goal_complete=False)
    output = ROOT / 'certificates/refinement_v1/independent_check.json'
    with output.open('x') as stream:
        json.dump(result, stream, indent=2, sort_keys=True); stream.write('\n')
    print(json.dumps(result))
