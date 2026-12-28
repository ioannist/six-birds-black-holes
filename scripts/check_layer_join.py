#!/usr/bin/env python3
"""Independent exact density-entry check of the formed-layer common source.

The semantic checker does not use the producer's whole-operator interpreter.
Its expected physical runs are cached once for the corruption checks.
"""
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates/layer_join_v1.json'


def require(value, message):
    if not value:
        raise AssertionError(message)


def zero(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def trace(P):
    return sum(P[j][j] for j in range(len(P)))


def scaled(P, c):
    return [[x*c for x in row] for row in P]


def decode(raw, size):
    require(raw['size'] == size, 'quantum carrier dimension')
    M = zero(size)
    previous = (-1, -1)
    for i, j, v in raw['entries']:
        require(type(i) is int and type(j) is int and 0 <= i < size and 0 <= j < size,
                'physical matrix indices')
        require((i, j) > previous, 'unique ordered sparse entries')
        q = Q(v)
        require(q != 0 and str(q) == v, 'canonical exact rational')
        M[i][j] = q
        previous = (i, j)
    return M


def input_density(d):
    amplitudes = {8*r+4*a+2*a+r: Q((-1)**(d*a), 2)
                  for r, a in product(range(2), repeat=2)}
    return [[amplitudes.get(i, Q(0))*amplitudes.get(j, Q(0))
             for j in range(16)] for i in range(16)]


def prepare(P, ancillas):
    if not ancillas:
        return deepcopy(P)
    M = zero(2*len(P))
    for i, row in enumerate(P):
        for j, v in enumerate(row):
            M[2*i][2*j] = v
    return M


def discard(P, ancillas):
    if not ancillas:
        return deepcopy(P)
    return [[P[2*i][2*j] + P[2*i+1][2*j+1]
             for j in range(len(P)//2)] for i in range(len(P)//2)]


def marginal(P, keep):
    width = (len(P)-1).bit_length()
    masks = [1 << (width-1-k) for k in keep]
    unkept = ((1 << width)-1) ^ sum(masks)
    M = zero(2**len(keep))
    for i, row in enumerate(P):
        for j, v in enumerate(row):
            if i & unkept == j & unkept:
                a = sum(int(bool(i & mask)) << (len(keep)-1-k) for k, mask in enumerate(masks))
                b = sum(int(bool(j & mask)) << (len(keep)-1-k) for k, mask in enumerate(masks))
                M[a][b] += v
    return M


def update(P, op, outcome):
    width = (len(P)-1).bit_length()
    mask = lambda physical: 1 << (width-2-physical)  # Ref is the first, untouched wire.
    kind = op['kind']
    if kind == 'tick':
        return deepcopy(P)
    wires = op['wires']
    if kind == 'gate' and op['name'] == 'cx':
        control, target = map(mask, wires)
        perm = [i ^ target if i & control else i for i in range(len(P))]
        return [[P[perm[i]][perm[j]] for j in range(len(P))] for i in range(len(P))]
    if kind == 'gate' and op['name'] == 'h':
        m = mask(wires[0])
        return [[sum(((-1)**(int(bool(i & m))*a+int(bool(j & m))*b)) *
                     P[(i & ~m) | (a*m)][(j & ~m) | (b*m)]
                     for a, b in product(range(2), repeat=2))/2
                 for j in range(len(P))] for i in range(len(P))]
    m = mask(wires[0])
    if kind == 'infaller':
        return [[v if bool(i & m) == bool(j & m) else Q(0)
                 for j, v in enumerate(row)] for i, row in enumerate(P)]
    require(kind == 'measure' and outcome in (0, 1), 'actual visible measurement')
    return [[v if int(bool(i & m)) == int(bool(j & m)) == outcome else Q(0)
             for j, v in enumerate(row)] for i, row in enumerate(P)]


def fixed_contexts():
    # Independent literal source/syntax specification, not producer import.
    tick = lambda t: {'kind': 'tick', 'clock': t}
    gate = lambda t, name, *w: {'kind': 'gate', 'clock': t, 'name': name, 'wires': list(w)}
    z = lambda t: {'kind': 'measure', 'clock': t, 'name': 'z', 'wires': [0]}
    end = [gate(2, 'cx', 0, 1), gate(2, 'h', 0), z(2)]
    return [
        {'name': 'idle', 'ancillas': 0, 'word': []},
        {'name': 'current_z', 'ancillas': 0, 'word': [tick(0), z(1)]},
        {'name': 'decode', 'ancillas': 0, 'word': [tick(0), tick(1)] + end},
        {'name': 'inserted_z', 'ancillas': 0, 'word': [tick(0), z(1), tick(1)] + end},
        {'name': 'private_dephase', 'ancillas': 0,
         'word': [tick(0), {'kind': 'infaller', 'clock': 1, 'name': 'dephase', 'wires': [0]}, tick(1)] + end},
        {'name': 'retained_ancilla', 'ancillas': 1,
         'word': [tick(0), gate(1, 'cx', 0, 3), tick(1), gate(2, 'cx', 0, 3)] + end},
    ]


def admission(c, limits):
    clock = 0
    count = dict(length=len(c['word']), native_instructions=0, native_gate_layers=0,
                 native_gates=0, native_measurements=0, native_t_gates=0, infaller_primitives=0)
    for op in c['word']:
        require(op['clock'] == clock, 'actual chronological clock')
        if op['kind'] == 'tick':
            require(clock < 3, 'physical emission bound')
            clock += 1
            continue
        if op['kind'] == 'infaller':
            count['infaller_primitives'] += 1
        else:
            for w in op['wires']:
                require(0 <= w < clock or 3 <= w < 3+c['ancillas'], 'actual available radiation/ancilla')
            count['native_instructions'] += 1
            if op['kind'] == 'gate':
                count['native_gate_layers'] += 1
                count['native_gates'] += 1
            else:
                count['native_measurements'] += 1
    require(all(count[k] <= limits[k] for k in count), 'every fixed native/infaller resource bound')
    return clock


@lru_cache(None)
def expected(diary, context, early_discard=False):
    c = fixed_contexts()[context]
    states = {(): prepare(input_density(diary), c['ancillas'])}
    levels = [{(): Q(1)}]
    for t, op in enumerate(c['word']):
        states = {h+(outcome,): update(P, op, outcome) for h, P in states.items()
                  for outcome in ([0, 1] if op['kind'] == 'measure' else [None])}
        if early_discard and t == 1:
            states = {h: prepare(discard(P, 1), 1) for h, P in states.items()}
        levels.append({h: trace(P) for h, P in states.items()})
    return ({h: discard(P, c['ancillas']) for h, P in states.items()}, levels)


def check(data):
    require(data['schema'] == 'bh-formed-layer-join-v1' and data['physical_wires'] == 3 and
            data['reference_wires'] == 1 and data['ancilla_cap'] == 1 and
            data['local_body_bound'] == 1 and data['precision'] == 4, 'fixed layer source and types')
    limits = dict(length=8, native_instructions=5, native_gate_layers=4, native_gates=4,
                  native_measurements=2, native_t_gates=0, infaller_primitives=1)
    require(data['limits'] == limits and data['context_mass'] == '1/6' and data['source_mass'] == '1/2',
            'independently fixed syntax and full-support source/setting laws')
    require(len(data['source']) == 2 and all(decode(raw, 16) == input_density(d)
            for d, raw in enumerate(data['source'])), 'actual correlated Bell preparation')
    require(len(data['contexts']) == 6, 'actual context family, including idle')
    bell = [[Q(1, 2) if i in (0, 3) and j in (0, 3) else Q(0) for j in range(4)] for i in range(4)]
    counts = dict(contexts=6, source_contexts=0, whole_branches=0, prefix_returns=0,
                  handler_returns=0, supported_quantum_returns=0, null_branches=0)
    total_joint = Q(0)
    for k, (c, spec) in enumerate(zip(data['contexts'], fixed_contexts(), strict=True)):
        require({key: c[key] for key in spec} == spec, 'literal common-source temporal context')
        admission(c, limits)
        require(len(c['runs']) == 2, 'both latent source inputs')
        for d, run in enumerate(c['runs']):
            states, levels = expected(d, k)
            histories = list(states)
            require(c['histories'] == list(map(list, histories)), 'whole visible histories; private indices absent')
            hidden = (2 if k == 4 else 1) * 2**c['ancillas']
            require(c['hidden_per_history'] == [hidden]*len(histories), 'genuine private Kraus sum and final trace')
            require(run['diary'] == d, 'hidden source binding')
            probabilities = list(map(trace, states.values()))
            require([Q(v) for v in run['probabilities']] == probabilities and
                    sum(probabilities) == 1 and all(p >= 0 for p in probabilities), 'actual Born law')
            require(run['prefixes'] == [[[list(h), str(p)] for h, p in level.items()] for level in levels],
                    'whole-law prefixes equal independent physical prefix evolution')
            require([decode(raw, 16) for raw in run['branches']] == list(states.values()),
                    'actual whole Kraus branch equals independent density-entry evolution')
            require([decode(raw, 16) for raw in run['tagged_branches']] ==
                    [scaled(P, Q(1, 6)) for P in states.values()], 'same full reference tagged quantum branch')
            require([Q(v) for v in run['joint_masses']] == [p/12 for p in probabilities],
                    'actual prior times setting times source-dependent Born probability')
            total_joint += sum(Q(v) for v in run['joint_masses'])
            counts['source_contexts'] += 1
            counts['prefix_returns'] += sum(map(len, levels))
            counts['whole_branches'] += len(histories)
            require(len(run['chain_weights']) == len(histories), 'all chain histories including zeros')
            for h, p, claimed in zip(histories, probabilities, run['chain_weights'], strict=True):
                chain = Q(1)
                for t in range(len(c['word'])):
                    den = levels[t][h[:t]]
                    chain *= levels[t+1][h[:t+1]] / den if den else levels[t+1][h[:t+1]]
                require(chain == Q(claimed) == p, 'constructed history-conditioned chain returns actual law')
                P = states[h]
                if p:
                    normalized = scaled(P, 1/p)
                    require(scaled(scaled(P, Q(1, 6)), 6/p) == normalized,
                            'supported conditional quantum state cancels setting weight')
                    require(marginal(normalized, [0, 3]) == bell,
                            'full untouched Ref/E_F correlation, including off-diagonal entries')
                    counts['supported_quantum_returns'] += 1
                else:
                    require(P == zero(16), 'zero probability means zero quantum branch')
                    counts['null_branches'] += 1
            handlers = [sum(p for j, p in enumerate(probabilities) if mask >> j & 1)
                        for mask in range(2**len(histories))]
            require([Q(v) for v in run['handlers']] == handlers, 'EVERY free whole-record Boolean handler')
            counts['handler_returns'] += len(handlers)
    require(total_joint == 1, 'nonempty actual supported common carrier')
    # Both source and setting marginals are independent, each context sums to
    # 1/12 for a fixed source. No product of incompatible context outcomes.
    for d in range(2):
        require(sum(sum(Q(v) for v in c['runs'][d]['joint_masses']) for c in data['contexts']) == Q(1, 2),
                'actual source marginal')
    for c in data['contexts']:
        require(all(sum(Q(v) for v in r['joint_masses']) == Q(1, 12) for r in c['runs']),
                'context selection independent of source')
    # Identical original full radiation spectra and every one-body density,
    # while the actual bounded native context distinguishes the diary.
    first = [marginal(input_density(d), [1]) for d in range(2)]
    require(first[0] == first[1] == [[Q(1, 2), Q(0)], [Q(0), Q(1, 2)]], 'same original current density')
    rad = [marginal(input_density(d), [1, 2]) for d in range(2)]
    for P in rad:
        require(trace(P) == 1 and [[sum(P[i][k]*P[k][j] for k in range(4)) for j in range(4)]
                                  for i in range(4)] == P, 'rank-one density, full spectrum {1,0,0,0}')
    require(all(marginal(rad[0], [w]) == marginal(rad[1], [w]) for w in range(2)),
            'all one-body densities and hence every declared one-body bin agree')
    for d in range(2):
        for k in (2, 5):
            states, _ = expected(d, k)
            require(sum(trace(P) for h, P in states.items() if h[-1] == d) == 1,
                    'actual native decoding and retained-ancilla interference certainty')
        for k in (3, 4):
            states, _ = expected(d, k)
            require(sum(trace(P) for h, P in states.items() if h[-1] == d) == Q(1, 2),
                    'actual visible or private insertion destroys the tested interference')
        bad, _ = expected(d, 5, True)
        require(sum(trace(P) for h, P in bad.items() if h[-1] == d) == Q(1, 2),
                'discarding and re-preparing the ancillary prefix gives the wrong continuation')
    counts['semantic_controls'] = 6
    return counts


def corruptions(data):
    mutations = [
        lambda x: x.update(source_mass='2/3'), lambda x: x.update(context_mass='1/5'),
        lambda x: x.update(ancilla_cap=0), lambda x: x['limits'].update(native_measurements=0),
        lambda x: x['source'][0]['entries'][0].__setitem__(2, '1/3'),
        lambda x: x['contexts'][0]['histories'][0].append('private'),
        lambda x: x['contexts'][0]['runs'][0]['branches'][0]['entries'][0].__setitem__(2, '1/3'),
        lambda x: x['contexts'][0]['runs'][0]['tagged_branches'][0]['entries'][0].__setitem__(2, '1/3'),
        lambda x: x['contexts'][0]['runs'][0]['joint_masses'].__setitem__(0, '1/6'),
        lambda x: x['contexts'][0]['runs'][0]['chain_weights'].__setitem__(0, '1/2'),
        lambda x: x['contexts'][0]['runs'][0]['prefixes'][0][0].__setitem__(1, '1/2'),
        lambda x: x['contexts'][0]['runs'][0]['handlers'].__setitem__(0, '1'),
        lambda x: x['contexts'][5].update(ancillas=0),
        lambda x: x['contexts'][1]['word'][1].update(wires=[2]),
        lambda x: x['contexts'][2]['word'][2].update(clock=1),
        lambda x: x['contexts'].reverse(),
        lambda x: x['contexts'][4]['hidden_per_history'].__setitem__(0, 1),
        lambda x: x['contexts'][3]['word'].pop(1),
    ]
    for mutation in mutations:
        changed = deepcopy(data)
        mutation(changed)
        try:
            check(changed)
        except (AssertionError, KeyError, ValueError, IndexError):
            continue
        raise AssertionError('corrupted layer certificate accepted')
    return len(mutations)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write:
        sys.path.insert(0, str(ROOT/'src'))
        from six_birds_bh.layer_join import build_certificate
        CERT.write_text(json.dumps(build_certificate(), indent=2, sort_keys=True)+'\n')
    data = json.loads(CERT.read_text())
    counts = check(data)
    counts['corruptions_rejected'] = corruptions(data)
    counts['old_model_runs'] = 0
    counts['certificate_sha256'] = hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
