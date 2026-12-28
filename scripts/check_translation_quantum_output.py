#!/usr/bin/env python3
"""Independent analytic source-entry check of the selected-output witness."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/translation_quantum_output_v1.json'


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def unpack(i, width):
    return tuple((i >> (width-1-j)) & 1 for j in range(width))


def encode(M):
    return dict(size=len(M), entries=[[i, j, str(x)] for i, row in enumerate(M)
                                    for j, x in enumerate(row) if x])


def analytic(kind, branch, carrier):
    """Closed density formulas, without gate/Kraus or partial-trace execution."""
    n = 16 if carrier in ('retained', 'classical_end') else 4
    out = [[Q(0) for _ in range(n)] for _ in range(n)]
    for i, j in product(range(n), repeat=2):
        if carrier in ('retained', 'classical_end'):
            if carrier == 'retained':
                r, e, h, o = unpack(i, 4)
                s, f, k, p = unpack(j, 4)
            else:
                r, e, o, h = unpack(i, 4)
                s, f, p, k = unpack(j, 4)
            require_old = (carrier == 'classical_end' and kind != 0) or kind == 5
            v = Q(1, 4) if e == h and f == k else Q(0)
            v *= int(o == p == 0 and r == s) if require_old else int(r == o and s == p)
            if kind == 3:
                v *= int(r == s == branch)
            elif kind == 4:
                v *= int(branch == 0)
        elif carrier == 'diary_output':
            r, o = unpack(i, 2)
            s, p = unpack(j, 2)
            v = Q(1, 2)*int(o == p == 0 and r == s) if kind == 5 else Q(1, 2)*int(r == o and s == p)
            if kind == 3:
                v *= int(r == s == branch)
            elif kind == 4:
                v *= int(branch == 0)
        else:
            e, h = unpack(i, 2)
            f, k = unpack(j, 2)
            v = Q(1, 2)*int(e == h and f == k)
            if kind == 3:
                v /= 2
            elif kind == 4:
                v *= int(branch == 0)
        out[i][j] = v
    return encode(out)


@lru_cache(None)
def expected():
    gate = lambda name, *w: dict(kind='gate', name=name, wires=list(w))
    measure = lambda w: dict(kind='measure', name='z', wires=[w])
    swap = [gate('cx', 0, 2), gate('cx', 2, 0), gate('cx', 0, 2)]
    literals = [
        ('zero_ancilla_identity', 0, 0, []),
        ('fresh_output_swap', 1, 2, swap),
        ('native_phase_cancel_swap', 1, 2, [gate('t', 0), gate('tdg', 0)]+swap),
        ('measured_radiation_swap', 1, 2, [measure(0)]+swap),
        ('measured_old_wire_after_swap', 1, 2, swap+[measure(0)]),
        ('old_output_after_swap', 1, 0, swap),
    ]
    rows = []
    for kind, (name, ancillas, output, word) in enumerate(literals):
        branches = []
        for branch in ([0, 1] if kind in (3, 4) else [None]):
            probability = Q(1, 2) if kind == 3 else Q(int(branch == 0)) if kind == 4 else Q(1)
            fidelity = probability*(Q(1, 2) if kind == 3 else Q(1, 4) if kind == 5 else Q(1))
            branches.append(dict(history=[] if branch is None else [branch],
                                 probability=str(probability), weighted_fidelity=str(fidelity),
                                 **{k: analytic(kind, branch, k) for k in
                                    ('retained', 'diary_output', 'formation_hole', 'classical_end')}))
        rows.append(dict(name=name, ancillas=ancillas, output=output, word=word,
                         bill=dict(ancillas=ancillas, instructions=len(word), depth=len(word),
                                   gates=sum(op['kind'] == 'gate' for op in word),
                                   gate_layers=sum(op['kind'] == 'gate' for op in word),
                                   measurement_rounds=int(kind in (3, 4)),
                                   t_count=2*int(kind == 2), t_depth=2*int(kind == 2)),
                         branches=branches,
                         fidelity=str(Q(1, 2) if kind == 3 else Q(1, 4) if kind == 5 else Q(1))))
    source = [[Q(1, 4)*int(unpack(i, 4)[0] == unpack(i, 4)[2] and
                           unpack(i, 4)[1] == unpack(i, 4)[3] and
                           unpack(j, 4)[0] == unpack(j, 4)[2] and
                           unpack(j, 4)[1] == unpack(j, 4)[3])
               for j in range(16)] for i in range(16)]
    return dict(source=encode(source), contexts=rows)


def check(data):
    require(data['schema'] == 'bh-translation-quantum-output-v1', 'schema')
    require(data['physical_wires'] == 2 and data['reference_wires'] == ['Ref', 'E_F'] and
            data['emission_order'] == [0, 1] and data['clock'] == 1, 'actual source cut')
    require(data['source'] == expected()['source'], 'actual entangled diary/formation source')
    require(data['contexts'] == expected()['contexts'], 'actual outputs, probabilities and bills')
    return dict(contexts=6, branches=8, retained_quantum_returns=8,
                diary_returns=8, formation_hole_returns=8, classical_end_returns=8,
                null_branches=1, semantic_controls=5)


def corruptions(data):
    mutations = [
        lambda x: x.update(clock=2), lambda x: x['emission_order'].reverse(),
        lambda x: x['reference_wires'].pop(),
        lambda x: x['source']['entries'][0].__setitem__(2, '1/3'),
        lambda x: x['contexts'][1].update(output=0),
        lambda x: x['contexts'][1].update(ancillas=0),
        lambda x: x['contexts'][1]['word'][0].update(wires=[1, 2]),
        lambda x: x['contexts'][1]['bill'].update(gates=0),
        lambda x: x['contexts'][2]['bill'].update(t_count=0),
        lambda x: x['contexts'][2]['bill'].update(t_depth=0),
        lambda x: x['contexts'][3]['branches'][0].update(probability='1'),
        lambda x: x['contexts'][3].update(fidelity='1'),
        lambda x: x['contexts'][4]['branches'][1].update(probability='1/2'),
        lambda x: x['contexts'][4]['branches'][0]['history'].__setitem__(0, 1),
        lambda x: x['contexts'][1]['branches'][0]['retained']['entries'][1].__setitem__(2, '0'),
        lambda x: x['contexts'][1]['branches'][0]['formation_hole']['entries'][1].__setitem__(2, '0'),
        lambda x: x['contexts'][1]['branches'][0]['classical_end']['entries'][0].__setitem__(2, '1/2'),
        lambda x: x['contexts'][5].update(fidelity='1'),
    ]
    for mutation in mutations:
        changed = deepcopy(data)
        mutation(changed)
        try:
            check(changed)
        except (AssertionError, KeyError, ValueError, IndexError):
            continue
        raise AssertionError('corrupted selected-output certificate accepted')
    return len(mutations)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write:
        sys.path.insert(0, str(ROOT/'src'))
        from six_birds_bh.translation_quantum_output import build_certificate
        CERT.write_text(json.dumps(build_certificate(), indent=2, sort_keys=True)+'\n')
    data = json.loads(CERT.read_text())
    counts = check(data)
    counts['corruptions_rejected'] = corruptions(data)
    counts['old_model_runs'] = 0
    counts['certificate_sha256'] = hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
