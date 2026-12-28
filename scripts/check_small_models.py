#!/usr/bin/env python3
"""Check exported data with exact dense matrices, independently of tableau rank.

Gate-closure plus actual reachable state witnesses identifies the complete orbit
of the declared finite generating alphabet. This checker makes no Lean claim.
"""
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.circuits import DenseState, initial_state


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unitary(name, wires):
    columns = []
    for j in range(4):
        state = DenseState(2)
        state.vector = [sp.Integer(i == j) for i in range(4)]
        state.gate(name, *wires)
        columns.append(sp.Matrix(state.vector))
    return sp.Matrix.hstack(*columns)


def pauli_matrix(data):
    x, z, phase = data
    require(all(type(i) is int for i in data) and all(0 <= i < 4 for i in data),
            'invalid signed Pauli')
    out = sp.zeros(4)
    for j in range(4):
        out[j ^ x, j] = sp.I**phase * (-1)**((j & z).bit_count())
    return out


def check_payload(payload):
    require(payload['schema_version'] == 1, 'schema')
    for row in payload['circuits']:
        options = row['registers']
        n = options['n']
        state = initial_state(DenseState, **options)
        active = set(range(n))
        radiation = []
        entropies = [0]
        require(len(row['schedule']) == n, 'schedule length')
        for step in row['schedule']:
            require(step['emitted'] in active, 'illegal emission')
            for gate in step['gates']:
                require(set(gate['wires']) <= active, 'illegal radiation/environment gate')
                state.gate(gate['name'], *gate['wires'])
            active.remove(step['emitted'])
            radiation.append(step['emitted'])
            rho = state.density(radiation)
            require(sp.trace(rho) == 1, 'state normalization')
            purity = sp.simplify(sp.trace(rho*rho))
            possibilities = [s for s in range(len(radiation)+1)
                             if purity == sp.Rational(1, 1 << s)]
            require(len(possibilities) == 1, 'uncertified integer entropy')
            entropies.append(possibilities[0])
        require(entropies == row['entropy_bits'], 'trajectory entropy')
        m = options['m'] if options['quantum_diary'] else 0
        hawking, island = [], []
        for t in range(n):
            if entropies[t+1] != min(entropies[t]+1, n): hawking.append(t)
            if entropies[t+1] != min(t+1, n-t-1+m): island.append(t)
        require(row['hawking'] == hawking and row['island'] == island, 'mismatch set')
        saturated = [t for t in range(n+1) if entropies[t] >= n-t+m-1]
        require(row['saturation'] == min(saturated), 'saturation time')
        require(set(range(min(saturated), n)) <= set(hawking), 'saturation persistence')
    orbit = payload['two_qubit_state_orbit']
    alphabet = [(g['name'], tuple(g['wires'])) for g in orbit['gate_alphabet']]
    require(alphabet == [(g, (q,)) for g in ('h', 's') for q in range(2)] +
            [('cx', (0, 1)), ('cx', (1, 0))], 'unexpected orbit alphabet')
    matrices, entropies = [], []
    require(len(orbit['states']) == len(orbit['words']) == len(orbit['transitions']), 'orbit table lengths')
    for group, word in zip(orbit['states'], orbit['words'], strict=True):
        require(len(group) == 4 and len({tuple(p) for p in group}) == 4, 'group size')
        rho = sum((pauli_matrix(p) for p in group), sp.zeros(4))/4
        require(rho == rho.conjugate().T and sp.trace(rho) == 1 and rho*rho == rho, 'pure projector')
        state = DenseState(2)
        for gate in word:
            require((gate['name'], tuple(gate['wires'])) in alphabet, 'word outside alphabet')
            state.gate(gate['name'], *gate['wires'])
        require(state.density([0, 1]) == rho, 'state not reached by exported word')
        require(rho not in matrices, 'duplicate physical state')
        matrices.append(rho)
        purity = state.purity([0])
        require(purity in (1, sp.Rational(1, 2)), 'one-wire entropy')
        entropies.append(0 if purity == 1 else 1)
    gates = [unitary(name, wires) for name, wires in alphabet]
    for rho, targets in zip(matrices, orbit['transitions'], strict=True):
        require(len(targets) == len(gates), 'transition row length')
        for gate, target in zip(gates, targets, strict=True):
            require(type(target) is int and 0 <= target < len(matrices), 'transition index')
            image = (gate*rho*gate.conjugate().T).applyfunc(sp.simplify)
            require(image == matrices[target], 'orbit closure transition')
    require(entropies == orbit['radiation_entropy_bits_at_t1'], 'orbit entropy data')
    counts = Counter(entropies)
    require(orbit['counts'] == {str(s): c for s,c in sorted(counts.items())}, 'orbit counts')
    require(orbit['tropical_fraction'] == str(Fraction(counts[1], len(matrices))), 'tropical fraction')
    require(orbit['ensemble_row_t0'] == {str(s): str(Fraction(c, len(matrices)))
            for s,c in sorted(counts.items())}, 'ensemble rows')
    require(orbit['ensemble_island_tv_at_t0'] == str(Fraction(counts[0],len(matrices))), 'island TV')
    require(orbit['terminal_entropy_bits'] == 0, 'terminal entropy')
    return dict(trajectories=len(payload['circuits']), orbit_states=len(matrices),
                orbit_transitions=len(matrices)*len(gates), counts=orbit['counts'])


def main():
    base = ROOT / 'certificates/small_v1'
    manifest = json.loads((base/'manifest.json').read_text())
    for category in ('sources', 'artifacts'):
        for name, expected in manifest[category].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == expected,
                    f'changed {category}: {name}')
    result = check_payload(json.loads((base/'models.json').read_text()))
    print('PASS exact dense certificate check:', json.dumps(result, sort_keys=True))


if __name__ == '__main__': main()
