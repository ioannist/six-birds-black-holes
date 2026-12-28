"""Exhaustive signed stabilizer orbits for tiny state ensembles.

This enumerates a finite state orbit with complete gate-closure checks. It does
not claim to enumerate Clifford circuits uniformly or prove a Lean orbit theorem.
"""

from collections import deque
from fractions import Fraction

from .stabilizer import StabilizerState


def two_qubit_orbit():
    gates = [(g, (q,)) for g in ('h', 's') for q in range(2)] + [
        ('cx', (0, 1)), ('cx', (1, 0))]
    start = StabilizerState(2)
    representatives = {start.key(): ()}
    states = {start.key(): start.generators}
    queue = deque([start.key()])
    while queue:
        key = queue.popleft()
        for name, wires in gates:
            state = StabilizerState(2, states[key])
            state.gate(name, *wires)
            image = state.key()
            if image not in representatives:
                representatives[image] = representatives[key] + ((name, wires),)
                states[image] = state.generators
                queue.append(image)
    # Export actual transitions, not only the claimed orbit cardinality.
    keys = sorted(states)
    index = {key: i for i, key in enumerate(keys)}
    transitions = []
    for key in keys:
        row = []
        for name, wires in gates:
            state = StabilizerState(2, states[key])
            state.gate(name, *wires)
            row.append(index[state.key()])
        transitions.append(row)
    entropies = [StabilizerState(2, states[key]).entropy_bits([0]) for key in keys]
    counts = {s: entropies.count(s) for s in sorted(set(entropies))}
    return {
        'ensemble': 'uniform state orbit of |00> under the declared two-wire H,S,CX generators',
        'scope': 'Exact Python orbit/closure certificate; uniform-Clifford pushforward and Lean semantics remain separate proof obligations.',
        'gate_alphabet': [{'name': name, 'wires': list(wires)} for name, wires in gates],
        'states': [[list(p) for p in key] for key in keys],
        'words': [[{'name': name, 'wires': list(wires)} for name, wires in representatives[key]]
                  for key in keys],
        'transitions': transitions,
        'radiation_entropy_bits_at_t1': entropies,
        'counts': {str(s): c for s, c in counts.items()},
        'tropical_fraction': str(Fraction(counts.get(1, 0), len(keys))),
        'ensemble_row_t0': {str(s): str(Fraction(c, len(keys))) for s, c in counts.items()},
        'ensemble_island_tv_at_t0': str(Fraction(counts.get(0, 0), len(keys))),
        'terminal_entropy_bits': 0,
    }
