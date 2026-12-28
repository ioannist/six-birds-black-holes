#!/usr/bin/env python3
"""Generate exact tiny circuits and a complete two-wire state-orbit certificate."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.circuits import DenseState, Gate, Step, initial_state, trajectory, mismatch_sets
from six_birds_bh.stabilizer import StabilizerState
from six_birds_bh.orbits import two_qubit_orbit


def main():
    output = ROOT / 'certificates/small_v1'
    output.mkdir(parents=True, exist_ok=True)
    specifications = [
        ('identity_classical', 2, 0, 0, False, (Step((), 0), Step((), 1))),
        ('bell_classical', 2, 1, 0, False,
         (Step((Gate('h', (0,)), Gate('cx', (0, 1))), 0), Step((), 1))),
        ('bell_diary_boundary', 1, 1, 0, True, (Step((), 0),)),
        ('non_tropical_classical', 4, 0, 0, False,
         (Step((Gate('h', (0,)), Gate('cx', (0, 1))), 0), Step((), 1),
          Step((Gate('h', (2,)), Gate('cx', (2, 3))), 2), Step((), 3))),
    ]
    results = []
    for name, n, m, k, quantum, steps in specifications:
        options = dict(n=n, m=m, k=k, quantum_diary=quantum)
        dense = trajectory(initial_state(DenseState, **options), n, steps)
        stabilizer = trajectory(initial_state(StabilizerState, **options), n, steps)
        if dense != stabilizer:
            raise AssertionError((name, dense, stabilizer))
        results.append(dict(name=name, registers=options,
            schedule=[dict(emitted=s.emitted, gates=[dict(name=g.name, wires=list(g.wires))
                      for g in s.gates]) for s in steps],
            entropy_bits=dense, **mismatch_sets(dense, n, m if quantum else 0)))
    payload = dict(schema_version=1, scope='Exact Python dense/tableau checks; circuit-to-Lean bridge open.',
                   circuits=results, two_qubit_state_orbit=two_qubit_orbit())
    path = output / 'models.json'
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + '\n')
    sources = sorted((ROOT / 'src').rglob('*.py')) + [Path(__file__).resolve()]
    receipt = dict(schema_version=1, sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in sources}, artifacts={str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()})
    (output / 'manifest.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    orbit = payload['two_qubit_state_orbit']
    print(f"Generated {len(results)} exact trajectories; state orbit {len(orbit['states'])}, entropy counts {orbit['counts']}.")


if __name__ == '__main__':
    main()
