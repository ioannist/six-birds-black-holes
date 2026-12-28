#!/usr/bin/env python3
"""Replay the exact retained-radiation model without running old model families."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))

from six_birds_bh.radiation_instrument import build_emission_instrument


def clean(matrix):
    return sp.Matrix(matrix).applyfunc(sp.simplify)


def replay():
    energies = (0, 0, 1, 1)
    rotation = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
    physical = sp.zeros(4)
    physical[:2, 2:] = sp.diag(1, sp.sqrt(2)) * rotation.T
    physical[2:, :2] = physical[:2, 2:].H
    scale = sp.Rational(3, 2)
    native = physical / scale
    instrument = build_emission_instrument(
        energies, native, primary_scale=scale, coupling=sp.sqrt(2),
        tick=sp.log(2), frequency_scale=1)
    assert instrument.primary == physical
    assert len(instrument.frequencies) == 1 and instrument.frequencies[0] == 1
    v = instrument.isometry
    assert clean(v.H * v) == sp.eye(4)
    unitary = instrument.conserving_unitary()
    total_h = sp.kronecker_product(sp.eye(2), instrument.hamiltonian)
    total_h += sp.kronecker_product(sp.diag(0, 1), sp.eye(4))
    assert clean(unitary.H * unitary) == sp.eye(8)
    assert clean(total_h * unitary - unitary * total_h) == sp.zeros(8)
    assert clean(unitary[:, :4] - v) == sp.zeros(8, 4)
    assert instrument.rate[2, 3] != 0

    # A purification of the faithful beta=log3 thermal Hole input.
    probabilities = [sp.Rational(3, 8), sp.Rational(3, 8),
                     sp.Rational(1, 8), sp.Rational(1, 8)]
    initial = sp.zeros(16, 1)
    for i, probability in enumerate(probabilities):
        initial[4 * i + i] = sp.sqrt(probability)
    expected = [(sp.Rational(1, 4), 0),
                (sp.Rational(3, 32), sp.Rational(5, 32)),
                (sp.Rational(5, 128), sp.Rational(27, 128))]
    trajectory = []
    previous_hole = expected[0][0]
    for ticks, (hole_energy, radiation_energy) in enumerate(expected):
        retained = instrument.retain(initial, ticks, reference_dimension=4)
        assert sp.simplify((retained.ket.H * retained.ket)[0]) == 1
        assert retained.reference_density == sp.diag(*probabilities)
        assert retained.hole_energy == hole_energy
        assert retained.radiation_energy == radiation_energy
        assert retained.hole_energy + retained.radiation_energy == sp.Rational(1, 4)
        assert retained.hole_energy <= previous_hole
        previous_hole = retained.hole_energy
        reduced = sp.diag(*probabilities)
        for _ in range(ticks):
            reduced = instrument.apply_density(reduced)
        assert clean(reduced - retained.hole_density) == sp.zeros(4)
        trajectory.append({'ticks': ticks, 'physical_time': str(ticks * sp.log(2)),
                           'Hole_energy': str(hole_energy),
                           'retained_radiation_energy': str(radiation_energy),
                           'retained_registers': ticks,
                           'total_pure_state_dimension': retained.ket.rows,
                           'reference_marginal': 'UNCHANGED exact thermal purification marginal'})

    # The coupling is part of the model, not an external reveal.
    dark = build_emission_instrument(energies, native, primary_scale=scale,
                                     coupling=0, tick=sp.log(2), frequency_scale=1)
    assert all(k == sp.zeros(4) for k in dark.kraus[1:])
    dark_state = dark.retain(initial, 2, reference_dimension=4)
    assert dark_state.radiation_energy == 0
    assert dark_state.hole_energy == sp.Rational(1, 4)
    source_files = ['src/six_birds_bh/radiation_instrument.py',
                    'scripts/check_radiation_instrument_model.py']
    return {'schema': 'exact-retained-radiation-model-replay-v1', 'status': 'PASS',
            'arithmetic': 'Exact symbolic rational/algebraic complex matrices',
            'input': {'Hole_energies': list(energies),
                      'native_B': [[str(x) for x in row] for row in native.tolist()],
                      'primary_scale': str(scale), 'coupling': 'sqrt2',
                      'frequency_scale': '1', 'physical_tick': 'log2',
                      'thermal_beta': 'log3', 'Ref_dimension': 4},
            'frequency_labels': ['vacuum', 'frequency1'],
            'quantum_checks': ['CPTP completeness and actual vacuum isometry',
                              'Constructed full unitary commutes with total energy',
                              'Same Kraus operators repeated with fresh vacuum registers',
                              'All radiation and Ref retained coherently',
                              'Reduced Hole agrees with exact iterated channel',
                              'Nontrivial degenerate rate block retained'],
            'trajectory': trajectory,
            'zero_coupling_control': 'No radiation; original free-H phase and Hole energy retained',
            'source_files_sha256': {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
                                    for p in source_files},
            'scope': 'Explicit small finite-source interaction model; no native ensemble or black-hole physical identification',
            'old_producers_replayed': 0, 'large_jobs': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='create the immutable first replay if absent')
    args = parser.parse_args()
    result = replay()
    path = ROOT / 'review/work/P6_REPLICA/source_selection_radiation_instrument_model_v01.json'
    if path.exists():
        assert json.loads(path.read_text()) == result, 'recorded replay differs from current model'
    elif args.write:
        with path.open('x') as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write('\n')
    else:
        raise SystemExit('replay artifact is absent; use --write for its first construction')
    print('PASS: exact replay, constructed conserving unitary, two retained emissions, unchanged Ref and dark-coupling control')


if __name__ == '__main__':
    main()
