#!/usr/bin/env python3
"""Check coherent streaming compression against actual emitted histories."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))

from six_birds_bh.radiation_instrument import build_emission_instrument
from six_birds_bh.radiation_receiver import compress_radiation


def clean(matrix):
    return sp.Matrix(matrix).applyfunc(sp.simplify)


def replay():
    # The physical tick is 2*pi, so integer energy phases are exactly one.
    # The declared native entries give two collective jumps of equal scale.
    rate = sp.log(2) / (2 * sp.pi)
    native = sp.Matrix([[0, sp.sqrt(2*rate), sp.sqrt(3*rate/2)],
                        [sp.sqrt(2*rate), 0, sp.sqrt(2*rate)],
                        [sp.sqrt(3*rate/2), sp.sqrt(2*rate), 0]])
    instrument = build_emission_instrument(
        (0, 1, 2), native, primary_scale=1, coupling=1,
        tick=2*sp.pi, frequency_scale=1)
    expected = [sp.diag(1, 1/sp.sqrt(2), sp.Rational(1, 2)),
                sp.Matrix([[0, 1/sp.sqrt(2), 0],
                           [0, 0, sp.sqrt(sp.Rational(3, 8))], [0, 0, 0]]),
                sp.Matrix([[0, 0, sp.sqrt(sp.Rational(3, 8))], [0, 0, 0], [0, 0, 0]])]
    assert len(instrument.kraus) == 3
    assert all(clean(k-e) == sp.zeros(3) for k, e in zip(instrument.kraus, expected))
    cases = []
    for ticks in (1, 4):
        compressed = compress_radiation(instrument, ticks)
        embedding = sp.Matrix(compressed.radiation_embedding())
        size = compressed.memory_dimension
        assert clean(embedding.H * embedding) == sp.eye(size)
        assert size <= 9
        local_dimensions = []
        for stage in compressed.stages:
            unitary = sp.Matrix(stage.decompression_unitary())
            assert clean(unitary.H * unitary) == sp.eye(unitary.rows)
            assert unitary[:, :stage.memory_dimension] == stage.embedding
            local_dimensions.append(stage.interaction_dimension)
        histories = []
        for i in range(3):
            ket = sp.eye(3)[:, i]
            retained = instrument.retain(ket, ticks)
            full = sp.Matrix(retained.ket).reshape(3, 3**ticks)
            reconstructed = sp.Matrix.vstack(*[
                (embedding * compressed.coefficients[:, h*3+i]).T for h in range(3)])
            assert clean(reconstructed-full) == sp.zeros(3, 3**ticks)
            histories.append(full)
        # All nine matrix units verify the entire outgoing channel, hence any Ref.
        for i in range(3):
            for j in range(3):
                full_output = histories[i].T * histories[j].conjugate()
                reduced = compressed.output_matrix_unit(i, j)
                assert clean(embedding*reduced*embedding.H-full_output) == sp.zeros(3**ticks)
        a = sp.Matrix(compressed.coefficients[:, :3])
        gain = clean(a.H*a)
        eta = sp.Rational(3, 2)*sp.Rational(1, 2)**ticks-sp.Rational(1, 2)*sp.Rational(1, 4)**ticks
        assert gain == sp.diag(1, 1-sp.Rational(1, 2)**ticks, 1-eta)
        w = clean(a * sp.diag(*[1/sp.sqrt(gain[i, i]) for i in range(3)]))
        assert clean(w.H*w) == sp.eye(3)
        complement = clean(sp.eye(size)-w*w.H)
        tau = sp.diag(1, 0, 0)
        decoded = {}
        for i in range(3):
            for j in range(3):
                output = compressed.output_matrix_unit(i, j)
                decoded[i, j] = clean(w.H*output*w+sp.trace(complement*output)*tau)
                assert sp.simplify(sp.trace(decoded[i, j])-int(i == j)) == 0
        bell = sp.zeros(9, 1)
        for i in range(3):
            bell[i*3+i] = 1/sp.sqrt(3)
        decoded_bell = sp.zeros(9)
        for i in range(3):
            for j in range(3):
                unit = sp.zeros(3); unit[i, j] = 1
                decoded_bell += sp.kronecker_product(decoded[i, j], unit)/3
        assert clean(decoded_bell-decoded_bell.H) == sp.zeros(9)
        assert sp.simplify(sp.trace(decoded_bell)-1) == 0
        fidelity = sp.simplify((bell.H*decoded_bell*bell)[0])
        assert float(sp.N(fidelity, 30)) >= 1-float(3*eta)
        cases.append({
            'ticks': ticks, 'retained_radiation_dimension': 3**ticks,
            'memory_support_dimensions': [s.memory_dimension for s in compressed.stages],
            'local_interaction_dimensions': local_dimensions,
            'all_matrix_units_checked': 9, 'gain_minimum': str(1-eta),
            'excited_probability_bound': str(eta), 'diamond_bound': str(3*eta),
            'decoded_Bell_fidelity_exact': str(fidelity),
            'decoded_Bell_fidelity_numeric': str(sp.N(fidelity, 25))})
    files = ['src/six_birds_bh/radiation_instrument.py',
             'src/six_birds_bh/radiation_receiver.py',
             'scripts/check_streaming_radiation_receiver.py']
    return {'schema': 'streaming-radiation-receiver-exact-control-v1', 'status': 'PASS',
            'input': {'Hole_energies': [0, 1, 2], 'physical_tick': '2*pi',
                      'native_B': [[str(x) for x in row] for row in native.tolist()],
                      'primary_scale': '1', 'coupling': '1', 'frequency_scale': '1'},
            'cases': cases,
            'checks': ['Actual collective emission Kraus operators, not an external reveal',
                       'Every local support factor extends to a coherent unitary',
                       'All Hole input/output amplitudes agree with full retained histories',
                       'All nine outgoing matrix units agree, preserving arbitrary Ref',
                       'Ground polar decoder is CPTP and retains the declared gain',
                       'Nontrivial repeated emissions compress 81 histories to bounded memory'],
            'source_files_sha256': {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in files},
            'scope': 'Exact synthetic finite source; local arbitrary unitaries verified. No numerical Clifford+T synthesis, native ensemble sampling, source-independent efficient preprocessing or physical work bound claimed.',
            'accepted_reviews_repeated': 0, 'old_producers_replayed': 0, 'large_jobs': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    result = replay()
    path = ROOT/'review/work/P6_REPLICA/source_selection_streaming_radiation_receiver_controls_v01.json'
    if path.exists():
        assert json.loads(path.read_text()) == result, 'immutable receiver replay differs'
    elif args.write:
        with path.open('x') as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write('\n')
    else:
        raise SystemExit('receiver replay is absent; use --write for the first run')
    print('PASS: coherent streaming receiver, local unitaries, all matrix units and arbitrary-Ref return')


if __name__ == '__main__':
    main()
