"""Challenge the generator-row return using full dense and finite-image data."""

import itertools
from functools import reduce
from operator import xor

import sympy as sp

from six_birds_bh.circuits import DenseState
from six_birds_bh.orbits import two_qubit_orbit
from six_birds_bh.stabilizer import Pauli, StabilizerState, binary_rank
from test_evaporation import pauli_matrix


def test_every_orbit_cut_row_kernel_returns_actual_support_and_purity():
    # Image cardinality is computed by exhaustive coefficient enumeration,
    # independently of the pivot/elimination algorithm under test.
    orbit = two_qubit_orbit()
    assert len(orbit['states']) == 60
    for gates in orbit['words']:
        state = StabilizerState(2)
        dense = DenseState(2)
        for gate in gates:
            state.gate(gate['name'], *gate['wires'])
            dense.gate(gate['name'], *gate['wires'])
        for radiation in [(), (0,), (1,), (0, 1)]:
            outside = 3 ^ sum(1 << q for q in radiation)
            rows = [(g.x & outside) | ((g.z & outside) << 2)
                    for g in state.generators]
            images, kernel, supported = set(), set(), set()
            for coefficients in itertools.product([0, 1], repeat=2):
                image = reduce(xor, (row for row, bit in zip(rows, coefficients) if bit), 0)
                images.add(image)
                operator = Pauli(0, 0)
                for bit, generator in zip(coefficients, state.generators):
                    if bit:
                        operator = operator.multiply(generator)
                if image == 0:
                    kernel.add(coefficients)
                if not (operator.x | operator.z) & outside:
                    supported.add(coefficients)
            assert kernel == supported
            assert len(kernel) * len(images) == 4
            rank = binary_rank(rows)
            assert len(images) == 1 << rank
            entropy = len(radiation) - (2 - rank)
            assert state.entropy_bits(radiation) == entropy
            assert dense.purity(radiation) == sp.Rational(1, 1 << entropy)


def test_full_generator_recognition_rejects_sign_erasure_which_rank_cannot_see():
    # H,Sdg gives -Y on wire 0, while X gives -Z on wire 1. Both phase
    # contributions matter to the source projector and disappear from rank.
    gates = [('h', (0,)), ('sdg', (0,)), ('x', (1,)), ('cx', (0, 1))]
    columns = []
    for basis in range(4):
        dense = DenseState(2)
        dense.vector = [sp.Integer(i == basis) for i in range(4)]
        for name, wires in gates:
            dense.gate(name, *wires)
        columns.append(sp.Matrix(dense.vector))
    unitary = sp.Matrix.hstack(*columns)
    state = StabilizerState(2)
    for name, wires in gates:
        state.gate(name, *wires)
    corrupted = tuple(Pauli(g.x, g.z, (g.phase + 2) % 4) for g in state.generators)
    # Still a legal pure stabilizer state, but it is a different circuit output.
    other = StabilizerState(2, corrupted)
    for q, (actual, wrong) in enumerate(zip(state.generators, corrupted)):
        transported = (unitary * pauli_matrix(Pauli(0, 1 << q), 2) *
                       unitary.conjugate().T).applyfunc(sp.simplify)
        assert transported == pauli_matrix(actual, 2)
        assert transported != pauli_matrix(wrong, 2)
    for radiation in [(), (0,), (1,), (0, 1)]:
        assert state.entropy_bits(radiation) == other.entropy_bits(radiation)
    assert sum((pauli_matrix(g, 2) for g in state.group()), sp.zeros(4)) != sum(
        (pauli_matrix(g, 2) for g in other.group()), sp.zeros(4))
