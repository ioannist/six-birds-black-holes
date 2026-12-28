#!/usr/bin/env python3
"""Exact witnesses for the two premises of the same-cut obstruction."""

import json

import sympy as sp

from check_coherent_models import StabilizerState, full_stabilizer_density, reduced, require


def basis_projector(bit):
    ket = sp.eye(2)[:, bit]
    return ket * ket.T


def check_controls():
    for bit in (0, 1):
        label = basis_projector(bit)

        # Two closed physical wires. Emit wire 0, with no gates at the cut.
        closed = StabilizerState(2)
        if bit:
            closed.gate("x", 0)
            closed.gate("x", 1)
        state = full_stabilizer_density(closed)
        radiation = reduced(state, [0], 2)
        hole = reduced(state, [1], 2)
        require(sp.trace(state) == sp.trace(state**2) == 1, "closed pure source")
        require(radiation == hole == label, "closed input is read on both one-wire sides")
        require(sp.trace(radiation**2) == 1 > sp.Rational(1, 2), "cut-one purity misses saturation")

        # Wires 0 and 1 are emitted, wire 2 is the hole, and wire 3 is external.
        open_source = StabilizerState(4)
        if bit:
            open_source.gate("x", 0)
            open_source.gate("x", 2)
        open_source.gate("h", 1)
        open_source.gate("cx", 1, 3)
        joint = full_stabilizer_density(open_source)
        physical = reduced(joint, [2, 1, 0], 4)
        # The tensor factor for the first emitted wire is the high bit.
        radiation = reduced(joint, [1, 0], 4)
        hole = reduced(joint, [2], 4)
        require(sp.trace(joint) == sp.trace(joint**2) == 1, "pure source with an external wire")
        require(sp.trace(physical) == 1 and sp.trace(physical**2) == sp.Rational(1, 2),
                "the three physical wires alone are mixed")
        require(radiation == sp.kronecker_product(label, sp.eye(2) / 2), "actual emitted two-wire state")
        require(sp.trace(radiation**2) == sp.Rational(1, 2), "cut-two entropy equals the closed bound of one")
        require(hole == label, "the smaller one-wire hole reads the label")
        require(sp.trace(sp.kronecker_product(label, sp.eye(2)) * radiation) == 1,
                "the same label is read on the emitted radiation")

    require(basis_projector(0) * basis_projector(1) == sp.zeros(2), "the two labels have orthogonal support")
    return {"closed_unsaturated_inputs": 2, "open_saturated_inputs": 2, "exact": True}


if __name__ == "__main__":
    print(json.dumps(check_controls()))
