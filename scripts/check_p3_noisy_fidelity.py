#!/usr/bin/env python3
"""Exact original C.1/C.2 noisy evaporation and recovery controls.

Independent matrix model over Q(sqrt(2), i), using the declared H/CX/T word.
The all-channel theorem belongs to Lean; the finite channel and ancilla checks
here do not extrapolate to a universal claim. No solver or floating tolerance
is used to decide any check. Physical wires are D,Z; formation and E_F are
one-dimensional. The public joint chart is Ref,D,Z.
"""

from __future__ import annotations

import itertools
import json

import sympy as s


I2 = s.eye(2)
X = s.Matrix([[0, 1], [1, 0]])
Y = s.Matrix([[0, -s.I], [s.I, 0]])
Z = s.diag(1, -1)
H = s.Matrix([[1, 1], [1, -1]]) / s.sqrt(2)
T = s.diag(1, (1 + s.I) / s.sqrt(2))
ZERO = s.Matrix([1, 0])
BELL = s.Matrix([1, 0, 0, 1]) / s.sqrt(2)
PHI = BELL * BELL.H
Q = (2 + s.sqrt(2)) / 4
P = 1 - Q


def clean(matrix):
    return matrix.applyfunc(s.simplify)


def equal(left, right):
    if isinstance(left, s.MatrixBase):
        assert left.shape == right.shape
        assert all(s.simplify(x) == 0 for x in left - right), (left, right)
    else:
        assert s.simplify(left - right) == 0, (left, right)


def nonnegative(value):
    assert s.simplify(value).is_nonnegative is True, value


def density(ket):
    return clean(ket * ket.H)


def encoded(op):
    return density(s.kronecker_product(I2, op) * BELL)


def trace_out(matrix, wires, keep):
    """Partial trace in the explicitly declared big-endian wire chart."""
    discarded = tuple(i for i in range(wires) if i not in keep)
    values = list(itertools.product((0, 1), repeat=len(keep)))
    hidden = list(itertools.product((0, 1), repeat=len(discarded)))

    def index(visible, rest):
        bits = [0] * wires
        for i, bit in zip(keep, visible):
            bits[i] = bit
        for i, bit in zip(discarded, rest):
            bits[i] = bit
        return sum(bit << (wires - i - 1) for i, bit in enumerate(bits))

    return clean(s.Matrix([
        [sum(matrix[index(a, rest), index(b, rest)] for rest in hidden)
         for b in values] for a in values
    ]))


def fidelity(matrix):
    value = s.simplify(s.trace(PHI * matrix))
    equal(s.im(value), 0)
    return s.re(value)


def channel(operators, matrix):
    complete = sum((op.H * op for op in operators), s.zeros(2))
    equal(complete, I2)
    return clean(sum((s.kronecker_product(I2, op) * matrix *
                      s.kronecker_product(I2, op.H) for op in operators),
                     s.zeros(4)))


def run():
    cx = s.Matrix([[1, 0, 0, 0], [0, 1, 0, 0],
                   [0, 0, 0, 1], [0, 0, 1, 0]])
    hz = s.kronecker_product(I2, H)
    hd = s.kronecker_product(H, I2)
    tz = s.kronecker_product(I2, T)
    word = [hz, cx, tz, cx, hz]
    noise = s.eye(4)
    for gate in word:
        noise = clean(gate * noise)
    zeta = (1 + s.I) / s.sqrt(2)
    alpha, beta = (1 + zeta) / 2, (1 - zeta) / 2
    equal(noise, alpha * s.eye(4) + beta * s.kronecker_product(Z, X))
    equal(noise.H * noise, s.eye(4))
    equal(alpha * s.conjugate(alpha), Q)
    equal(beta * s.conjugate(beta), P)
    equal(Q + P, 1)
    nonnegative(P)
    nonnegative(Q - P)
    nonnegative(Q - s.Rational(17, 20))
    assert s.simplify(Q - s.Rational(17, 20)).is_positive is True
    assert s.simplify(1 - Q).is_positive is True

    # exp(-i*pi*ZX/8), up to a common phase, directly at every complex entry.
    phase = s.cos(s.pi / 8) + s.I * s.sin(s.pi / 8)
    equal(alpha, phase * s.cos(s.pi / 8))
    equal(beta, -s.I * phase * s.sin(s.pi / 8))
    equal(phase * s.conjugate(phase), 1)
    equal(s.cos(s.pi / 8)**2, Q)

    initial = s.kronecker_product(BELL, ZERO)
    models = {}
    native_zero_outputs = 0
    channel_checks = 0
    channels = {
        "identity": [I2], "H": [H], "S": [s.diag(1, s.I)],
        "T": [T], "X": [X], "Z": [Z],
        "reset_zero": [s.Matrix([[1, 0], [0, 0]]),
                       s.Matrix([[0, 1], [0, 0]])],
        "dephase_Z": [(I2 + Z) / 2, (I2 - Z) / 2],
        "amplitude_damping_half": [s.diag(1, 1 / s.sqrt(2)),
                                   s.Matrix([[0, 1 / s.sqrt(2)], [0, 0]])],
    }
    for prep in (False, True):
        unitary = clean(noise * (hd if prep else s.eye(4)))
        full_ket = clean(s.kronecker_product(I2, unitary) * initial)
        full = density(full_ket)
        early = trace_out(full, 3, (0, 1))
        encoder = H if prep else I2
        branches = [encoded(op * encoder) for op in (I2, Z, X, Y)]
        equal(early, Q * branches[0] + P * branches[1])
        equal(trace_out(early, 2, (0,)), I2 / 2)
        equal(sum(branches, s.zeros(4)), s.eye(4))
        for a, b in itertools.product(range(4), repeat=2):
            equal(branches[a] * branches[b], branches[a] if a == b else s.zeros(4))
        # Explicit positive upper certificate on the actual, derived input.
        gap = Q * s.eye(4) - early
        equal(gap, (Q - P) * branches[1] + Q * branches[2] + Q * branches[3])
        decoder = H if prep else I2
        equal(fidelity(channel([decoder], early)), Q)
        equal(fidelity(early), P / 2 if prep else Q)
        for operators in channels.values():
            output = channel(operators, early)
            nonnegative(Q - fidelity(output))
            branch_sum = sum(fidelity(channel(operators, branches[i])) for i in (0, 1))
            nonnegative(1 - branch_sum)
            channel_checks += 1

        if prep:
            for ancillas in range(4):
                blank = s.zeros(2**ancillas, 1)
                blank[0] = 1
                with_ancillas = s.kronecker_product(early, density(blank))
                for output_wire in range(1, 2 + ancillas):
                    output = trace_out(with_ancillas, 2 + ancillas, (0, output_wire))
                    expected = early if output_wire == 1 else s.kronecker_product(I2 / 2, density(ZERO))
                    equal(output, expected)
                    equal(fidelity(output), P / 2 if output_wire == 1 else s.Rational(1, 4))
                    assert s.simplify(s.Rational(17, 20) - fidelity(output)).is_positive is True
                    native_zero_outputs += 1

        # At cut2 both physical wires have emitted: the same alphabet inverse
        # acts only on radiation and restores the WHOLE Ref/physical state.
        restored = clean(s.kronecker_product(I2, unitary.H) * full_ket)
        equal(density(restored), density(initial))
        equal(fidelity(trace_out(density(restored), 3, (0, 1))), 1)
        models["C2_prep_H" if prep else "C1_no_prep"] = {
            "source_gates": 6 if prep else 5,
            "source_T_gates": 1,
            "early_exact_optimum": str(Q),
            "attaining_decoder": "H" if prep else "identity",
            "identity_fidelity": str(s.simplify(fidelity(early))),
            "terminal_inverse_gates": 6 if prep else 5,
        }

    # No emitted radiation at cut0: independent outputs cannot carry Ref.
    for prepared in (ZERO, s.Matrix([0, 1]), s.Matrix([1, 1]) / s.sqrt(2),
                     s.Matrix([1, s.I]) / s.sqrt(2)):
        equal(fidelity(s.kronecker_product(I2 / 2, density(prepared))), s.Rational(1, 4))

    return {
        "status": "PASS", "arithmetic": "exact SymPy Q(sqrt(2), i) and exact trig identities",
        "source": "literal H_Z,CX_DZ,T_Z,CX_DZ,H_Z; optional initial H_D",
        "source_scope": "original D1/F0/Z1; trivial formation and E_F",
        "joint_chart": "Ref,D,Z", "physical_clocks": [0, 1, 2],
        "models": models, "complete_channel_controls": len(channels),
        "actual_channel_checks": channel_checks,
        "zero_gate_selected_outputs": native_zero_outputs,
        "fresh_ancillas_checked": [0, 1, 2, 3],
        "tolerance": "3/20", "approximate_optimal_time": 1, "exact_optimal_time": 2,
        "all_channel_upper_certificate": "actual gap=(q-p)Q+qR+qS with positive orthogonal Bell projectors",
        "universal_scope": "finite controls are model evidence; arbitrary channels/caps require Lean",
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
