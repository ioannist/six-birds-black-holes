#!/usr/bin/env python3
"""Verify the exact Toffoli word and controlled U(2) identity of the streaming decoder."""

import sympy as sp


def on_wires(matrix, wires, width):
    """Place a matrix on its named wires in the computational basis."""
    result = sp.zeros(2**width)
    for column in range(2**width):
        source = sum(((column >> wire) & 1) << (len(wires) - 1 - j)
                     for j, wire in enumerate(wires))
        for target in range(2**len(wires)):
            row = column
            for j, wire in enumerate(wires):
                bit = (target >> (len(wires) - 1 - j)) & 1
                row = (row & ~(1 << wire)) | (bit << wire)
            result[row, column] = matrix[target, source]
    return result


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_toffoli():
    hadamard = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
    phase = sp.diag(1, (1 + sp.I) / sp.sqrt(2))
    cx = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    alphabet = {"h": hadamard, "t": phase, "tdg": phase.H, "cx": cx}
    word = [
        ("h", (2,)), ("t", (0,)), ("t", (1,)), ("t", (2,)),
        ("cx", (0, 1)), ("tdg", (1,)), ("cx", (0, 1)),
        ("cx", (0, 2)), ("tdg", (2,)), ("cx", (0, 2)),
        ("cx", (1, 2)), ("tdg", (2,)), ("cx", (1, 2)),
        ("cx", (0, 2)), ("cx", (1, 2)), ("t", (2,)),
        ("cx", (1, 2)), ("cx", (0, 2)), ("h", (2,)),
    ]
    actual = sp.eye(8)
    for gate, wires in word:
        actual = (on_wires(alphabet[gate], wires, 3) * actual).applyfunc(sp.simplify)
    target = sp.zeros(8)
    for column in range(8):
        target[column ^ (4 if column & 3 == 3 else 0), column] = 1
    require(actual == target, "the native word differs from Toffoli")
    require(len(word) == 19, "the Toffoli word has a different length")
    require(sum(gate in {"t", "tdg"} for gate, _ in word) == 7, "incorrect T count")
    return cx


def verify_controlled_u2(cx):
    # a and b are the quarter-angle phases for the two z rotations.
    # c and s are cos(theta/4) and sin(theta/4). h is the U(2) phase.
    a, b, h = sp.symbols("a b h", nonzero=True)
    c, s = sp.symbols("c s", real=True)

    def z(w):
        return sp.diag(1 / w, w)

    def y(cosine, sine):
        return sp.Matrix([[cosine, -sine], [sine, cosine]])

    left = z(a**2) * y(c, s)
    middle = y(c, -s) * z(1 / (a * b))
    right = z(b / a)
    phase = sp.diag(1, h)

    def on_target(gate):
        return sp.kronecker_product(sp.eye(2), gate)

    desired = sp.diag(sp.eye(2), h * z(a**2) * y(c**2 - s**2, 2*c*s) * z(b**2))
    without_phase = on_target(left) * cx * on_target(middle) * cx * on_target(right)
    actual = sp.kronecker_product(phase, sp.eye(2)) * without_phase

    def reduce(entry):
        # Clear the invertible phase variables and reduce using c²+s²=1.
        numerator, _ = sp.cancel(entry).as_numer_denom()
        return sp.rem(numerator, c**2 + s**2 - 1, c)

    require((actual - desired).applyfunc(reduce) == sp.zeros(4),
            "controlled factorization fails as a symbolic matrix identity")
    require((without_phase - desired).applyfunc(reduce) != sp.zeros(4),
            "the controlled relative-phase omission passed")


def verify_streaming_native_primitives():
    verify_controlled_u2(verify_toffoli())
    return (
        "exact 19-gate Toffoli with 7 T/TDG gates\n"
        "exact controlled U(2) factorization for the Euler-angle parameters\n"
        "control-phase omission rejected"
    )


if __name__ == "__main__":
    print(verify_streaming_native_primitives())
