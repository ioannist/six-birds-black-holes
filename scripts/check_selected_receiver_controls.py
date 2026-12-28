#!/usr/bin/env python3
"""Exact finite controls for the prescribed selected-source interior receiver."""

import json
from itertools import product

import sympy as sp

from check_coherent_models import require
from check_history_models import g
from check_multiwire_program_models import clean, gate_matrix


BITS = tuple(product(range(2), repeat=2))


def compose_gates(wire_count, word):
    result = sp.eye(2**wire_count)
    for gate in word:
        result = gate_matrix(wire_count, gate) * result
    return result


def check_occupied_gates():
    # Physical order on one cell is vacuum, occupied 0, occupied 1.
    occupied = sp.eye(3)[:, 1:]
    number = occupied * occupied.H
    pair = sp.kronecker_product(occupied, occupied)
    pair_number = sp.kronecker_product(number, number)
    mark_one = occupied[:, 1] * occupied[:, 1].H
    h = gate_matrix(1, g("h", 0))
    x = gate_matrix(1, g("x", 0))
    cx = gate_matrix(2, g("cx", 1, 0))

    # Each entry specifies A/pi and its supporting spectral projection.
    # exp(-i*pi*a*P) = I + (exp(-i*pi*a)-1)*P for P^2=P.
    gates = (
        ("H", 1, (number - occupied * h * occupied.H) / 2, occupied, h, number),
        (
            "CX",
            1,
            sp.kronecker_product(mark_one, number - occupied * x * occupied.H) / 2,
            pair,
            cx,
            pair_number,
        ),
        ("S", sp.Rational(3, 2), mark_one, occupied, gate_matrix(1, g("s", 0)), number),
        ("T", sp.Rational(7, 4), mark_one, occupied, gate_matrix(1, g("t", 0)), number),
    )
    for name, scale, projector, embedding, logical, support in gates:
        require(clean(projector.H - projector) == sp.zeros(projector.rows), f"{name} Hermitian generator")
        require(clean(projector**2 - projector) == sp.zeros(projector.rows), f"{name} positive projection")
        require(0 < scale <= 2, f"{name} positive drive and coefficient at most two")
        require(projector * (sp.eye(projector.rows) - support) == sp.zeros(projector.rows),
                f"{name} generator vanishes outside its occupied support")
        if name == "CX":
            for local_number in (sp.kronecker_product(number, sp.eye(3)),
                                 sp.kronecker_product(sp.eye(3), number)):
                require(projector * local_number == local_number * projector,
                        "CX separately preserves occupation at each cell")
        phase = sp.expand_complex(sp.exp(-sp.I * sp.pi * scale))
        pulse = sp.eye(projector.rows) + (phase - 1) * projector
        require(clean(pulse * embedding - embedding * logical) == sp.zeros(*embedding.shape),
                f"{name} exponential implements the literal native gate")
        require(clean(pulse.H * pulse) == sp.eye(projector.rows), f"{name} unitary on the entire cell")
    return [name for name, *_ in gates]


def check_fine_readout():
    # A and B label the two stations. Each bank starts in |00> before
    # separation. In the 4-wire parity circuit the high two wires are data.
    pointer_wires = (1, 0)
    preparation = [g("h", 1), g("cx", 1, 0)]
    bank = compose_gates(len(pointer_wires), preparation)[:, 0]
    expected_bell = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    require(bank == expected_bell, "independent EPR bank preparation")
    couplings = [g("cx", data, pointer) for data, pointer in zip((3, 2), pointer_wires)]
    lifted = compose_gates(4, couplings) * sp.kronecker_product(sp.eye(4), bank)
    zz = {
        record: lifted.extract([4 * a + 2 * record[0] + record[1] for a in range(4)], range(4))
        for record in BITS
    }
    basis_change = [g("h", 1), g("h", 0)]
    rotated = compose_gates(2, basis_change)
    xx = {record: clean(rotated * kraus * rotated) for record, kraus in zz.items()}

    ops = {}
    yes_effect = sp.zeros(4)
    for z_record, x_record in product(BITS, repeat=2):
        z_parity = z_record[0] ^ z_record[1]
        x_parity = x_record[0] ^ x_record[1]
        bell = (sp.eye(4)[:, z_parity] + (-1)**x_parity * sp.eye(4)[:, 3 - z_parity]) / sp.sqrt(2)
        projector = bell * bell.H
        k = clean(xx[x_record] * zz[z_record])
        require(k == projector / 2, f"literal fine Kraus operator for {z_record + x_record}")
        ops[z_record + x_record] = k
        if z_parity == x_parity == 0:
            yes_effect += k.H * k

    require(sum((k.H * k for k in ops.values()), sp.zeros(4)) == sp.eye(4),
            "all 16 records make one complete instrument")
    require(yes_effect == expected_bell * expected_bell.H, "sum of the four YES effects")
    # The named ideal comparison puts the Bell factor on the two ports and
    # the untouched diary in the other cell. Its YES effect is the identity
    # on the whole diary input, so it remains the identity with any reference.
    ideal = sp.kronecker_product(expected_bell, sp.eye(2))
    require(ideal.H * sp.kronecker_product(yes_effect, sp.eye(2)) * ideal == sp.eye(2),
            "unit ideal score on every diary input")
    return {
        "visible_records": len(ops),
        "yes_records": sum(za == zb and xa == xb for za, zb, xa, xb in ops),
        "private_epr_pairs": 2,
        "private_qubits": 2 * len(pointer_wires),
        "native_gate_calls": 2 * len(preparation) + 2 * len(couplings) + 2 * len(basis_change),
        "local_z_reads": 2 * len(pointer_wires),
    }


def check_drive_budget():
    # On a normalized slot x(1-x) is at most 1/4, and is at least 3/16
    # on its central half. The standard bump then has supremum e^-4
    # and integral at least e^(-16/3)/2. Bound their ratio exactly.
    x = sp.symbols("x", real=True)
    require(sp.expand(x * (1 - x) - (sp.Rational(1, 4) - (x - sp.Rational(1, 2))**2)) == 0,
            "bump central interval quadratic")
    center_radius = sp.Rational(1, 4)
    central_lower = sp.Rational(1, 4) - center_radius**2
    exponent = 1 / central_lower - 4
    last_term = 8
    partial = sum(exponent**j / sp.factorial(j) for j in range(last_term + 1))
    first_omitted = exponent**(last_term + 1) / sp.factorial(last_term + 1)
    ratio_bound = exponent / (last_term + 2)
    normalization_cap = 8
    require(0 <= ratio_bound < 1 and
            (partial + first_omitted / (1 - ratio_bound)) / (2 * center_radius) < normalization_cap,
            "exact geometric bound on the normalization ratio")
    # Scaling by a slot duration Delta_tau/G and by the gate coefficients
    # checked above gives the prescribed 16*pi*G/Delta_tau bound.
    early_reservation = sp.Rational(1, 2**16)
    require(early_reservation < sp.Rational(1, 10000), "total early slot reservation")
    return {
        "proper_drive_coefficient": 2 * normalization_cap,
        "early_slot_reservation": f"{early_reservation} of M",
    }


def check_receiver_controls():
    return {
        "status": "PASS",
        "occupied_gates": check_occupied_gates(),
        "fine_bell_readout": check_fine_readout(),
        "drive_budget": check_drive_budget(),
    }


if __name__ == "__main__":
    print(json.dumps(check_receiver_controls(), sort_keys=True))
