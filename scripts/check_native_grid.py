#!/usr/bin/env python3
"""New tiny exact proposal-quantizer check; no accepted source fixtures rerun.

The physical circuit is checked on all columns using the existing independent
P51 Fraction engine, then against a literal exact matrix and state. Bins are
certified by rational/cyclotomic powers; no float or evaluated logarithm is
used for a zero, tie, domain, endpoint, or bin certificate.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from six_birds_bh import native_grid as grid
from six_birds_bh import native_source as native
from six_birds_bh.circuits import Gate
import check_status_core as exact

SCHEMA = "native-nearest-up-grid-tiny-v1"
SOURCES = (
    "src/six_birds_bh/native_grid.py", "scripts/check_native_grid.py",
    "src/six_birds_bh/native_source.py", "scripts/check_status_core.py",
    "src/six_birds_bh/statuses.py", "src/six_birds_bh/circuits.py",
)
LEAN_SOURCE = "lean/SixBirdsBH/Limits/NativeNearestGrid.lean"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def decode(matrix):
    return [[tuple(Fraction(x) for x in entry) for entry in row]
            for row in native.encode_matrix(matrix)]


def sign_checks():
    cases = [((0, 0), 0), ((1, 0), 1), ((-1, 0), -1), ((0, 1), 1), ((0, -1), -1),
             ((1, -1), -1), ((-1, 1), 1), ((3, -2), 1), ((-3, 2), -1),
             ((99, -70), 1), ((-99, 70), -1), ((-1, -1), -1), ((1, 1), 1)]
    rows = []
    for value, expected in cases:
        need(grid.real_sign(value) == expected, "exact quadratic real sign")
        rows.append(dict(real_coefficients=list(map(str, value)), sign=expected))
    return rows


def endpoint_checks():
    rows = []
    for n in range(4):
        for raw_integer in range(n + 1):
            p = Fraction(1, 1 << raw_integer)
            for j in range(1, 5):
                index = grid.nearest_grid_index(p, n, j)
                need(index == raw_integer*j, "integer entropy endpoints must be exact")
                need(grid.nearest_grid_value(p, n, j) == raw_integer, "integer scalar grid value")
                need(grid.verify_half_open_bin(p, n, j, index), "endpoint half-open bin")
                need(not grid.verify_half_open_bin(p, n, j, index + 1), "reject adjacent wrong endpoint bin")
                rows.append(dict(N=n, purity=str(p), j=j, index=index,
                                 value=str(grid.nearest_grid_value(p, n, j))))
    return rows


def midpoint_and_shift_checks():
    midpoint = exact.q(0, Fraction(1, 2))  # sqrt(2)/2, raw entropy exactly 1/2.
    need(exact.mul(midpoint, midpoint) == exact.q(Fraction(1, 2)), "literal midpoint purity square")
    need(grid.nearest_grid_index(midpoint, 1, 1) == 1, "midpoint equality rounds upward")
    need(grid.verify_half_open_bin(midpoint, 1, 1, 1), "midpoint belongs to upper bin")
    need(not grid.verify_half_open_bin(midpoint, 1, 1, 0), "midpoint excluded from lower bin")
    samples = [(Fraction(1), 0), (Fraction(1, 2), 1), (Fraction(1, 4), 2),
               (Fraction(5, 8), 2), (midpoint, 1)]
    shifts = []
    for p, n in samples:
        for j in range(1, 5):
            shifted = exact.scale(grid.exact_real(p), Fraction(1, 2))
            before, after = grid.nearest_grid_index(p, n, j), grid.nearest_grid_index(shifted, n+1, j)
            need(after == before+j, "purity/2 gives exact +1 entropy-grid shift")
            need(grid.nearest_grid_value(shifted, n+1, j) == grid.nearest_grid_value(p, n, j)+1,
                 "exact scalar +1 shift")
            need(grid.verify_half_open_bin(shifted, n+1, j, after), "shifted exact bin")
            shifts.append(dict(purity=exact.es(grid.exact_real(p)), N=n, j=j,
                               shifted_purity=exact.es(shifted), old_index=before, new_index=after))
    return dict(purity=exact.es(midpoint), power_two=exact.es(exact.mul(midpoint, midpoint)),
                N=1, j=1, index=1, lower_bin_rejected=True), shifts


def physical_fixture():
    word = (Gate("h", (0,)), Gate("t", (0,)), Gate("h", (0,)),
            Gate("t", (0,)), Gate("h", (0,)), Gate("cx", (0, 1)))
    tokens = [[g.name, *g.wires] for g in word]
    independent = exact.propagate(2, tokens)
    need(decode(native.word_matrix(2, word)) == independent, "all physical columns and phases agree")
    need(exact.mm(exact.dag(independent), independent) == exact.eye(4), "physical fixture unitarity")
    # Closed form for H T H T H, then the literal CX row permutation.
    a = exact.q(Fraction(1, 2), Fraction(1, 4), Fraction(1, 2), Fraction(-1, 4))
    b = exact.q(0, Fraction(1, 4), 0, Fraction(1, 4))
    d = exact.q(Fraction(-1, 2), Fraction(1, 4), Fraction(-1, 2), Fraction(-1, 4))
    literal = [[a, exact.Z, b, exact.Z], [exact.Z, a, exact.Z, b],
               [exact.Z, b, exact.Z, d], [b, exact.Z, d, exact.Z]]
    need(independent == literal, "independently derived literal sixteen-entry matrix")
    history = native.NativeHistory(native.NativeSourceSpec(2, (0, 0, 6)), (word, ()))
    state = native.prepare_state(history, 1)
    expected_ket = [[a], [exact.Z], [exact.Z], [b]]
    need(decode(state.ket) == exact.col(independent, 0) == expected_ket, "actual |00> state column")
    reduced = exact.partial(exact.pure(expected_ket), 2, (0,))
    need(decode(state.density((0,))) == reduced, "actual selected physical marginal")
    need(reduced == [[exact.q(Fraction(3, 4)), exact.Z],
                     [exact.Z, exact.q(Fraction(1, 4))]], "literal selected marginal weights")
    purity = exact.tr(exact.mm(reduced, reduced))
    need(purity == exact.q(Fraction(5, 8)), "physical selected purity equals 5/8 exactly")
    p = Fraction(5, 8)
    need(grid.validate_purity(purity, 2) == purity, "physical input domain certified algebraically")
    values = []
    for j, expected in enumerate((1, 1, 2, 3), start=1):
        index = grid.nearest_grid_index(purity, 2, j)
        need(index == expected, "physical fixture nearest-up indices j=1..4")
        need(grid.nearest_grid_value(purity, 2, j) == Fraction(expected, j), "physical scalar grid value")
        need(grid.verify_half_open_bin(purity, 2, j, expected), "physical exact half-open bin")
        need(all(not grid.verify_half_open_bin(purity, 2, j, k)
                 for k in range(2*j+1) if k != expected), "reject every other original-grid bin")
        # Independent rational inequalities for this particular physical purity.
        power = p ** (2*j)
        lower = Fraction(2) ** (-(2*expected-1))
        upper = Fraction(2) ** (-(2*expected+1))
        need(power <= lower and power > upper,
             "independent rational midpoint-side inequalities")
        values.append(dict(j=j, index=index, value=str(Fraction(index, j)), power=str(power),
                           lower_closed_threshold=str(lower), upper_open_threshold=str(upper)))
    floor_index = sum(p <= Fraction(1, 1 << k) for k in range(1, 3))
    need(floor_index == 0 and values[0]["index"] == 1, "literal nearest-up differs from floor")
    return dict(n=2, word=tokens, clock=1, input="00", selected_physical_wires=[0],
                complete_phase_fixed_matrix=exact.enc(independent), state=exact.enc(expected_ket),
                marginal_density=exact.enc(reduced), purity=exact.es(purity),
                certified_domain=dict(purity_positive=True, purity_at_most_one=True,
                                      purity_at_least_two_to_minus_N=True, N=2),
                nearest_up=values, independent_floor_index_j1=floor_index,
                old_floor_implementation_or_fixture_rerun=False)


def rejection_checks():
    rows = []
    def reject(name, call):
        try:
            call()
        except (ValueError, TypeError, ZeroDivisionError):
            rows.append(name)
        else:
            raise ValueError("invalid grid input accepted: " + name)
    reject("zero_purity", lambda: grid.nearest_grid_index(0, 2, 1))
    reject("negative_purity", lambda: grid.nearest_grid_index(-1, 2, 1))
    reject("purity_greater_than_one", lambda: grid.nearest_grid_index(Fraction(9, 8), 2, 1))
    reject("raw_entropy_exceeds_N", lambda: grid.nearest_grid_index(Fraction(1, 8), 2, 1))
    reject("imaginary_purity", lambda: grid.nearest_grid_index(exact.J, 2, 1))
    reject("float_input", lambda: grid.nearest_grid_index(0.625, 2, 1))
    reject("float_coefficient", lambda: grid.nearest_grid_index((0.5, 0), 2, 1))
    reject("zero_precision", lambda: grid.nearest_grid_index(Fraction(5, 8), 2, 0))
    reject("boolean_precision", lambda: grid.nearest_grid_index(Fraction(5, 8), 2, True))
    reject("negative_N", lambda: grid.nearest_grid_index(Fraction(5, 8), -1, 1))
    need(not grid.verify_half_open_bin(Fraction(5, 8), 2, 1, -1), "negative index is not a bin")
    need(not grid.verify_half_open_bin(Fraction(5, 8), 2, 1, 3), "index outside original finite grid")
    need(not grid.verify_half_open_bin(Fraction(5, 8), 2, 1, True), "boolean is not an integer bin")
    return rows + ["negative_bin", "bin_outside_original_grid", "boolean_bin"]


def run_checks():
    signs = sign_checks()
    endpoints = endpoint_checks()
    midpoint, shifts = midpoint_and_shift_checks()
    fixture = physical_fixture()
    return dict(schema=SCHEMA, status="PASS", source_sha256={name: sha(ROOT/name) for name in SOURCES},
                paired_Lean_source_sha256={LEAN_SOURCE: sha(ROOT/LEAN_SOURCE)},
                exact_real_sign_checks=signs, integer_endpoints=endpoints,
                upward_midpoint=midpoint, integer_shift_checks=shifts,
                physical_fixture=fixture, rejected_inputs_and_bins=rejection_checks(),
                scope=dict(quantizer="proposal nearest grid with upward midpoint ties",
                           grid_scalar="exact index/j", original_grid_alphabet="0..N*j",
                           physical_circuits_checked=1, physical_qubits=2, physical_word_length=6,
                           precision_values=[1, 2, 3, 4], full_matrix_and_state_checked_before_purity=True,
                           arithmetic="reused P51 Fraction Q(sqrt(2),i), rational squared-order tests",
                           logarithm_evaluation=False, floating_zero_or_bin_certificate=False,
                           per_instance_boundary_margin_claim=False, old_source_or_control_fixture_rerun=False,
                           old_floor_implementation_modified=False, new_kernel_interpretation_claim=False,
                           asymptotic_claim=False, Lean_or_compiler_execution=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path, help="recompute and compare a prior new tiny-grid certificate")
    args = parser.parse_args()
    text = json.dumps(run_checks(), sort_keys=True, indent=2) + "\n"
    if args.check is not None:
        need(args.check.read_text() == text, "exact grid certificate/source bindings do not match recomputation")
    if args.output is None:
        print(text, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)


if __name__ == "__main__":
    main()
