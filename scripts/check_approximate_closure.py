#!/usr/bin/env python3
"""New exact native recovery/control and rigorous finite source-bound checks.

The concrete native word is a declared control, not a sampler or enumeration
of the MM net law. All state/grid/fidelity entries use the carried Fraction
arithmetic. Large-n probability cells evaluate the written source estimates;
they allocate no large density matrices and prove no concentration law alone.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from six_birds_bh import native_grid as grid
from six_birds_bh.native_hiddenness import controlled_h_word

E = grid._engine()  # Arithmetic primitives only; no old model entry point.
CERT = ROOT / "certificates/approximate_closure_v1.json"


def propagate(vector, n, word):
    v = list(vector)
    for token in word:
        name, wire, *rest = token
        if name == "cx":
            target = rest[0]
            out = [E.Z] * (1 << n)
            for i, z in enumerate(v):
                out[i ^ ((1 << (n-1-target)) if E.bit(i, n, wire) else 0)] = z
        else:
            g, mask, out = E.G[name], 1 << (n-1-wire), v[:]
            for i in range(1 << n):
                if not i & mask:
                    out[i] = E.add(E.mul(g[0][0], v[i]), E.mul(g[0][1], v[i | mask]))
                    out[i | mask] = E.add(E.mul(g[1][0], v[i]), E.mul(g[1][1], v[i | mask]))
        v = out
    return v


def basis(n, index):
    return [E.O if i == index else E.Z for i in range(1 << n)]


def outer(v, w):
    return [[E.mul(x, E.conj(y)) for y in w] for x in v]


def inner(v, w):
    return E.total(E.mul(E.conj(x), y) for x, y in zip(v, w))


def purity(rho):
    return E.total(E.mul(rho[i][j], rho[j][i])
                   for i in range(len(rho)) for j in range(len(rho)))


def bell_score(rho):
    return E.scale(E.total(rho[i][j] for i in [0, 3] for j in [0, 3]), Q(1, 2))


def floor_index(p, n):
    return sum(grid.compare_real(p, grid.dyadic(-j)) <= 0 for j in range(1, n+1))


def power(x, k):
    out = E.O
    for _ in range(k):
        out = E.mul(out, x)
    return out


def source_control():
    n = 5
    # Chronological R=S H T H S^dagger, with only forward native letters.
    rotate = [("s", 0)]*3 + [("h", 0), ("t", 0), ("h", 0), ("s", 0)]
    rotate_inverse = [("s", 0)]*3 + [("h", 0)] + [("t", 0)]*7 + [("h", 0), ("s", 0)]
    controlled = {j: [(g.name, *g.wires) for g in controlled_h_word(0, j)] for j in range(1, n)}
    word = rotate + [g for j in range(1, n) for g in controlled[j]]
    small_R = [propagate(basis(1, d), 1, rotate) for d in [0, 1]]
    columns = [propagate(basis(n, d << (n-1)), n, word) for d in [0, 1]]
    assert inner(columns[0], columns[0]) == inner(columns[1], columns[1]) == E.O
    assert inner(columns[0], columns[1]) == E.Z
    analytic = []
    for d in [0, 1]:
        analytic.append([small_R[d][0] if i == 0 else
                         E.scale(small_R[d][1], Q(1, 4)) if E.bit(i, n, 0) else E.Z
                         for i in range(1 << n)])
    assert columns == analytic, "literal controlled-H source must match separate branch amplitudes"
    matrix_unit_entries = 0
    for d in [0, 1]:
        for e in [0, 1]:
            assert outer(columns[d], columns[e]) == outer(analytic[d], analytic[e])
            matrix_unit_entries += (1 << n)**2
    # Ref is first, all original physical labels follow; original formation is empty.
    halfroot = E.q(0, Q(1, 2))
    choi = [E.mul(halfroot, x) for c in columns for x in c]
    whole = outer(choi, choi)
    reference = E.partial(whole, n+1, [0])
    assert reference == [[E.q(Q(1, 2)), E.Z], [E.Z, E.q(Q(1, 2))]]
    leaks, wire_scores = [], []
    for j in range(n):
        dz = E.total(E.scale(E.sub(E.mul(a, E.conj(a)), E.mul(b, E.conj(b))),
                             (-1)**E.bit(i, n, j))
                     for i, (a, b) in enumerate(zip(*columns)))
        cross = E.total(E.scale(E.mul(a, E.conj(b)), (-1)**E.bit(i, n, j))
                        for i, (a, b) in enumerate(zip(*columns)))
        dx = E.scale(E.add(cross, E.conj(cross)), 1)
        assert dz != E.Z and dx != E.Z, "each missing wire must see BOTH logical tests"
        leaks.append({"wire": j, "logical_Z_test": E.es(dz), "logical_X_test": E.es(dx)})
        f = bell_score(E.partial(whole, n+1, [0, j+1]))
        assert grid.compare_real(f, Q(3, 5)) < 0
        wire_scores.append(E.es(f))
    physical_mean = E.ms(E.ma(outer(columns[0], columns[0]), outer(columns[1], columns[1])), Q(1, 2))
    assert E.partial(whole, n+1, list(range(1, n+1))) == physical_mean
    Rmatrix = [[small_R[col][row] for col in range(2)] for row in range(2)]
    axis = E.mm(E.mm(E.dag(Rmatrix), E.ZZ), Rmatrix)
    assert E.tr(axis) == E.Z and E.mm(axis, axis) == E.eye(2)
    phi = [halfroot, E.Z, E.Z, halfroot]
    axis_phi = [E.mul(halfroot, axis[d][r]) for r in range(2) for d in range(2)]
    assert inner(phi, axis_phi) == E.Z and inner(axis_phi, axis_phi) == E.O
    # Actual all-channel upper bound: I/sqrt2 and axis/sqrt2 are HS orthonormal.
    # Bessel and sum K^dagger K=I give fidelity<=p; the paid decoder below attains p.
    rows = []
    for t in range(n+1):
        purities, indices = [], []
        for d in [0, 1]:
            rho = E.partial(outer(columns[d], columns[d]), n, list(range(t))) if t else [[E.O]]
            p = purity(rho)
            purities.append(E.es(p))
            indices.append([floor_index(p, n), grid.nearest_grid_index(p, n, 1)])
        q_rho = E.partial(whole, n+1, list(range(1, t+1))) if t else [[E.O]]
        q_purity = purity(q_rho)
        row = {"clock": t, "classical_purities": purities,
               "classical_floor_nearest": indices, "quantum_purity": E.es(q_purity),
               "quantum_floor_nearest": [floor_index(q_purity, n), grid.nearest_grid_index(q_purity, n, 1)]}
        if t:
            # Undo only available target couplings; no gate touches a remaining Hole wire.
            decoder = [g for j in range(1, t) for g in controlled[j]] + rotate_inverse
            assert all(all(q < t for q in g[1:]) for g in decoder)
            ref_word = [(g[0], *(q+1 for q in g[1:])) for g in decoder]
            decoded = propagate(choi, n+1, ref_word)
            actual = E.partial(outer(decoded, decoded), n+1, [0, 1])
            lam = power(halfroot, n-t)
            p = E.scale(E.add(E.O, lam), Q(1, 2))
            want = [[E.add(E.mul(p, x), E.mul(E.sub(E.O, p), y))
                     for x, y in zip(a, b)]
                    for a, b in zip(outer(phi, phi), outer(axis_phi, axis_phi))]
            assert actual == want and bell_score(actual) == p
            if t < 3:
                assert grid.compare_real(p, Q(24, 35)) < 0
            else:
                assert grid.compare_real(p, Q(7, 10)) > 0
            row.update(decoder=decoder, actual_fresh_count=0, decoder_gates=len(decoder),
                       decoder_T_count=sum(g[0] == "t" for g in decoder),
                       recovery_fidelity=E.es(p), full_Ref_output=E.enc(actual),
                       all_channel_optimum=E.es(p))
        rows.append(row)
    assert rows[-1]["recovery_fidelity"] == E.es(E.O)
    # Dephasing original Ref preserves every physical/radiation state, but loses coherence.
    terminal = rows[-1]["full_Ref_output"]
    terminal_matrix = [[tuple(Q(z) for z in entry) for entry in row] for row in terminal]
    dephased = [[terminal_matrix[i][j] if i//2 == j//2 else E.Z for j in range(4)] for i in range(4)]
    assert bell_score(dephased) == E.q(Q(1, 2))
    # Real cleared twin: remove all source controlled couplings, retain actual native R.
    cleared = [propagate(basis(n, d << (n-1)), n, rotate) for d in [0, 1]]
    cleared_choi = [E.mul(halfroot, x) for c in cleared for x in c]
    cleared_output = propagate(cleared_choi, n+1, [(g[0], *(q+1 for q in g[1:])) for g in rotate_inverse])
    assert E.partial(outer(cleared_output, cleared_output), n+1, [0, 1]) == outer(phi, phi)
    return {"physical_qubits": n, "diary_qubits": 1, "formation_qubits": 0,
            "source_word": word, "source_gate_count": len(word), "emission_order": list(range(n)),
            "exact_input_matrix_unit_entries": matrix_unit_entries,
            "all_wire_leakage_tests": leaks, "all_wire_zero_gate_fidelities": wire_scores,
            "all_cap_output_bound": "3/5", "fresh_output_fidelity": "1/4",
            "exact_original_budgets_positive_clocks": {"descriptive": 0, "operational_classical": "n-t", "coherent": "n-t"},
            "approximate_threshold": "pi/10", "actual_approximate_boundary": 3,
            "actual_exact_boundary": 5, "rows": rows,
            "cleared_coupling_twin_exact_recovers_at1": True,
            "dephased_reference_terminal_fidelity": "1/2",
            "scope": "Exact concrete native control, not a draw or exhaustive law from the MM net pushforward. CPTP optimum follows the displayed two-operator HS/Bessel certificate, not channel enumeration."}


def finite_source_bounds():
    rows = []
    for n in [19, 31, 63, 127, 511]:
        h, N = (n-1)//2, 1 << n
        w_e = h.bit_length()
        w_r = 5+w_e
        s0 = min(n, h+1+w_r)
        mean = Q(3*(2*N-1), 4*(N*N-1))
        e2 = Q(1, 4*N)
        assert mean+e2 <= Q(7, 4*N)
        entropy = min(Q(1), Q(11, (h+1)**2))
        exact = min(Q(1), 2*n*(Q(1, 1 << h)+Q(4, N+1)))
        # exp(x)>=x^8/8! gives this entirely rational conservative upper bound.
        lower = min(Q(1), Q(factorial(8)*12288**8, N**7))
        upper = min(Q(1), Q(256, 1 << (2*w_r))+Q(192, 1 << s0))
        receiver, zero = min(Q(1), Q(7*4096, N)), min(Q(1), Q(28*n, N))
        total = entropy+exact+lower+upper+receiver+zero
        tau = min(Q(1), Q(w_e+1, h+1)+Q(11, 2*(h+1)**3))
        if n >= 127:
            assert total < Q(1, 100) and tau < Q(1, 8)
        rows.append({"n": n, "N": str(N), "entropy_window_parameter": w_e,
                     "recovery_window_parameter": w_r, "late_access_size": s0,
                     "source_mean_HS4": str(mean), "full_design_error": str(e2),
                     "entropy_failure": str(entropy), "exact_profile_failure": str(exact),
                     "all_subset_lower_failure_rational_bound": str(lower),
                     "late_recovery_failure": str(upper), "receiver_failure": str(receiver),
                     "zero_code_failure": str(zero), "total_union_bound": str(min(Q(1), total)),
                     "simultaneous_good_source_lower_bound": str(max(Q(0), 1-total)),
                     "island_joint_TV_bound": str(tau),
                     "receiver_Bell_lower_bound": "383/512"})
    return rows


def report():
    control = source_control()
    return {"schema": "bh-approximate-closure-v1", "milestone_accepted": False,
            "original_milestones_complete": 79, "control": control,
            "finite_source_bound_cells": finite_source_bounds(),
            "old_model_runs": 0,
            "scope": "Exact new native source/recovery/Ref/grid controls and rational evaluation of independently derived actual-source estimates. No large-n matrices, MM word-law enumeration, source sampling, continuum or hardware certificate.",
            "source_hashes": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in [Path(__file__).resolve(), ROOT/'scripts/check_status_core.py',
                                        ROOT/'src/six_birds_bh/native_grid.py',
                                        ROOT/'src/six_birds_bh/native_hiddenness.py']}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = report()
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        CERT.write_text(data)
    else:
        assert CERT.read_text() == data, "current approximate-closure certificate differs"
    print(json.dumps({"matrix_unit_entries": result['control']['exact_input_matrix_unit_entries'],
                      "exact_boundary": result['control']['actual_exact_boundary'],
                      "approximate_boundary": result['control']['actual_approximate_boundary'],
                      "finite_source_bound_cases": len(result['finite_source_bound_cells']),
                      "scope": result['scope']}, sort_keys=True))


if __name__ == "__main__":
    main()
