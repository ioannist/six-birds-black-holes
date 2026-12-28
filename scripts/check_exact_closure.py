#!/usr/bin/env python3
"""Exact closure consumption of the accepted source cache, not a model replay.

Build actual clock/catalog joint and conditional laws from the carried exact
source readouts. Check supported minimizers, null-row freedom and real hard/
soft prediction changes. The generic uniqueness proof lives in Lean; these
finite controls do not enumerate all stochastic kernels or certify gravity.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / "certificates/rainbow_independence_v1.json"
CERT = ROOT / "certificates/exact_closure_v1.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tv(p, q):
    return sum((abs(p.get(x, 0)-q.get(x, 0)) for x in p.keys() | q.keys()), Q(0))/2


def encoded(p):
    return [{"point": x, "mass": str(p[x])} for x in sorted(p) if p[x]]


def case(paths, r, clock_weights, catalog_weights):
    n = len(paths[0])-1
    assert n == 5 and all(len(path) == n+1 for path in paths)
    assert sum(clock_weights) == sum(catalog_weights) == 1
    assert all(w > 0 for w in clock_weights+catalog_weights)
    alphabet = [(t, s) for t in range(n+1) for s in range(n+1)]
    current, joint, future = defaultdict(Q), defaultdict(Q), defaultdict(Q)
    # The source word is fixed; each original input is retained at its next clock.
    for t, wt in enumerate(clock_weights):
        u = min(t+1, n)
        for path, wl in zip(paths, catalog_weights):
            y, z, weight = (t, path[t]), (u, path[u]), wt*wl
            current[y] += weight
            joint[y, z] += weight
            future[z] += weight
    assert sum(current.values()) == sum(joint.values()) == sum(future.values()) == 1
    rows = {}
    for y in alphabet:
        rows[y] = ({z: joint.get((y, z), 0)/current[y]
                    for z in alphabet if joint.get((y, z), 0)}
                   if current[y] else dict(future))
        assert sum(rows[y].values()) == 1
    island = {y: {y if y[0] == n else (y[0]+1, min(y[0]+1, n-y[0]-1+r)): Q(1)}
              for y in alphabet}

    def metrics(kernel):
        predicted = {(y, z): current[y]*weight
                     for y in alphabet for z, weight in kernel[y].items() if current[y]*weight}
        weighted = sum((current[y]*tv(rows[y], kernel[y]) for y in alphabet), Q(0))
        assert weighted == tv(dict(joint), predicted)
        infinite = any(weight > 0 and kernel[y].get(z, 0) == 0
                       for (y, z), weight in joint.items())
        return weighted, infinite

    assert metrics(island) == (0, False)
    assert len([y for y in alphabet if current[y]]) == n+1
    null = (0, 1)
    assert current[null] == 0
    changed_null = {y: dict(row) for y, row in island.items()}
    changed_null[null] = {null: Q(1)}
    assert changed_null != island and metrics(changed_null) == (0, False)
    assert rows[null] == dict(future)  # Actual null fallback is not fitted to island.
    y = (1, paths[0][1])
    true_z = (2, paths[0][2])
    wrong_z = (2, 0)
    assert true_z != wrong_z and rows[y] == {true_z: Q(1)}
    hard = {u: dict(row) for u, row in island.items()}
    hard[y] = {wrong_z: Q(1)}
    assert metrics(hard) == (current[y], True)
    soft = {u: dict(row) for u, row in island.items()}
    soft[y] = {true_z: Q(1, 2), wrong_z: Q(1, 2)}
    assert metrics(soft) == (current[y]/2, False)
    # Only this supported row has probability1/2 on its actual deterministic
    # successor. Its exact KL is current[y]*ln2; other supported costs are0.
    ln2_coefficient = sum((weight for (u, z), weight in joint.items()
                           if soft[u].get(z) == Q(1, 2)), Q(0))
    assert ln2_coefficient == current[y]
    assert rows[(n, r)] == {(n, r): Q(1)}
    return {"reference_qubits": r, "clock_weights": list(map(str, clock_weights)),
            "catalog_weights": list(map(str, catalog_weights)),
            "actual_current": encoded(current), "actual_joint": encoded(joint),
            "supported_rows": n+1, "null_rows": len(alphabet)-(n+1),
            "actual_null_fallback": encoded(rows[null]),
            "island_joint_and_weighted_TV": "0",
            "different_total_kernel_same_zero_loss": True,
            "supported_hard_change_TV": str(current[y]),
            "supported_hard_change_KL": "+infinity",
            "supported_soft_change_TV": str(current[y]/2),
            "supported_soft_change_KL_ln2_coefficient": str(ln2_coefficient),
            "terminal_absorbs": True}


def report():
    carried = json.loads(CACHE.read_text())
    for path, digest in carried["source_hashes"].items():
        assert sha(ROOT/path) == digest, "carried source identity changed"
    source = next(c for c in carried["cases"] if c["n"] == 5)
    uniform = [Q(1, 6)]*6
    tilted = [Q(j, 21) for j in range(1, 7)]
    rows = [case(source["classical_paths"], 0, uniform, [Q(1, 2)]*2),
            case(source["quantum_path"] and [source["quantum_path"]], 1, uniform, [Q(1)]),
            case(source["classical_paths"], 0, tilted, [Q(3, 10), Q(7, 10)]),
            case([source["quantum_path"]], 1, tilted, [Q(1)])]
    assert Q(source["actual_Bell_overlap"]) == Q(source["one_H_recovery_fidelity"]) == 1
    assert max(map(Q, source["zero_gate_original_output_fidelities"])) <= Q(1, 4)
    assert Q(source["zero_gate_fresh_output_fidelity"]) == Q(1, 4)
    assert source["quantum_first_Page"] == 3 and source["classical_first_Page"] == 2
    return {"schema": "bh-exact-closure-cache-consumption-v1", "milestone": "P9.EXACT",
            "milestone_accepted": False, "original_milestones_complete": 80,
            "cached_source": str(CACHE.relative_to(ROOT)), "cached_source_sha256": sha(CACHE),
            "original_source_physical_qubits": 5, "original_diary_qubits": 1,
            "original_formation_qubits": 0, "actual_reference_retained": True,
            "law_controls": rows, "actual_pair_Bell": "1",
            "carried_paid_one_H_fidelity": "1", "carried_full_zero_code_output_upper": "1/4",
            "new_law_hosts": len(rows), "null_kernel_controls": len(rows),
            "supported_hard_and_soft_controls": 2*len(rows),
            "old_model_runs": 0, "old_dense_source_replays": 0,
            "scope": "Exact actual joint/conditional law consumption of accepted original n5 source cache. Generic supported uniqueness proved in Lean; no enumeration of all stochastic kernels. This exact source is different from the selected MM prior, whose positive exact-law obstruction is written separately. No new continuum/physical recognition.",
            "source_hashes": {str(Path(__file__).resolve().relative_to(ROOT)): sha(Path(__file__).resolve())}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = report()
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        CERT.write_text(data)
    else:
        assert CERT.read_text() == data, "current exact closure consumption differs"
    print(json.dumps({"law_hosts": result["new_law_hosts"], "null_controls": result["null_kernel_controls"],
                      "supported_controls": result["supported_hard_and_soft_controls"],
                      "old_model_runs": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
