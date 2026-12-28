#!/usr/bin/env python3
"""Exact EF/Kruskal return on the unchanged, already-produced BH samples.

No old source model is run. Symbolic differentiation checks the mixed metric,
the angular map and the actual normalized null tangent independently of Lean.
"""
import hashlib
import json
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "certificates/c2_schwarzschild_source_v1.json"
INPUTS = [
    "certificates/spacetime_calibration_v1.json",
    "certificates/exit_calibration_v1.json",
    "lean/vendor/c2_schwarzschild_manifest.json",
    "lean/SixBirdsBH/Singularity/C2/SchwarzschildSource.lean",
    "scripts/check_c2_schwarzschild_source.py",
]


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def zero(matrix):
    return all(sp.simplify(x) == 0 for x in matrix)


def construct():
    pins = {p: sha(p) for p in INPUTS}
    manifest = json.loads((ROOT / INPUTS[2]).read_text())
    for item in manifest["files"]:
        assert sha(item["path"]) == item["sha256"], item["path"]
    M, r, kappa = sp.symbols("M r kappa", positive=True)
    v, theta, phi = sp.symbols("v theta phi", real=True)
    coordinates = (v, r, theta, phi)
    radial = (1 - r / (2 * M)) * sp.exp(r / (2 * M))
    point = sp.Matrix([
        radial * sp.exp(-v / (4 * M)), sp.exp(v / (4 * M)), theta, phi
    ])
    jacobian = point.jacobian(coordinates)
    coefficient = 16 * M**3 / r * sp.exp(-r / (2 * M))
    target_metric = sp.Matrix([
        [0, -coefficient, 0, 0], [-coefficient, 0, 0, 0],
        [0, 0, r**2, 0], [0, 0, 0, r**2 * sp.sin(theta)**2],
    ])
    source_metric = sp.Matrix([
        [-(1 - 2 * M / r), 1, 0, 0], [1, 0, 0, 0],
        [0, 0, r**2, 0], [0, 0, 0, r**2 * sp.sin(theta)**2],
    ])
    pullback = (jacobian.T * target_metric * jacobian).applyfunc(sp.simplify)
    assert zero(pullback - source_metric)
    sphere = sp.Matrix([
        sp.sin(theta)*sp.cos(phi), sp.sin(theta)*sp.sin(phi), sp.cos(theta)
    ])
    angular = sphere.jacobian((theta, phi))
    assert zero(angular.T * angular - sp.diag(1, sp.sin(theta)**2))
    inward = sp.Matrix([0, -kappa, 0, 0])
    killing = sp.Matrix([1, 0, 0, 0])
    assert sp.simplify((inward.T * pullback * inward)[0]) == 0
    assert sp.simplify(-(killing.T * pullback * inward)[0]) == kappa
    assert sp.simplify(source_metric.det() + r**4 * sp.sin(theta)**2) == 0
    assert zero(pullback.subs(r, 2*M) - source_metric.subs(r, 2*M))

    # A reversed EF sign, doubled clock normalization, or altered native
    # metric coefficient must not pass the original-source comparison.
    wrong_point = point.subs(v, -v)
    wrong_jacobian = wrong_point.jacobian(coordinates)
    assert not zero(wrong_jacobian.T * target_metric * wrong_jacobian - source_metric)
    wrong_metric = target_metric.copy()
    wrong_metric[0, 1] *= 2
    wrong_metric[1, 0] *= 2
    assert not zero(jacobian.T * wrong_metric * jacobian - source_metric)
    assert sp.simplify(-((2*killing).T * pullback * inward)[0]) != kappa
    assert sp.simplify((point[0]*point[1]).subs(r, 0)) == 1

    source = json.loads((ROOT / INPUTS[0]).read_text())
    exit_rows = {x["name"]: x for x in json.loads((ROOT / INPUTS[1]).read_text())["returns"]}
    metric_rows = {x["name"]: x for x in source["metric_records"]}
    returned, absent, last = [], [], []
    for experiment in source["experiments"]:
        mass = sp.Rational(experiment["M"])
        kap = sp.Rational(experiment["kappa"])
        radius0 = sp.Rational(experiment["r0"])
        delta = sp.Rational(experiment["delta"])
        advance = sp.Rational(experiment["v0"])
        angle = sp.sympify(experiment["angle"], locals={"pi": sp.pi, "arcsin": sp.asin})
        phi0 = sp.Rational(experiment["phi0"])
        assert mass > 0 and 0 < angle < sp.pi and -sp.pi < phi0 < sp.pi
        for state in experiment["states"]:
            label = state["source_current"]
            if label is None:
                assert state["source_radius"] is None
                absent.append({"experiment": experiment["name"], "round": state["round"],
                               "native_point": None})
                continue
            rad = sp.Rational(state["source_radius"])
            time = sp.Rational(state["affine_time"])
            assert rad == radius0-kap*time and 0 < rad < 2*mass
            subst = {M: mass, r: rad, v: advance, theta: angle, phi: phi0}
            uv = point.subs(subst)
            assert uv[0].is_positive and uv[1].is_positive
            assert sp.simplify(uv[0]*uv[1] - radial.subs(subst)) == 0
            assert (1 - rad/(2*mass))*sp.exp(rad/(2*mass)) < 1
            cache = sp.Matrix([[sp.sympify(x) for x in row] for row in metric_rows[label]["metric"]])
            assert zero(pullback.subs(subst) - cache)
            returned.append({"source_payload": label, "affine_time": str(time),
                             "areal_radius": str(rad), "U": str(uv[0]), "V": str(uv[1]),
                             "metric_matches_original_cache": True,
                             "native_radius_escape": False})
        old = exit_rows[experiment["name"]]
        row = next(x for x in returned if x["source_payload"] == old["last_payload"])
        assert row["areal_radius"] == old["last_radius"]
        assert row["affine_time"] == old["last_time"]
        gap = radius0/kap-sp.Rational(row["affine_time"])
        assert 0 < gap <= delta/kap
        last.append({"source_payload": old["last_payload"], "last_time": old["last_time"],
                     "last_radius": old["last_radius"], "original_H9_index": old["last_h9_index"],
                     "native_point_present": True, "native_radius_escape": False,
                     "same_affine_gap": str(gap)})
    assert pins == {p: sha(p) for p in INPUTS}
    return {
        "schema": "bh-c2-schwarzschild-source-controls-v1", "status": "PASS",
        "source_sha256": pins,
        "symbolic_controls": ["full_mixed_metric", "actual_sphere_derivative",
                              "transported_null_tangent", "original_Killing_scale",
                              "original_metric_determinant", "regular_horizon"],
        "rejected_returns": ["wrong_EF_sign", "doubled_metric_coefficient",
                             "doubled_clock_normalization", "zero_radius_endpoint_as_point"],
        "returned_original_points": returned, "absent_original_points": absent,
        "actual_last_H9_returns": last,
        "scope": "Exact symbolic identities and new transformations of immutable existing samples; no old model run, physical Hawking/radiation interpretation, capacity identification or continuum Einstein inference.",
    }


if __name__ == "__main__":
    result = construct()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if sys.argv[1:] == ["--write"]:
        OUTPUT.write_text(encoded)
    else:
        assert not sys.argv[1:]
        assert OUTPUT.read_text() == encoded
    print(f"PASS: {len(result['returned_original_points'])} original source points, "
          f"{len(result['actual_last_H9_returns'])} actual last events, "
          "6 symbolic identities and 4 rejected false returns.")
