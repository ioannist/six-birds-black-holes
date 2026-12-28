"""Exact finite shell code with an independently selected RN mass law.

Real radii and masses use rational coefficients times sqrt(n).  Area is
stored as its coefficient of pi; entropy as its coefficient of log(2).
Neither a temperature nor an absolute area/entropy coefficient is fitted.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product


def _rat(x: F | int) -> list[int]:
    x = F(x)
    return [x.numerator, x.denominator]


def _radical(coefficient: F, n: int) -> dict:
    return {"coefficient": _rat(coefficient), "sqrt": n}


def build() -> dict:
    sectors = [(n, q) for n in range(1, 4) for q in range(2)]
    interior = [[n, q, list(bits)] for n, q in sectors
                for bits in product(range(2), repeat=n)]
    exterior = [[n, q, e] for n, q in sectors for e in range(2)]
    logical = [[n, q, list(bits), e] for n, q in sectors
               for bits in product(range(2), repeat=n) for e in range(2)]
    # These are actual unit-vector columns of the shared-center isometry.
    columns = [[interior.index([n, q, bits]), exterior.index([n, q, e])]
               for n, q, bits, e in logical]
    compressions = []
    for a in range(len(exterior)):
        for b in range(len(exterior)):
            entries = [[i, j, 1] for i, (hi, ei) in enumerate(columns)
                       for j, (hj, ej) in enumerate(columns)
                       if hi == hj and ei == a and ej == b]
            compressions.append({"unit": [a, b], "entries": entries})
    microcanonical = []
    for n, q in sectors:
        indices = [i for i, (nn, qq, _, e) in enumerate(logical)
                   if (nn, qq, e) == (n, q, 0)]
        d = len(indices)
        diagonal = [[columns[i][0] * len(exterior) + columns[i][1], _rat(F(1, d))]
                    for i in indices]
        microcanonical.append({
            "sector": [n, q], "logical_indices": indices, "density_diagonal": diagonal,
            "interior_dimension": d, "interior_entropy_log2": n,
            "fixed_exterior_entropy_log2": 0, "whole_logical_dimension": 2*d,
            "whole_logical_entropy_log2": n+1,
        })
    geometries = []
    for scale in [F(1), F(3, 2)]:
        shell_rows, external_values = [], []
        for n, qi in sectors:
            charge = F(qi, 2)
            radius_squared = scale*scale*n
            coefficient = scale/2 + charge*charge/(2*scale*n)
            row = {
                "sector": [n, qi], "radius": _radical(scale, n),
                "radius_squared": _rat(radius_squared),
                "area_coefficient_pi": _rat(4*radius_squared),
                "mass": _radical(coefficient, n), "charge": _rat(charge),
                "angular_momentum": _rat(0),
                "mass_over_radius": _rat(coefficient/scale),
                "lapse_at_selected_radius": _rat(1-2*coefficient/scale+charge*charge/radius_squared),
                "inner_over_selected_radius": _rat(charge*charge/radius_squared),
                "strict_outer_horizon": charge*charge < radius_squared,
                "entropy_log2": n,
            }
            shell_rows.append(row)
        for n, q, _ in exterior:
            row = next(x for x in shell_rows if x["sector"] == [n, q])
            external_values.append({k: row[k] for k in
                                    ["mass", "charge", "angular_momentum", "area_coefficient_pi"]})
        readouts = [external_values[ei] for _, ei in columns]
        steps = []
        for n in range(1, 3):
            for qi in range(2):
                low = next(x for x in shell_rows if x["sector"] == [n, qi])
                high = next(x for x in shell_rows if x["sector"] == [n+1, qi])
                steps.append({
                    "from": [n, qi], "to": [n+1, qi], "delta_entropy_log2": 1,
                    "delta_charge": _rat(0), "delta_angular_momentum": _rat(0),
                    "delta_mass": {"upper": high["mass"], "lower": low["mass"]},
                    "beta": {"numerator_log2": 1, "denominator": "delta_mass"},
                    "positive_mass_denominator": True,
                })
        geometries.append({
            "radius_unit": _rat(scale), "area_quantum_coefficient_pi": _rat(4*scale*scale),
            "shells": shell_rows, "external_diagonal": external_values,
            "encoded_catalog_readouts": readouts, "fixed_charge_steps": steps,
        })
    # A lapse zero is not enough to identify the outer horizon.
    controls = {
        "inner_root": {"radius": _rat(1), "charge": _rat(2), "mass": _rat(F(5, 2)),
                       "lapse": _rat(0), "other_radius": _rat(4), "is_outer": False},
        "extremal": {"radius": _rat(1), "charge": _rat(1), "mass": _rat(1),
                     "lapse": _rat(0), "is_strict_outer": False},
        "charged_term_ablation": {"radius_squared": _rat(1), "charge": _rat(F(1, 2)),
                                  "neutral_mass_over_radius": _rat(F(1, 2)),
                                  "full_lapse_residual": _rat(F(1, 4))},
        "mass_from_quanta_only": {"quanta": 2, "mass_over_radius": _rat(1),
                                  "neutral_lapse_residual": _rat(-1)},
        "scale_changes_mass_not_counts": True,
        "external_dimension_is_not_interior_degeneracy": True,
    }
    return {
        "schema": "independent-rn-shared-code-shells-v1",
        "units": {"G": 1, "c": 1, "hbar": 1, "kB": 1, "entropy": "nats",
                  "charge": "geometrized RN charge", "time": "stationary asymptotic RN time"},
        "quantum_code": {"sectors": [list(s) for s in sectors], "interior": interior,
                         "exterior": exterior, "logical": logical, "encoding_columns": columns,
                         "full_exterior_unit_compressions": compressions,
                         "microcanonical": microcanonical},
        "geometries": geometries, "controls": controls,
        "nonclaims": ["no fitted area/entropy coefficient", "no Hawking-temperature calibration",
                      "no temperature-branch theorem", "no thermodynamic first-law theorem",
                      "no evaporation clock or stationary-to-evaporating identification"],
    }

