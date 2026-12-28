#!/usr/bin/env python3
"""Independent exact audit of the actual finite shell encoding and geometry."""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sys


def need(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def rat(value: list) -> Fraction:
    need(isinstance(value, list) and len(value) == 2 and
         all(type(v) is int for v in value) and value[1] > 0, "rational encoding")
    x = Fraction(*value)
    need([x.numerator, x.denominator] == value, "canonical rational")
    return x


def radical(value: dict, n: int, expected: Fraction) -> None:
    need(value["sqrt"] == n and rat(value["coefficient"]) == expected, "positive radical semantics")


def verify(data: dict, *, check_compressions: bool = True) -> dict:
    need(data["schema"] == "independent-rn-shared-code-shells-v1", "schema")
    need(data["units"] == {"G": 1, "c": 1, "hbar": 1, "kB": 1, "entropy": "nats",
         "charge": "geometrized RN charge", "time": "stationary asymptotic RN time"}, "units")
    code = data["quantum_code"]
    sectors = [[n, q] for n in range(1, 4) for q in range(2)]
    need(code["sectors"] == sectors, "sector coverage")
    interior, exterior, logical, columns = [code[k] for k in
        ["interior", "exterior", "logical", "encoding_columns"]]
    # Reconstruct Fin(2^n) independently using integer bit coordinates.
    expected_i = [[n, q, [(i >> b) & 1 for b in reversed(range(n))]]
                  for n, q in sectors for i in range(2**n)]
    need(interior == expected_i, "actual interior basis")
    need(exterior == [[n, q, e] for n, q in sectors for e in range(2)], "exterior basis")
    expected_l = [[n, q, bits, e] for n, q, bits in interior for e in range(2)]
    need(logical == expected_l and len(columns) == len(logical), "logical full-code coverage")
    positions = []
    for x, column in zip(logical, columns):
        need(len(column) == 2 and all(type(i) is int for i in column), "column type")
        hi, ei = column
        need(0 <= hi < len(interior) and 0 <= ei < len(exterior), "physical column bounds")
        n, q, bits, e = x
        need(interior[hi] == [n, q, bits] and exterior[ei] == [n, q, e], "actual shared-center placement")
        positions.append((hi, ei))
    need(len(set(positions)) == len(logical), "full isometry")
    # Actual V^*(I tensor E_ab)V versus independently specified logical blocks.
    units = code["full_exterior_unit_compressions"]
    need(len(units) == len(exterior)**2, "all exterior units")
    comparisons = 0
    for index, unit in enumerate(units if check_compressions else []):
        a, b = divmod(index, len(exterior))
        need(unit["unit"] == [a, b], "unit order")
        listed = {}
        for i, j, value in unit["entries"]:
            need((i, j) not in listed and value == 1, "canonical sparse unit")
            listed[i, j] = value
        for i, x in enumerate(logical):
            for j, y in enumerate(logical):
                actual = int(positions[i][0] == positions[j][0] and
                             positions[i][1] == a and positions[j][1] == b)
                expected = int(x[:3] == y[:3] and exterior[a] == [x[0], x[1], x[3]] and
                               exterior[b] == [y[0], y[1], y[3]])
                need(actual == expected == listed.get((i, j), 0), "full unit compression")
                comparisons += 1
        need(all(0 <= i < len(logical) and 0 <= j < len(logical) for i, j in listed), "sparse bounds")
    need(len(code["microcanonical"]) == len(sectors), "microcanonical coverage")
    for sector, row in zip(sectors, code["microcanonical"]):
        n, q = sector
        indices = [i for i, x in enumerate(logical) if x[:2] == sector and x[3] == 0]
        need(row["sector"] == sector and row["logical_indices"] == indices, "fixed-exterior source")
        expected_density = {positions[i][0]*len(exterior)+positions[i][1]: Fraction(1, len(indices))
                            for i in indices}
        diagonal = row["density_diagonal"]
        need(len(diagonal) == len(expected_density), "all density entries")
        density = {i: rat(p) for i, p in diagonal}
        need(density == expected_density and sum(density.values()) == 1, "actual normalized shell density")
        interior_marginal, exterior_marginal = {}, {}
        for flat, probability in density.items():
            h, e = divmod(flat, len(exterior))
            interior_marginal[h] = interior_marginal.get(h, 0)+probability
            exterior_marginal[e] = exterior_marginal.get(e, 0)+probability
        need(len(interior_marginal) == 2**n and set(interior_marginal.values()) == {Fraction(1, 2**n)},
             "interior density spectrum")
        need(len(exterior_marginal) == 1 and list(exterior_marginal.values()) == [1], "fixed exterior is pure")
        need(row["interior_dimension"] == 2**n and row["interior_entropy_log2"] == n and
             row["fixed_exterior_entropy_log2"] == 0, "actual interior entropy")
        whole = sum(x[:2] == sector for x in logical)
        need(whole == row["whole_logical_dimension"] == 2**(n+1) and
             row["whole_logical_entropy_log2"] == n+1, "external factor entropy distinction")
    need(len(data["geometries"]) == 2, "independent area scales")
    for scale, geometry in zip([Fraction(1), Fraction(3, 2)], data["geometries"]):
        need(rat(geometry["radius_unit"]) == scale and
             rat(geometry["area_quantum_coefficient_pi"]) == 4*scale*scale, "free area scale")
        rows = geometry["shells"]
        need(len(rows) == len(sectors), "all geometric shells")
        for (n, qi), row in zip(sectors, rows):
            need(row["sector"] == [n, qi], "shell order")
            charge, r2 = Fraction(qi, 2), scale*scale*n
            # Independent lapse solution M/r=(1+Q^2/r^2)/2.
            mr = (1+charge*charge/r2)/2
            radical(row["radius"], n, scale)
            radical(row["mass"], n, mr*scale)
            need(rat(row["charge"]) == charge and rat(row["angular_momentum"]) == 0, "actual charges")
            need(rat(row["radius_squared"]) == r2 and rat(row["area_coefficient_pi"]) == 4*r2,
                 "area-radius return")
            need(rat(row["mass_over_radius"]) == mr and mr > 0, "independent geometric mass")
            need(rat(row["lapse_at_selected_radius"]) == 1-2*mr+charge*charge/r2 == 0,
                 "actual horizon residual")
            need(rat(row["inner_over_selected_radius"]) == charge*charge/r2 < 1 and
                 row["strict_outer_horizon"] is True, "outer rather than inner root")
            need(row["entropy_log2"] == n, "geometry did not refit counts")
        ext = geometry["external_diagonal"]
        need(len(ext) == len(exterior), "whole exterior Hamiltonian")
        for e, value in zip(exterior, ext):
            row = rows[sectors.index(e[:2])]
            need(value == {k: row[k] for k in ["mass", "charge", "angular_momentum", "area_coefficient_pi"]},
                 "actual central diagonal")
        readouts = geometry["encoded_catalog_readouts"]
        need(len(readouts) == len(logical), "all encoded readouts")
        for i, x in enumerate(logical):
            need(readouts[i] == ext[positions[i][1]] == ext[exterior.index([x[0], x[1], x[3]])],
                 "actual encoded catalog expectation")
        steps = geometry["fixed_charge_steps"]
        need(len(steps) == 4, "finite direction coverage")
        for index, step in enumerate(steps):
            n, qi = 1+index//2, index % 2
            need(step["from"] == [n, qi] and step["to"] == [n+1, qi], "fixed-charge radial direction")
            need(step["delta_entropy_log2"] == 1 and rat(step["delta_charge"]) == 0 and
                 rat(step["delta_angular_momentum"]) == 0, "entropy and fixed charges")
            low, high = rows[sectors.index([n, qi])], rows[sectors.index([n+1, qi])]
            need(step["delta_mass"] == {"upper": high["mass"], "lower": low["mass"]}, "actual finite mass difference")
            need(step["beta"] == {"numerator_log2": 1, "denominator": "delta_mass"}, "directional beta definition")
            # r_hi>r_lo>|Q| implies positive radial mass difference; no beta slope claim.
            need(scale*scale*n > Fraction(qi, 2)**2 and step["positive_mass_denominator"] is True,
                 "physical nonzero denominator")
    ctl = data["controls"]
    inner = ctl["inner_root"]; r, q, m = [rat(inner[k]) for k in ["radius", "charge", "mass"]]
    need(1-2*m/r+q*q/(r*r) == rat(inner["lapse"]) == 0 and
         rat(inner["other_radius"]) == q*q/r > r and inner["is_outer"] is False, "inner-root counterexample")
    ex = ctl["extremal"]; r, q, m = [rat(ex[k]) for k in ["radius", "charge", "mass"]]
    need(1-2*m/r+q*q/(r*r) == rat(ex["lapse"]) == 0 and abs(q) == r and
         ex["is_strict_outer"] is False, "extremal boundary")
    ab = ctl["charged_term_ablation"]
    need(1-2*rat(ab["neutral_mass_over_radius"])+rat(ab["charge"])**2/rat(ab["radius_squared"]) ==
         rat(ab["full_lapse_residual"]) != 0, "charge-term ablation")
    fit = ctl["mass_from_quanta_only"]
    need(fit["quanta"] == 2 and rat(fit["mass_over_radius"]) == Fraction(fit["quanta"], 2) and
         1-2*rat(fit["mass_over_radius"]) == rat(fit["neutral_lapse_residual"]) != 0, "count-only mass failure")
    need(ctl["scale_changes_mass_not_counts"] is True and
         ctl["external_dimension_is_not_interior_degeneracy"] is True, "control labels")
    need(data["geometries"][0]["shells"][0]["mass"] != data["geometries"][1]["shells"][0]["mass"],
         "entropy does not determine mass")
    return {"status": "PASS", "actual_code_columns": len(logical), "physical_basis_dimension": len(interior)*len(exterior),
            "exterior_matrix_units": len(units), "full_compression_entries_compared": comparisons,
            "microcanonical_density_returns": len(sectors), "independent_geometry_shells": 12,
            "encoded_central_readouts": 2*len(logical), "fixed_charge_differences": 8,
            "paired_controls": 6}


def corruptions(data: dict) -> int:
    changes = [
        (lambda x: x["units"].__setitem__("entropy", "bits")),
        (lambda x: x["quantum_code"]["encoding_columns"][0].__setitem__(1, 1)),
        (lambda x: x["quantum_code"]["interior"][0].__setitem__(2, [1])),
        (lambda x: x["quantum_code"]["full_exterior_unit_compressions"][0]["entries"].pop()),
        (lambda x: x["quantum_code"]["microcanonical"][0].__setitem__("interior_dimension", 4)),
        (lambda x: x["quantum_code"]["microcanonical"][0].__setitem__("interior_entropy_log2", 2)),
        (lambda x: x["quantum_code"]["microcanonical"][0]["density_diagonal"][0].__setitem__(1, [1, 3])),
        (lambda x: x["geometries"][0]["shells"][1]["mass"].__setitem__("coefficient", [1, 2])),
        (lambda x: x["geometries"][0]["shells"][1].__setitem__("charge", [0, 1])),
        (lambda x: x["geometries"][1].__setitem__("area_quantum_coefficient_pi", [4, 1])),
        (lambda x: x["geometries"][0]["encoded_catalog_readouts"][0].__setitem__("angular_momentum", [1, 1])),
        (lambda x: x["geometries"][0]["fixed_charge_steps"][0].__setitem__("to", [2, 1])),
        (lambda x: x["geometries"][0]["fixed_charge_steps"][0].__setitem__("delta_charge", [1, 2])),
        (lambda x: x["controls"]["inner_root"].__setitem__("is_outer", True)),
        (lambda x: x["controls"]["extremal"].__setitem__("is_strict_outer", True)),
        (lambda x: x["controls"]["charged_term_ablation"].__setitem__("full_lapse_residual", [0, 1])),
    ]
    for index, change in enumerate(changes):
        candidate = deepcopy(data)
        change(candidate)
        try:
            # Only the compression corruption repeats the full matrix scan.
            # Other mutations address distinct source/density/geometry checks.
            verify(candidate, check_compressions=(index == 3))
        except (AssertionError, KeyError, ValueError, IndexError):
            continue
        raise AssertionError("corruption was accepted")
    return len(changes)


def main() -> None:
    path = Path(sys.argv[1])
    data = json.loads(path.read_text())
    report = verify(data)
    report["rejected_corruptions"] = corruptions(data)
    root = Path(__file__).resolve().parents[1]
    report["source_sha256"] = {s: hashlib.sha256((root/s).read_bytes()).hexdigest() for s in
        ["src/six_birds_bh/shells.py", "scripts/check_shells.py"]}
    print(json.dumps(report))


if __name__ == "__main__":
    main()
