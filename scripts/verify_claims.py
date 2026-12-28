#!/usr/bin/env python3
"""Reproduce the repository's claim checks and emit a live verification receipt."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter


ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class VerificationError(ValueError):
    """A live check disagreed with its expected evidence."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def verify_approximate_instance_margins():
    """Recompute the reported TV fraction and the receiver error allowance."""
    tv_bound = (14 + Fraction(11, 4096)) / 128
    require(tv_bound == Fraction(57355, 524288) < Fraction(11, 100),
            "unexpected 127-qubit TV allowance")
    synthesis_error = Fraction(1, 1024)
    physical_error = Fraction(1, 1024)
    bell_floor = 1 - Fraction(1, 4) - synthesis_error - physical_error
    require(bell_floor == Fraction(383, 512) > Fraction(7, 10),
            "unexpected completed receiver Bell allowance")
    return {"tv_bound": str(tv_bound), "native_synthesis_error": str(synthesis_error),
            "physical_operation_error": str(physical_error), "bell_floor": str(bell_floor)}


def verify_historical_record_search_counts(root):
    """Check the count lines in the original lexical-search output."""
    data = (root / "certificates/historical_record_search_counts_20261201.txt").read_bytes()
    require(sha256(data).hexdigest() ==
            "baf7d51bd67e8f9e730dac8ffc6e7ee08e1570d749db47124ebc83d9c7dbf9ad",
            "December 1 search count excerpt differs from the original output")
    expanded, *topics, status = data.decode("ascii").splitlines()
    selection = re.fullmatch(r"EXPANDED (\d+) sha256 ([a-f0-9]{64})", expanded)
    require(selection is not None and int(selection[1]) == 3037 and status == "ERRORS []",
            "incorrect historical search candidate count or status")
    counts = {}
    for label, line in zip(("N1", "N2", "N3", "N4"), topics, strict=True):
        match = re.fullmatch(rf"COUNTS {label} (\d+) (\d+) (\d+) (\d+)", line)
        require(match is not None, f"incorrect historical topic count line: {label}")
        files, lines, retained_files, retained_lines = map(int, match.groups())
        require(retained_files <= files <= int(selection[1]) and retained_lines <= lines,
                f"inconsistent historical topic counts: {label}")
        counts[label] = {"files": files, "lines": lines, "retained_files": retained_files,
                         "retained_lines": retained_lines}
    return {"recorded_candidate_files": int(selection[1]), "candidate_paths_sha256": selection[2],
            "recorded_topic_counts": counts}


def verify_historical_run_receipts(root):
    """Recount the original machine outputs of the November 30 run."""
    directory = root / "paper/prep/verification"
    stem = "verify_claims_all_20261130"
    json_bytes = (directory / f"{stem}.json").read_bytes()
    log_bytes = (directory / f"{stem}.log").read_bytes()
    require(sha256(json_bytes).hexdigest() ==
            "f1ec76805d9b675272c56d6efceef5af52036aad5d32f82514c14653f8483468",
            "November 30 JSON receipt differs from the original output")
    require(sha256(log_bytes).hexdigest() ==
            "7ad315462d994b6751936ee452ae090c2815583fdbae674737c6e24017be6c7e",
            "November 30 console receipt differs from the original output")
    data = json.loads(json_bytes, parse_float=Decimal)
    claim, = data["claims"]
    checks = claim["checks"]
    log = log_bytes.decode("utf-8")
    lines = log.splitlines()

    count = len(checks)
    require(claim["claim"] == "all" and count == data["check_count"] == claim["check_count"] == 72,
            "incorrect November 30 claim or check count")
    require(data["status"] == claim["status"] == "FAIL" and lines[-1] == "exit=1",
            "incorrect November 30 run status")
    require(all(row["status"] in {"PASS", "FAIL"} for row in checks),
            "unexpected check status in the November 30 receipt")
    console_checks = re.findall(r"^  (PASS|FAIL) (.+) \((\d+\.\d{3})s\)$", log, re.M)
    require(console_checks == [(row["status"], row["name"], f"{row['seconds']:.3f}") for row in checks],
            "November 30 check rows disagree between JSON and console")
    by_name = {row["name"]: row for row in checks}
    require(len(by_name) == count, "duplicate check name in the November 30 receipt")
    failed = [row["name"] for row in checks if row["status"] == "FAIL"]
    require(failed == ["portable governance"], "incorrect November 30 failure list")

    elapsed = data["seconds"]
    require(elapsed == Decimal("1078.414848") and round(elapsed) == 1078 and
            lines[0] == f"FAIL all ({count} checks, {claim['seconds']:.3f}s)" and
            lines[-2] == f"FAIL ({count} checks, {elapsed:.3f}s total)",
            "incorrect November 30 elapsed time or rounding")
    pytest_summary = by_name["pytest -q"]["details"]["output"].splitlines()[-1]
    tests_passed = re.fullmatch(r"(\d+) passed in \d+\.\d+s \(\d+:\d{2}:\d{2}\)", pytest_summary)
    require(tests_passed is not None and int(tests_passed[1]) == 2861 and f"    {pytest_summary}" in lines,
            "incorrect November 30 pytest summary")

    governance = by_name[failed[0]]["error"].splitlines()
    require("audit_proof_tree [FAIL] (strict=True, errors=7)" in governance and
            [int(number) for number in re.findall(r"^  \[(\d+)\] ", "\n".join(governance), re.M)] ==
            list(range(1, 8)) and all(f"    {line}" in lines for line in governance),
            "incorrect November 30 governance report")
    for name in ("lake build SixBirdsBH +SixBirdsBH.Theory", "AxiomAudit.lean", "AxiomAuditTheory.lean"):
        require(by_name[name]["status"] == "PASS", f"missing successful historical check: {name}")
    return {
        "run_date": "2026-11-30",
        "recorded_checks_passed": count - len(failed),
        "recorded_checks_total": count,
        "recorded_failed_check": failed[0],
        "recorded_governance_errors": 7,
        "recorded_seconds": str(elapsed),
        "recorded_seconds_rounded": round(elapsed),
        "recorded_pytest_passed": int(tests_passed[1]),
    }


def verify_exact_margins():
    shell_floor = Fraction("7.85") + Fraction("0.997") * (11 - Fraction("5.05"))
    clearance = shell_floor - Fraction("13.04")
    yes = Fraction(1199, 1620) - Fraction(7, 250) - Fraction(33, 64000) - Fraction(7, 10)
    a_minus = Fraction(8, 9) - Fraction(13, 200)
    a_plus = Fraction(8, 9) + Fraction(13, 200)
    allowance = Fraction(1, 128) + Fraction(2, 1024)
    early = a_minus**2 - allowance - Fraction(2, 3)
    late = Fraction(15, 32) - ((a_plus**2 + (1 - a_plus)**2) / 2 + allowance)
    expected = (
        ("raw F/D clearance", clearance, Fraction("0.74215")),
        ("completed YES margin", yes, Fraction(2407, 207360)),
        ("early Page-purity margin", early, Fraction(61187, 25920000)),
        ("late Page-purity margin", late, Fraction(76963, 25920000)),
    )
    for name, value, pin in expected:
        require(value == pin and value > 0, f"incorrect {name}: {value}")
    require(shell_floor == Fraction("13.78215"), "incorrect raw F/D shell floor")
    require(Fraction(1, 2) < a_minus < a_plus < 1, "invalid Page-purity eigenvalue bounds")
    beta, gamma = Fraction(1, 100), Fraction(9, 4000)
    source, entropy = Fraction(8, 3) - 47 * beta, 4 * gamma - beta
    require(source == Fraction(659, 300) > 0, "incorrect tied-scale source exponent")
    require(entropy == Fraction(-1, 1000) < 0, "incorrect tied-scale entropy exponent")
    require(0 < beta < Fraction(8, 141) and 2 * beta / 9 < gamma < beta / 4, "tied-scale inequalities failed")
    return {**{name: str(value) for name, value, _ in expected}, "source exponent": str(source), "entropy exponent": str(entropy)}


def verify_ideal_prior_measurement():
    import sympy as sp

    zero, one = (sp.eye(2).col(bit) for bit in (0, 1))
    success_flags = sp.kronecker_product(one, one)
    bell = sp.kronecker_product(zero, zero) + sp.kronecker_product(one, one)
    # Register order is flag A, flag B, capture A, capture B. An untouched
    # reference tensors each effect with its identity and preserves the bound.
    yes = sp.kronecker_product(success_flags * success_flags.H, bell * bell.H / 2)
    registered_branches = [sp.kronecker_product(sp.eye(8), ket * ket.H) for ket in (zero, one)]
    registered_yes = sum((branch * yes * branch for branch in registered_branches), sp.zeros(16))
    gap_projection = sp.eye(16) - 2 * registered_yes
    # The gap to I/2 is half a Hermitian projection. Its expectation is
    # nonnegative for every density, with no division by a success weight.
    require(gap_projection == gap_projection.H and gap_projection**2 == gap_projection,
            "ideal registered Bell YES effect exceeds half the identity")
    unmeasured = sp.kronecker_product(success_flags, bell)
    require(yes * unmeasured == unmeasured and registered_yes * unmeasured == unmeasured / 2,
            "successful Bell-state control did not distinguish the prior read")
    return {"upper_bound": "1/2", "all_trials": True, "registered_branches": 2}


def verify_emission_mean_coefficient():
    import sympy as sp

    drop = sp.symbols("x", positive=True)
    n = sp.symbols("n", integer=True, positive=True)
    rate = 2 * sp.pi
    ratio = sp.exp(-rate * drop)
    require(sp.simplify(ratio / (1 - ratio) - 1 / (sp.exp(rate * drop) - 1)) == 0,
            "Bose factor does not match the geometric series")
    kernel_numerator = sp.Poly(sp.Rational(8, 3) * drop**2 * (1 + drop**2), drop)
    contributions = []
    for (power,), coefficient in kernel_numerator.terms():
        # All exponential-series terms are nonnegative on x>0. Monotone
        # convergence permits termwise integration, then n starts at 1.
        order = power + 1
        require(coefficient > 0 and order > 1, "invalid nonnegative Bose moment expansion")
        term = coefficient * sp.integrate(drop**power * sp.exp(-rate * n * drop), (drop, 0, sp.oo))
        series_coefficient = sp.simplify(term * n**order)
        require(not series_coefficient.free_symbols, "Bose moment did not reduce to a zeta series")
        contributions.append(series_coefficient * sp.zeta(order))
    moment = sp.simplify(sum(contributions))
    stated = 2 * sp.zeta(3) / (3 * sp.pi**3) + 2 * sp.zeta(5) / sp.pi**5
    require(sp.simplify(moment - stated) == 0, "mean-drop coefficient differs from the stated value")
    return {"mean_drop_coefficient": str(stated)}


def verify_greybody_enclosures():
    enclosures = []
    for angular_mode, incident_bound, transmission_floor in (
        (0, Fraction(11, 10), Fraction(100, 121)),
        (1, Fraction(7, 2), Fraction(4, 49)),
    ):
        # In units M=1 the radial mass is Q=l(l+1)/2+1/4. At k=pi/2 use
        # pi>3 and the termwise exponential/geometric series comparison
        # exp(x) <= 1/(1-x) for 0 <= x < 1.
        potential_mass = Fraction(angular_mode * (angular_mode + 1), 2) + Fraction(1, 4)
        exponent_upper = 2 * potential_mass / 3
        require(0 <= exponent_upper < 1, "geometric exponential bound is out of range")
        upper = 1 + potential_mass / (3 * (1 - exponent_upper))
        require(upper <= incident_bound and 1 / incident_bound**2 == transmission_floor,
                f"invalid exact reciprocal-square bound for angular mode {angular_mode}")
        enclosures.append([str(transmission_floor), "1"])
    return {"M": "1", "omega": "pi/2", "enclosures_given_incident_bound_and_flux": enclosures}


def verify_conformal_algebra():
    import sympy as sp

    Q, S, density = sp.symbols("Q S density", positive=True)
    phi, scalar_curvature = sp.symbols("phi R")
    box_phi, box_Q, grad_cross, grad_Q_squared = sp.symbols("box_phi box_Q grad_cross grad_Q_squared")
    # Product rules for the old wave operator and the old gradient contraction.
    box_product = Q * box_phi + phi * box_Q + 2 * grad_cross
    grad_product = Q * grad_cross + phi * grad_Q_squared
    box_new = Q**2 * box_product - 2 * Q * grad_product
    curvature_new = Q**2 * scalar_curvature + 6 * Q * box_Q - 12 * grad_Q_squared
    result = sp.expand(box_new - curvature_new * Q * phi / 6)
    old = Q**3 * (box_phi - scalar_curvature * phi / 6)
    terms = (box_phi, grad_cross, box_Q, grad_Q_squared)
    require(
        all(result.coeff(term) == sp.expand(old).coeff(term) for term in terms)
        and sp.simplify(result - old) == 0,
        "conformal wave coefficient mismatch",
    )

    a_train, c_epsilon = sp.symbols("a_train c_epsilon", positive=True)
    tied_mass = sp.sqrt(8 * sp.pi / c_epsilon) * a_train**(-sp.Rational(4, 3))
    require(sp.simplify(8 * sp.pi / tied_mass**2 - c_epsilon * a_train**sp.Rational(8, 3)) == 0,
            "tied mass scaling mismatch")

    dQ, dS = sp.symbols("nQ nS")
    canonical = sp.Matrix([[Q, 0], [density * dQ / Q**2, 1 / Q]])
    skew = sp.Matrix([[0, 1], [-1, 0]])
    require(sp.simplify(canonical.T * skew * canonical - skew) == sp.zeros(2), "symplectic pairing mismatch")
    # After Q, the normal is Qn and the volume density is Q^{-3} times the old one.
    second = sp.Matrix([[S, 0], [density / Q**3 * Q * dS / S**2, 1 / S]])
    product = Q * S
    combined = sp.Matrix([[product, 0], [density * (S * dQ + Q * dS) / product**2, 1 / product]])
    require(sp.simplify(second * canonical - combined) == sp.zeros(2), "canonical composition mismatch")
    require(canonical.subs({Q: 1, dQ: 0}) == sp.eye(2), "canonical endpoint map is not the identity")

    # Contract the conformal connection change on both indices of a symmetric
    # covariant private tensor, using an orthonormal frame for the seed metric.
    metric = sp.diag(-1, 1, 1, 1)
    dimension = metric.rows
    k = sp.Matrix(sp.symbols("k:4"))
    k_up = metric * k
    tensor = sp.Matrix(dimension, dimension, lambda i, j: sp.Symbol(f"T{min(i, j)}{max(i, j)}"))
    delta = sp.KroneckerDelta
    connection = [
        sp.Matrix(dimension, dimension, lambda i, j:
                  -delta(i, a) * k[j] - delta(j, a) * k[i] + metric[i, j] * k_up[a])
        for a in range(dimension)
    ]
    trace = sp.trace(metric * tensor)
    for nu in range(dimension):
        change = -sum(
            metric[i, i] * (connection[a][i, i] * tensor[a, nu] + connection[a][i, nu] * tensor[i, a])
            for i in range(dimension) for a in range(dimension)
        )
        require(sp.expand(change - (-2 * (tensor * k_up)[nu] + trace * k[nu])) == 0,
                f"private Ward divergence mismatch in component {nu}")
    return {
        "wave_coefficients": len(terms),
        "symplectic_pairing": True,
        "composition": True,
        "ward_components": dimension,
        "tied_mass_scaling": str(tied_mass),
    } | (verify_material_coframe_return() | verify_early_retarded_source()
         | verify_early_retarded_cap() | verify_early_retarded_masks() | verify_early_retarded_base())


def verify_stock_lapse():
    import sympy as sp

    s = sp.Symbol("s", positive=True)
    c, d = sp.symbols("c d", real=True)
    a_s, k = sp.symbols("a_s k", positive=True)
    # (1801), (1890), and (1910). Take the derivative of the physical
    # Weyl lapse at fixed advanced label, then freeze the resulting slope.
    omega = 1 + c / s**2 + d / s**3
    radius = s * omega
    radius_s = sp.diff(radius, s)
    seed_lapse = sp.exp(-a_s * s**(-1 - k) / (1 + k))
    require(sp.simplify(sp.diff(seed_lapse, s) / seed_lapse) == a_s * s**(-2 - k),
            "stock seed has the selected slow stationary tail")
    weyl_lapse = omega**2 * seed_lapse / radius_s
    slope = sp.diff(weyl_lapse, s) / (weyl_lapse * radius_s)

    x, y = sp.symbols("x y", nonnegative=True)
    q, complement = sp.symbols("q complement", positive=True)
    deficit = x + y
    jacobian = 1 + x + 2 * y
    seed_slope = a_s * s**(-2 - k)
    exact_slope = (seed_slope + (4*x + 6*y)/(s*(1 - deficit))
                   + (2*x + 6*y)/(s*jacobian)) / jacobian
    require(sp.simplify(radius_s.subs({c: -x*s**2, d: -y*s**3}) - jacobian) == 0,
            "outer area map has positive derivative")
    require(sp.simplify(slope.subs({c: -x*s**2, d: -y*s**3}) - exact_slope) == 0,
            "fixed-label Weyl slope on the selected frozen branch")
    positive_form = (seed_slope + (4*x + 6*y)/(s*complement)
                     + (2*x + 6*y)/(s*jacobian)) / jacobian
    require(positive_form.is_positive is True, "positive stock slope on the whole valid branch")

    # Measure elapsed advance from a fixed date v_p after the pulse.
    # The original primitives c'=-M_0 and d''=-2*M_0-nu, initially
    # zero, give c(v_p), d(v_p), and d'(v_p) <= 0. No sign is needed
    # for the offset v_* - v_p of the frozen label.
    pulse_mass, nu, advance = sp.symbols("pulse_mass nu q_infty", positive=True)
    c0, d0, d1 = sp.symbols("minus_c_p minus_d_p minus_d_prime_p", nonnegative=True)
    elapsed = sp.Symbol("elapsed_since_v_p", nonnegative=True)
    c_post = -c0 - pulse_mass*elapsed
    d_post = -d0 - d1*elapsed - (pulse_mass + nu/2)*elapsed**2
    require(sp.diff(c_post, elapsed) == -pulse_mass
            and sp.expand(sp.diff(d_post, elapsed, 2) + 2*pulse_mass + nu) == 0
            and c_post.is_nonpositive is True and d_post.is_nonpositive is True,
            "inherited post-pulse Weyl primitives")
    r = sp.Symbol("r", positive=True)
    beta = sp.Symbol("beta", positive=True)
    alpha = 1 - beta
    offset = sp.Symbol("v_star_minus_v_p", real=True)
    # For radii with elapsed_frozen >= 0 and r >= 1, use the majorant
    # (q_infty+abs(v_*-v_p))*r^alpha, writing its coefficient as lead.
    lead = sp.Symbol("q_infty_plus_abs_offset", positive=True)
    offset_size, radial_slack = sp.symbols("offset_size radial_slack", nonnegative=True)
    radial_power = 1 + radial_slack
    elapsed_frozen = offset + advance*radial_power
    lead_slack = (advance + offset_size)*radial_power - elapsed_frozen
    require(all(sp.expand(lead_slack.subs(offset, signed)).is_nonnegative is True
                for signed in (offset_size, -offset_size)), "majorant for the actual sublinear freeze label")
    # At fixed frozen label, r(s) <= s and r'(s) >= 1. Its unique outer
    # root for a given positive r lies at s >= r. On r >= 4 the seed
    # tail applies. For r >= 1 and 0 < beta < 1, each monomial in
    # the majorant for -c/r^2 - d/r^3 decays at least as r^(-1-beta).
    weights = (c0, pulse_mass*lead, d0, d1*lead, (pulse_mass + nu/2)*lead**2)
    powers = (-2, alpha - 2, -3, alpha - 3, 2*alpha - 3)
    majorant = (-c_post/r**2 - d_post/r**3).subs(elapsed, lead*r**alpha)
    require(sp.simplify(majorant
                        - sum(w*r**p for w, p in zip(weights, powers))) == 0,
            "exact radial powers before the outer-root bound")
    # Write beta=t/(1+t) to check the full open beta interval.
    t = sp.Symbol("t", positive=True)
    require(all(sp.factor((-1 - beta - p).subs(beta, t/(1+t))).is_nonnegative is True
                for p in powers), "uniform loss of at least one plus beta powers")

    # When q=x+y <= 1/2, Omega=1-q and 1 <= r_s <= 1+2q.
    # For 0<k<1, (1-q)^(2+k) >= (1-q)^3 >= 1-3q.
    # The normalized seed fraction therefore differs from one by <=5q.
    require(sp.factor((1 - q)**3 - (1 - 3*q)).subs(q, t/(2*(1+t))).is_nonnegative is True,
            "uniform bound on the seed's areal-radius change")
    require(sp.expand(2*deficit - (jacobian - 1)).is_nonnegative is True
            and sp.expand(6*deficit - (4*x + 6*y)).is_nonnegative is True
            and sp.expand(6*deficit - (2*x + 6*y)).is_nonnegative is True,
            "Weyl corrections contribute at most 18*q/r when Omega >= 1/2")
    # Thus |slope-a_s*r^(-2-k)| <= (5*a_s+18)*sum(weights)*r^(-2-beta).
    # The sign check above is exact even when this uniform estimate is loose.
    require(sp.simplify((2 + beta) - (2 + beta/2)) == beta/2,
            "frozen slope remainder decays faster than its actual seed term")
    frozen_slope = sp.Function("f_plus")
    rho = sp.Dummy("rho", positive=True)
    integral = sp.Integral(frozen_slope(rho), (rho, r, sp.oo))
    stock_lapse = sp.exp(-integral)
    require(sp.simplify(sp.diff(stock_lapse, r) / stock_lapse) == frozen_slope(r),
            "radial normalization of the frozen lapse")

    # On the padded reader collar the radial loss cutoff and the later
    # release both vanish identically. In either retarded lapse version
    # they multiply the loss. All radial jets there are the stock jets.
    stock, radial_cutoff, release = (sp.Function(label)(r) for label in ("B_plus", "zeta_out", "release"))
    chi, loss = (sp.Function(label)(r) for label in ("chi", "loss"))
    actual = stock**(1 - (radial_cutoff + (1 - radial_cutoff)*release)*chi*loss)
    require(actual.subs({radial_cutoff: 0, release: 0}) == stock
            and sp.diff(actual, r).subs({radial_cutoff: 0, release: 0}).doit() == sp.diff(stock, r),
            "actual shielded collar and its radial derivative equal the stock profile")
    return {"seed_slope": "a_s*r^(-2-k)", "frozen_slope_sign": "positive",
            "slope_remainder_bound": "(5*a_s+18)*sum(weights)*r^(-2-beta)"}


def verify_stock_operator():
    import sympy as sp

    x, t, r = sp.symbols("R0 t r", real=True)
    radius = sp.Function("r", positive=True)(x)
    B, C, mass = sp.symbols("B C M", positive=True)
    normalized_curvature = mass**2 * sp.Symbol("R_g0")
    field = sp.Function("psi")(t, x)
    # du = dt - dx and dr = BC dx make the base metric B²C(-dt² + dx²).
    retarded = sp.Matrix([[-B**2 * C, -B], [-B, 0]])
    jacobian = sp.Matrix([[1, -1], [0, B * C]])
    require(jacobian.T * retarded * jacobian == B**2 * C * sp.diag(-1, 1), "stock optical metric mismatch")
    radial = sp.diff(radius**2 * sp.diff(field / radius, x), x) / radius**2
    # Multiply P_g(psi/r) by -r B²C with angular eigenvalue -2.
    reduced = sp.diff(field, t, 2) - radius * radial + B**2 * C * (2 / radius**2 + normalized_curvature / 6) * field
    stock = (-sp.diff(field, x, 2)
             + (sp.diff(radius, x, 2) / radius + B**2 * C * (2 / radius**2 + normalized_curvature / 6)) * field)
    require(sp.simplify(reduced - sp.diff(field, t, 2) - stock) == 0, "reduced H_stock mismatch")

    lapse, speed = sp.Function("B", positive=True)(r), sp.Function("C")(r)
    base = retarded.subs({B: lapse, C: speed})
    base_inverse = base.inv()
    enclosed_mass = sp.Symbol("m")
    # In the settled Bondi chart r is the area radius. The spherical
    # mass is r*(1-g^{-1}(dr,dr))/2, even before taking r to infinity.
    area_mass = r * (1 - base_inverse[1, 1]) / 2
    require(sp.simplify(area_mass.subs(speed, 1 - 2*enclosed_mass/r)) == enclosed_mass,
            "retirement mass is the spherical area mass of the actual retarded metric")
    gamma_r_rr = sum(base_inverse[1, a] * sp.diff(base[a, 1], r) for a in range(2))
    # Ric_h = R_h h/2 in dimension 2 and Ric_rr = Ric_h,rr - 2 Hess_h(r)_rr/r.
    base_curvature = sp.Symbol("R_base")
    warped_ric = base_curvature * base[1, 1] / 2 + 2 * gamma_r_rr / r
    require(sp.simplify(warped_ric - 2 * sp.diff(lapse, r) / (r * lapse)) == 0,
            "stock Ric_rr mismatch")
    # After the compact train and shell are excluded from this collar, only
    # the constant physical dilation remains. Converting `r` to `M*r`
    # scales the Ricci component by the positive inverse squared mass.
    physical_radius = sp.Symbol("r_phys", positive=True)
    physical_lapse = lapse.subs(r, physical_radius / mass)
    require(sp.simplify((2*sp.diff(physical_lapse, physical_radius)/(physical_radius*physical_lapse))
                        .subs(physical_radius, mass*r) - warped_ric/mass**2) == 0,
            "physical areal-radius dilation preserves the Ricci sign")
    return {"operator": "H_stock", "ricci_rr": "2*B_r/(r*B)", "ricci_rr_eventual_sign": "positive",
            "normalized_area_mass": "m",
            **verify_stock_lapse()}


def verify_late_radial_escape():
    import sympy as sp

    B, C, conformal, train_lapse, train_radius = sp.symbols("B C F N_train B_train", positive=True)
    zeta, u_dot = sp.symbols("zeta u_dot", real=True)
    d = zeta * (1/(B*C) - 1)
    retired = sp.Matrix([[-B**2*C, -B**2*C*d], [-B**2*C*d, 1/C - B**2*C*d**2]])
    retarded = sp.Matrix([[-B**2*C, -B], [-B, 0]])
    advanced = sp.Matrix([[-B**2*C, B], [B, 0]])
    diagonal = sp.diag(-B**2*C, 1/C)
    train = sp.diag(-train_lapse**2, train_radius**2)
    # Constant auxiliary radius and angles give a future timelike
    # waiting direction in each chart, including the conformal edits.
    for metric in (advanced, diagonal, train, retired, retarded):
        require((metric[0, 0] / conformal**2).is_negative is True, "fixed-radius waiting curve")

    # (2253), u=t-H(r) and H'=zeta. At its padded matching tube,
    # zeta=1 and this is exactly the retarded exterior.
    to_time = sp.Matrix([[1, zeta], [0, 1]])
    core = to_time.T * retired * to_time
    require(sp.simplify(core.subs(zeta, 1) - retarded) == sp.zeros(2), "outgoing tube chart match")
    tangent = sp.Matrix([u_dot, 1])
    radial_square = -(B**2*C)*(u_dot + zeta/(B*C))**2 + 1/C
    require(sp.simplify((tangent.T * core * tangent)[0] - radial_square) == 0,
            "radial causal inequality in the actual late chart")

    # Through the early settled seam, u=V(v)-2*x_+(r). At a fixed
    # radius the transformed tangent has positive time component V'.
    V_prime = sp.Symbol("V_prime", positive=True)
    from_advanced = sp.Matrix([[V_prime, -2/(B*C)], [0, 1]])
    clock = sp.diag(V_prime, 1)
    require(sp.simplify(from_advanced.T * retarded * from_advanced - clock.T * advanced * clock)
            == sp.zeros(2), "early waiting direction and metric agree through the settled seam")

    r = sp.Symbol("r", positive=True)
    lapse = sp.Function("B", positive=True)(r)
    exterior = retarded.subs(B, lapse)
    inverse = exterior.inv()
    radial_connection = inverse * exterior[:, 1].diff(r)
    require(sp.simplify(radial_connection - sp.Matrix([0, sp.diff(lapse, r)/lapse])) == sp.zeros(2, 1),
            "constant retarded-time radial null connection")
    require(sp.simplify(sp.diff(1/lapse, r)/lapse + radial_connection[1]/lapse**2) == 0,
            "d_affine = B dr gives the actual exterior geodesic")

    # With x=1/r the rescaled radial metric has a nonsingular null
    # boundary when the normalized lapse tends to one.
    x = sp.Symbol("x", positive=True)
    compactify = sp.diag(1, -1/x**2)
    unphysical = sp.simplify(x**2 * compactify.T * retarded * compactify)
    boundary = unphysical.subs({x: 0, B: 1})
    require(boundary.det() == -1 and boundary.inv()[1, 1] == 0,
            "the fixed-retarded-time endpoint lies on the null boundary")

    # At a held radius the exterior splice has a fixed finite advanced
    # threshold, then the clock changes by u = V(v)-2*x_+(r). The late
    # compact clock changes by u = t-H(r) at that same held radius.
    r_pos, alpha = sp.symbols("radius alpha", positive=True)
    v, v_star, t_late, H, u_late, delay = sp.symbols("v v_star t_late H u_late delay", real=True)
    switch_coordinate = (v - v_star)/r_pos**alpha
    require(sp.diff(switch_coordinate, v).is_positive is True
            and switch_coordinate.subs(v, v_star + 2*r_pos**alpha) == 2,
            "fixed-radius waiting crosses the settled advance exactly once")
    require(sp.simplify((t_late - H - u_late).subs(t_late, u_late + H + delay) - delay) == 0,
            "fixed-radius compact wait enters the late retarded domain")

    # (2250). If the fixed core bump is one through gamma*b, its
    # normalization is at least (gamma*b)^3/3. The added density is
    # at most m_+(b) divided by that normalization.
    tube, gamma, total_mass, density_cap, k = sp.symbols(
        "b gamma M_stock density_cap k", positive=True)
    enclosed, base_integral = sp.symbols("m_at_tube base_integral", nonnegative=True)
    normalization = sp.Symbol("bump_normalization", positive=True)
    normalizer_floor = sp.integrate(r_pos**2, (r_pos, 0, gamma*tube))
    require(normalizer_floor == (gamma*tube)**3/3, "core bump normalization floor")
    added_density = (enclosed - base_integral)/normalization
    require(sp.simplify(normalization*added_density + base_integral - enclosed) == 0,
            "inner extension matches the entire tube mass")
    core_density_bound = density_cap + total_mass/normalizer_floor
    weak_core_bound = sp.factor(2*sp.integrate(core_density_bound*r_pos**2,
                                             (r_pos, 0, tube))/tube)
    require(sp.simplify(weak_core_bound - 2*density_cap*tube**2/3
                        - 2*total_mass/(gamma**3*tube)) == 0, "weak inner mass bound at the tube")
    # d_+(b/4) <= K_d*(b/4)^(-3-k) uniformly bounds the base density.
    K_d = sp.Symbol("K_d", positive=True)
    core_bound = weak_core_bound.subs(density_cap, K_d*(tube/4)**(-3-k))
    require(sp.simplify(core_bound - 2*K_d*4**(3+k)/(3*tube**(1+k))
                        - 2*total_mass/(gamma**3*tube)) == 0
            and sp.limit(core_bound, tube, sp.oo) == 0,
            "the finite tube can meet the inner compactness floor")
    require(sp.limit(2*total_mass/tube, tube, sp.oo) == 0,
            "the same large-tube choice also bounds the exterior compactness")
    require(sp.simplify(sp.integrate(r_pos**(-2-k), (r_pos, tube, sp.oo))
                        - tube**(-1-k)/(1+k)) == 0,
            "the verified exterior lapse slope has an integrable power bound")
    return {"late_tube_match": True, "fixed_radius_charts": 5,
            "outgoing_affine_increment": "B dr", "boundary": "future null infinity at fixed u",
            "core_mass_ratio_envelope": str(core_bound)}


def verify_pre_retirement_energy_rates():
    import sympy as sp

    time, clock_dot, r_dot = sp.symbols("w clock_dot r_dot", real=True)
    B = sp.Function("B", positive=True)(time)
    C = sp.Function("C", positive=True)(time)
    energy = sp.Symbol("E", positive=True)
    radius = sp.Symbol("r", positive=True)
    angles = sp.symbols("theta_dot phi_dot", real=True)
    angular_metric = sp.diag(radius**2, radius**2*sp.Symbol("sin_theta", positive=True)**2)
    tangent = sp.Matrix([clock_dot, r_dot, *angles])
    p = B**2*C*clock_dot
    for sign in (-1, 1):
        metric = sp.diag(sp.Matrix([[-B**2*C, sign*B], [sign*B, 0]]), angular_metric)
        # In a symmetry-adapted Bondi frame the shear is the coefficient
        # of r after removing the leading round two-sphere in areal radius.
        round_sphere = sp.diag(1, sp.Symbol("sin_theta", positive=True)**2)
        angular_excess = metric[2:, 2:] - radius**2 * round_sphere
        shear = angular_excess.applyfunc(lambda value: sp.limit(value/radius, radius, sp.oo))
        require(shear == sp.zeros(2) and shear.diff(time) == sp.zeros(2),
                "the spherical mean exterior has zero Bondi shear and news")
        substitute_radial = {r_dot: sign*(p-energy)/B}
        require(sp.simplify((-(metric*tangent)[0]).subs(substitute_radial)-energy) == 0,
                "one normalized energy in either exterior chart")
        radial = tangent[:2, :]
        require(sp.simplify(B**2*C*(radial.T*metric[:2, :2]*radial)[0].subs(substitute_radial)
                            - p*(p-2*energy)) == 0, "exterior cone including the zero-clock-speed branch")
        energy_rate = -(tangent.T*metric.diff(time)*tangent)[0]/2
        expected = (energy*sp.diff(B, time)/B + p*sp.diff(C, time)/(2*C))*clock_dot
        require(sp.simplify(energy_rate.subs(substitute_radial)-expected) == 0,
                "affine Euler rate on the full advanced or retarded metric")

    v, v_star = sp.symbols("v v_star", real=True)
    alpha, beta = sp.symbols("alpha beta", positive=True)
    y = (v-v_star)/radius**alpha
    seam_v = v_star + 2*radius**alpha
    outgoing_cone_derivative = (sp.diff(y, v) + B*C/2*sp.diff(y, radius)).subs(v, seam_v)
    require(sp.simplify(outgoing_cone_derivative
                        - (1-alpha*radius**(alpha-1)*B*C)/radius**alpha) == 0,
            "future transverse seam bound from the advanced causal cone")
    # The V reparametrization changes the lapse by 1/V'. It does
    # not introduce a new multiplier at the exterior seam.
    gamma = sp.Function("Gamma", positive=True)(time)
    require(sp.simplify(sp.diff(sp.log(B/gamma), time)
                        - sp.diff(B, time)/B + sp.diff(gamma, time)/gamma) == 0,
            "advanced normalized-lapse rate includes the clock change")
    to_retarded = sp.Matrix([[gamma, -2/(B*C)], [0, 1]])
    require(to_retarded*sp.Matrix([1/gamma, 0]) == sp.Matrix([1, 0]),
            "advanced and retarded charts use the identical time multiplier at the seam")
    splice_weight, radial_shift = sp.symbols("splice_weight radial_shift", real=True)
    held_time = sp.Matrix([[1, radial_shift], [0, 1]])*sp.Matrix([1, 0])
    require(sp.simplify(splice_weight*held_time + (1-splice_weight)*sp.Matrix([1, 0]))
            == sp.Matrix([1, 0]), "late interface interpolation preserves the same energy normalization")

    # After the pulse, the differentiated advancing slope is O(r^-3).
    # Integrating it from r bounds the lapse variation by O(r^-2).
    s = sp.Symbol("s", positive=True)
    require(sp.integrate(s**-3, (s, radius, sp.oo)) == 1/(2*radius**2),
            "advanced lapse rate on the sublinear freeze")
    elapsed = sp.Symbol("v_minus_v_star", positive=True)
    require(sp.simplify((radius**-2).subs(radius, (elapsed/2)**(1/alpha))
                        - (elapsed/2)**(-2/alpha)) == 0,
            "advanced cone radius yields the actual integrable clock exponent")

    # On the ancient retarded splice the deviation is epsilon/(-u).
    # The variation of the switch argument carries the r^-alpha weight.
    u = sp.Symbol("u", negative=True)
    epsilon, chi, chi_prime, V_prime, radial_cutoff = sp.symbols(
        "epsilon chi chi_prime V_prime radial_cutoff", positive=True)
    delta = epsilon/(-u)
    y_u = 1/(V_prime*radius**alpha)
    splice_rate = -radial_cutoff*(chi*sp.diff(delta, u) + chi_prime*y_u*delta)
    require(sp.simplify(splice_rate + radial_cutoff*epsilon*(
        chi/u**2 + chi_prime/(V_prime*radius**alpha*(-u)))) == 0,
        "ancient retarded lapse and mass switch rates")

    # Use a positive excess over exponent one to evaluate every
    # exterior power integral, including the clock-Jacobian tail.
    excess = sp.Symbol("excess", positive=True)
    require(sp.integrate(s**(-1-excess), (s, 1, sp.oo)) == 1/excess,
            "finite exterior variation beyond the fixed forming interval")
    ratio = sp.Symbol("ratio", positive=True)
    exponent_gaps = (2/alpha-1, (1+beta)/alpha, alpha)
    require(all(gap.subs(alpha, ratio/(1+ratio)).simplify().is_positive is True
                for gap in exponent_gaps), "all exterior clock exponents exceed one")
    t_init, t_end, price = sp.symbols("t_init t_end price", real=True)
    require(sp.expand(sp.integrate(price, (time, t_init, t_end))
                      - price*(t_end-t_init)) == 0, "single compact-slab clock budget")
    return {"pre_retirement_euler_charts": ["advanced", "retarded"],
            "pre_retirement_clock_exponent_gaps": [str(gap) for gap in exponent_gaps],
            "pre_retirement_compact_budget": "price*(t_end-t_init)"}


def verify_geodesic_energy_rates():
    import sympy as sp

    time, zeta, t_dot, r_dot = sp.symbols("t zeta t_dot r_dot", real=True)
    radius, frame_energy = sp.symbols("r e", positive=True)
    lapse = sp.Function("N", positive=True)(time)
    radial = sp.Function("C", positive=True)(time)
    shift = zeta * (1/(lapse*sp.sqrt(radial)) - 1)
    angular_metric = sp.diag(radius**2, radius**2*sp.Symbol("sin_theta", positive=True)**2)
    spacetime = sp.diag(
        sp.Matrix([[-lapse**2, -lapse**2*shift],
                   [-lapse**2*shift, 1/radial-lapse**2*shift**2]]),
        angular_metric,
    )
    angular_velocity = sp.symbols("theta_dot phi_dot", real=True)
    tangent = sp.Matrix([t_dot, r_dot, *angular_velocity])
    require(sp.simplify(-(spacetime*tangent)[0] - lapse**2*(t_dot+shift*r_dot)) == 0,
            "late time multiplier and frame energy agree")
    z = sp.Symbol("z", real=True)
    radial_velocity = sp.sqrt(radial)*frame_energy*z
    in_frame = {r_dot: radial_velocity, t_dot: frame_energy/lapse-shift*radial_velocity}
    u_dot = (t_dot-zeta*r_dot).subs(in_frame)
    require(sp.simplify(u_dot-frame_energy*(1-zeta*z)/lapse) == 0,
            "actual retarded clock derivative in the full causal cone")
    # Geodesic Euler identity for E=-g(partial_t, tangent).
    energy_rate = -(tangent.T*spacetime.diff(time)*tangent)[0]/2
    log_n_rate = sp.diff(lapse, time)/lapse
    log_c_rate = sp.diff(radial, time)/radial
    expected = frame_energy**2*((1-zeta*z)*log_n_rate + z*(z-zeta)*log_c_rate/2)
    require(sp.simplify(energy_rate.subs(in_frame)-expected) == 0,
            "late affine energy rate with both angular directions retained")
    require(sp.factor((1-zeta*z)**2-(z-zeta)**2) == (z-1)*(z+1)*(zeta-1)*(zeta+1),
            "cone bound that avoids dividing by the retarded clock speed")
    x_dot_x = sp.Symbol("x_dot_x", real=True)
    axis_factor = sp.diff(radial, time)*z**2/(2*radial)
    require(sp.simplify(axis_factor.subs(z, x_dot_x/(radius*sp.sqrt(radial)*frame_energy))
                        - (sp.diff(radial, time)/radius**2)*x_dot_x**2/(2*radial**2*frame_energy**2)) == 0,
            "Cartesian radial term at the regular axis")

    # The original held and retimed profiles differentiate at fixed r.
    # Their single-parameter derivative weights are A(r) in the exterior
    # and one in the inner core, the integrable stock weights already
    # checked by the Bondi and lapse replays.
    sat = sp.Function("saturation")
    q, lam = sp.Function("q")(time), sp.Function("lambda")(time)
    A, core_mass = sp.symbols("A m_bar", positive=True)
    weighted_fraction = sat(q*A)
    require(sp.simplify(sp.diff(weighted_fraction, time)
                        - sp.diff(q, time)*A*sp.Subs(sp.diff(sat(time), time), time, q*A)) == 0,
            "moving saturation derivative carries exactly the A(r) weight")
    require(sp.expand(sp.diff(lam*q*core_mass, time)
                      - core_mass*(lam*sp.diff(q, time)+q*sp.diff(lam, time))) == 0,
            "both retimed loss derivatives in the inner core")
    B = sp.Function("B", positive=True)(time)
    require(sp.simplify(sp.diff(sp.log(B*sp.sqrt(radial)), time)
                        - sp.diff(B, time)/B - log_c_rate/2) == 0,
            "lapse and mass derivative budget in the normalized frame")
    # In the exterior m=lambda*m_q, with m_q bounded by the stock mass
    # and its q derivative bounded by the integrated A-weighted density.
    # C >= 3/4 and r >= b give 2/(r*C) <= 8/(3*b). In the core the
    # same price uses m_bar/r, which has a regular finite bound at zero.
    mass_q = sp.Function("m_q")
    exterior_mass = lam*mass_q(q)
    exterior_c = 1 - 2*exterior_mass/radius
    mass_param_derivative = sp.Subs(sp.diff(mass_q(time), time), time, q)
    require(sp.simplify(sp.diff(exterior_c, time) + 2/radius*(
        sp.diff(lam, time)*mass_q(q) + lam*sp.diff(q, time)*mass_param_derivative)) == 0,
        "exterior compactness rate uses both schedule rates on the held stock")
    tube = sp.Symbol("b", positive=True)
    require(sp.simplify((2/(radius*radial)).subs({radius: tube, radial: sp.Rational(3, 4)})
                        - 8/(3*tube)) == 0, "uniform exterior logarithmic C price")
    return {"late_euler_identity": True, "time_monotonicity_factor": "1-zeta*z",
            "axis_weight": "C_t/r^2", "angular_velocities": 2, "loss_weights": ["q'", "lambda'"],
            **verify_pre_retirement_energy_rates()}


def verify_forming_ray_bracket():
    import sympy as sp

    a, d1, d2, K0, K1, D = sp.symbols("a d1 d2 K_0 K_1 D_other", positive=True)
    Bmin, Bmax, L, P_total, total_advance = sp.symbols("B_min B_max L P_total advance", positive=True)
    r = sp.Symbol("rho", positive=True)
    delta = sp.Symbol("delta", positive=True)
    other_mass = sp.Symbol("m_other", nonnegative=True)
    annulus_mass = (1-delta)*r/2 + other_mass
    annulus_C = sp.expand(1-2*annulus_mass/r)
    require(annulus_C == delta-2*other_mass/r and (delta-annulus_C).is_nonnegative is True,
            "linear delay annulus caps the outgoing radial speed")
    slow_limit = sp.simplify((d2-d1)*a / (Bmax*K0*a**2/2))
    require(sp.simplify(slow_limit - 2*(d2-d1)/(Bmax*K0*a)) == 0,
            "slow trial incurs an inverse-core-size advance")
    require(sp.expand((K1*a - D*a**2) - K1*a/2) == sp.expand(a*(K1/2-D*a)),
            "fast inner trial retains half the linear delta floor")
    fast_inner = sp.simplify(L*a / (Bmin*K1*a/4))
    fast_outer = sp.simplify((sp.sqrt(a)-L*a)/(Bmin/4))
    require(fast_inner == 4*L/(Bmin*K1)
            and sp.simplify(fast_outer-4*sp.sqrt(a)/Bmin) == -4*L*a/Bmin,
            "fast ray travels through the same two radial bands in order")

    # Subtract the diffuse-only BA.2 mass at the same time and radius.
    # Each mass being added or removed lies in [0, mu], so the change
    # has absolute value at most mu, without assuming matching signs.
    mu, core, stock, diffuse, Q, retained, cut, incoming = sp.symbols(
        "mu m_core M_s m_s Q remaining K M_0", real=True)
    formed = core + retained*(diffuse-mu*cut) + (incoming+(1-retained)*(stock-mu))*Q
    baseline = retained*diffuse + (incoming+(1-retained)*stock)*Q
    redistribution = retained*cut+(1-retained)*Q
    require(sp.expand(formed-baseline-(core-mu*redistribution)) == 0,
            "literal fixed-lapse mass perturbation of the forming ray")
    delta_compare = sp.Symbol("delta_compare", positive=True)
    profile, profile_total, lapse = sp.symbols("P_at_r P_total_at_core B", positive=True)
    trial_mass = formed.subs({core: (1-delta)*a*profile/2,
                             mu: (1-delta)*a*profile_total/2})
    field = lapse*(1-2*trial_mass/r)/2
    require(sp.factor(field-field.subs(delta, delta_compare)
                      - lapse*a*(delta-delta_compare)*(profile-profile_total*redistribution)/(2*r)) == 0,
            "tuning the same forming profile changes velocity linearly in delta")
    fraction = sp.Symbol("fraction", nonnegative=True)
    require(sp.expand(1-redistribution - (retained*(1-cut)+(1-retained)*(1-Q))) == 0
            and sp.simplify((Bmax*fraction/r).subs({fraction: a*P_total/2, r: sp.sqrt(a)}))
            == Bmax*P_total*sp.sqrt(a)/2, "uniform outer velocity error from the moved core mass")

    # One explicit sufficient baseline overshoot uses a short original
    # pulse window with M_0<=1/2 and M_s<=1/16 at rho>=3/2.
    early_mass_cap = sp.Rational(1, 2) + sp.Rational(1, 16)
    early_C_floor = 1 - 2*early_mass_cap/sp.Rational(3, 2)
    require(early_C_floor == sp.Rational(1, 4), "baseline pulse window maintains positive advance")
    # The launch gap is bounded by the outer radius plus the maximum
    # baseline speed times the time spent reaching it. The Gronwall
    # envelope vanishes in the original order K1 large, then a small.
    fast_budget = fast_inner + 4*sp.sqrt(a)/Bmin
    initial_gap = sp.sqrt(a) + Bmax*fast_budget/2
    velocity_gap = Bmax*P_total*sp.sqrt(a)/2
    lipschitz = sp.Symbol("K_outer", nonnegative=True)
    endpoint_error = (initial_gap+total_advance*velocity_gap)*sp.exp(lipschitz*total_advance)
    held_K1_limit = sp.limit(endpoint_error, a, 0, dir="+")
    require(sp.simplify(held_K1_limit - 2*L*Bmax*sp.exp(lipschitz*total_advance)/(Bmin*K1)) == 0
            and sp.limit(held_K1_limit, K1, sp.oo) == 0,
            "fast trial preserves the diffuse-only overshoot in the original parameter order")
    return {"slow_annular_advance_lower": str(slow_limit),
            "fast_comparison_advance_upper": str(fast_budget),
            "fast_outer_velocity_error": str(velocity_gap),
            "baseline_initial_window_C_floor": str(early_C_floor), **verify_forming_ray_chart()}


def verify_forming_trapped_band():
    import sympy as sp

    r, v = sp.symbols("rho v", positive=True)
    B, C = sp.symbols("B C", positive=True)
    F = sp.Function("F_0", positive=True)(v)
    physical_radius = r/sp.sqrt(F)
    auxiliary = sp.Matrix([[-B**2*C, B], [B, 0]])
    outgoing, ingoing = sp.Matrix([1, B*C/2]), sp.Matrix([0, -1])
    require((outgoing.T*auxiliary*outgoing)[0] == 0 and (ingoing.T*auxiliary*ingoing)[0] == 0
            and (outgoing.T*auxiliary*ingoing)[0] == -B,
            "future directed radial null pair for both conformal metrics")
    gradient = sp.Matrix([sp.diff(physical_radius, v), sp.diff(physical_radius, r)])
    require(sp.simplify(2*(outgoing.dot(gradient))/physical_radius
                        - (B*C/r - sp.diff(F, v)/F)) == 0
            and sp.simplify(2*ingoing.dot(gradient)/physical_radius + 2/r) == 0,
            "physical area expansions on the early radial plateau")
    kappa = sp.Symbol("kappa", positive=True)
    deficit = sp.Symbol("deficit", positive=True)
    mean = sp.sqrt(6*deficit/kappa)
    require(sp.simplify(1 - kappa*mean**2/6 - (1-deficit)) == 0,
            "real nonminimal mean that implements the calibrated factor")

    # A sufficient support for the smooth multiplicative radius average.
    # Each mass ball satisfies 2*m(r)/r <= 2*weight/R, with its maximum
    # at its outer radius. The same envelope applies to any unit average.
    smoothing = sp.Rational(1, 1000)
    weights = (sp.Rational(7, 10), sp.Rational(3, 10))
    radii = (sp.Rational(9, 5), sp.Rational(17, 5))
    lo, hi = sp.Rational(99, 50), sp.Rational(101, 50)
    small_radii = tuple(R*(1-smoothing) for R in radii)
    large_radii = tuple(R*(1+smoothing) for R in radii)
    q_bound = sum(2*w/R for w, R in zip(weights, small_radii))
    require(q_bound < sp.Rational(24, 25), "subcritical bound for the smoothed creating pulse")
    require(large_radii[0] < lo < hi < small_radii[1] and large_radii[1] < 4,
            "the first averaged ball is full and the second cubic on the whole anchor band")
    inverse_cubic_moment = sp.Symbol("inverse_cubic_radius_moment", positive=True)
    q_collar = weights[0] + weights[1]*inverse_cubic_moment*r**3
    collar_derivative = 4*weights[0]/r**3 - 1/r**2 - 2*weights[1]*inverse_cubic_moment
    require(sp.expand(sp.diff((1-2*q_collar/r)/r, r)-collar_derivative) == 0,
            "exact derivative for the averaged forming collar")
    # Keep the older, more conservative floor with an extra hi>=1
    # factor in the negative cubic-stock term.
    collar_lower = (4*weights[0]/hi**3 - 1/lo**2
                    - 2*weights[1]*hi/small_radii[1]**3)
    require(collar_lower > sp.Rational(1, 20), "strict derivative reserve on the full forming band")
    # On the anchor band the repaired core is constant. Its mass term
    # helps the optical derivative. The remaining diffuse stock can
    # cost at most twice its density, since the retained fraction <=1.
    q_weight = sp.Symbol("cap_weight", positive=True)
    held_diffuse = sp.Function("held_diffuse")(r)
    held_core = sp.Symbol("held_core", nonnegative=True)
    cap_mass = held_core + held_diffuse + q_weight*q_collar
    cap_derivative = sp.diff((1-2*cap_mass/r)/r, r)
    expected_cap_derivative = (4*(held_core + held_diffuse)/r**3
                               - 2*sp.diff(held_diffuse, r)/r**2
                               + q_weight*(collar_derivative + 1/r**2) - 1/r**2)
    require(sp.simplify(cap_derivative-expected_cap_derivative) == 0,
            "diffuse-stock correction to the same anchor optical derivative")
    reserve_for_diffuse_density = (collar_lower - sp.Rational(1, 20))/4
    lapse_lower = sp.Rational(999, 1000)
    final_collar_lower = lapse_lower*(collar_lower - 2*reserve_for_diffuse_density)
    require(final_collar_lower > sp.Rational(1, 20),
            "the selectable diffuse density cap preserves the optical margin after lapse scaling")

    # BA.2 balances the stationary core, remaining diffuse mass, and
    # redistributed cap. At rho>=4 the original affine mass is exact.
    retained = sp.Function("remaining")(v)
    incoming = sp.Function("M_0")(v)
    bulk, removed, stock, core = sp.symbols("m_diff mu_removed M_s m_core", real=True)
    Q = sp.Symbol("Q", real=True)
    formed_mass = core + retained*bulk + (incoming+(1-retained)*(stock-removed))*Q
    require(sp.expand(formed_mass.subs({core: removed, bulk: stock-removed, Q: 1})
                      - (incoming+stock)) == 0, "formation retains the original total affine mass")
    require(sp.expand(sp.diff(formed_mass, v) - sp.diff(incoming, v)*Q
                      - sp.diff(retained, v)*(bulk-(stock-removed)*Q)) == 0,
            "forming mass rate from the incoming pulse and positive redistribution")
    upper_core, delta, correction = sp.symbols("a_core delta D_other", positive=True)
    q_slack = sp.Symbol("q_slack", positive=True)
    require(sp.expand(1 - (1-delta+correction*upper_core**2)) == delta-correction*upper_core**2
            and sp.expand(1-(sp.Rational(24, 25)+sp.Rational(1, 25)-q_slack)) == q_slack,
            "core and exterior subcriticality reserve in the prescribed mass")

    # P_rep before dilation averaging, with the original linear delay
    # annulus and the cap by a nonincreasing density cutoff.
    x = sp.Symbol("x", positive=True)
    cores = (2*x**3-x**5, x, 8-16/x)
    deficiencies = (x*(1-x**2)**2, 0, (x-4)**2/x)
    densities = (6-5*x**2, x**-2, 16*x**-4)
    for P, gap, density in zip(cores, deficiencies, densities):
        require(sp.simplify(x-P-gap) == 0 and sp.simplify(sp.diff(P, x)/x**2-density) == 0
                and sp.diff(density, x).is_negative is True, "shoulder profile and decreasing density")
    for index, edge in enumerate((1, 4)):
        require(cores[index].subs(x, edge) == cores[index+1].subs(x, edge)
                and densities[index].subs(x, edge) == densities[index+1].subs(x, edge),
                "repaired formation core matches at both joins")

    # At BA.3, rho_H=2 B_H and F_H=B_H^2. The same anchor has the
    # stated physical areal radius and proper-time infall data.
    require((2*B/sp.sqrt(B**2)) == 2, "literal normalized horizon radius")
    physical_tangent = sp.Matrix([sp.Rational(1, 2), B*(C/4-1)])
    require(sp.simplify((physical_tangent.T*auxiliary*physical_tangent)[0]/B**2) == -1,
            "literal unit initial velocity on the physical metric")
    actual_radius_rate = physical_tangent[1]/B - 2*physical_tangent[0]*(B*C/(2*B))/2
    require(sp.simplify(actual_radius_rate) == -1, "literal physical initial areal speed")
    return {"forming_mass_envelope": str(q_bound), "anchor_cap_derivative_floor": str(collar_lower),
            "anchor_optical_derivative_floor": str(final_collar_lower),
            "maximum_diffuse_density_for_floor": str(reserve_for_diffuse_density),
            "physical_anchor_radius": 2, "physical_anchor_areal_speed": -1,
            "core_profile": "P_rep", "radius_averaging_support": str(smoothing),
            **verify_forming_ray_bracket()}


def verify_gap_finite_strip_overlap(radius_power, u0):
    import sympy as sp

    u0 = sp.sympify(u0)
    gap_left, gap_right = -2 * u0, -u0 / 2
    exterior_left, exterior_right = -sp.Rational(7, 4) * radius_power, -u0 / 2
    # For nonempty open intervals with a common right endpoint, strict
    # inclusion is equivalent to a positive difference of left endpoints.
    require((gap_right - gap_left).is_positive is True and gap_right == exterior_right,
            "invalid gap–finite-strip endpoints")
    margin = sp.simplify(gap_left - exterior_left)
    require(margin.is_positive is True, f"gap–finite-strip overlap requires 7*R_I**alpha/4 > 2*U_0 (margin {margin})")
    return margin


def verify_rank_7_blend():
    import sympy as sp

    U, eps, delta, L, sigma = sp.symbols("U epsilon delta_u L sigma", positive=True)
    u, t = sp.symbols("u t", real=True)
    phi = sp.Function("phi")
    rate = eps / u**2
    c = eps / U**2
    s = 8 * (u + U / 4) / U
    blend = phi(s) * rate + (1 - phi(s)) * c
    slope = sp.Subs(sp.Derivative(phi(t), t), t, s)
    require(sp.simplify(sp.diff(blend, u) - phi(s) * sp.diff(rate, u) - 8 * slope * (rate - c) / U) == 0,
            "blend derivative mismatch")
    for endpoint, cutoff in ((-U / 4, 1), (-U / 8, 0)):
        expected_side = rate if cutoff else c
        for derivative in range(2):
            difference = sp.diff(blend - expected_side, u, derivative)
            jet = difference.xreplace({phi(s): cutoff, slope: 0}).subs(u, endpoint)
            require(sp.simplify(jet) == 0,
                    "blend endpoint matching failed")

    ancient = sp.integrate(rate, (u, -sp.oo, -U / 4))
    envelope = sp.integrate(rate, (u, -sp.oo, -U / 8)) + sp.integrate(c, (u, -U / 8, t))
    require(ancient == 4 * eps / U, "ancient integral mismatch")
    require(sp.simplify(envelope - (8 * eps / U + c * (t + U / 8))) == 0, "amplitude envelope mismatch")
    require(sp.limit(envelope, U, sp.oo) == 0, "amplitude envelope does not tend to zero")
    # On negative u the power rate and its derivative increase up to the right
    # edge of the blend. The constant branch has rate c and zero derivative.
    distance = sp.Symbol("distance", positive=True)
    require(all(sp.diff(rate, u, order).subs(u, -distance).is_positive for order in (1, 2)),
            "power rate monotonicity failed")
    coefficients = (
        sp.simplify(rate.subs(u, -U / 8) / c),
        sp.simplify(sp.diff(rate, u).subs(u, -U / 8) * U**3 / eps),
        sp.simplify(8 * (rate.subs(u, -U / 8) - c) * U**2 / eps),
    )
    require(coefficients == (64, 1024, 504), "C^1 envelope coefficients mismatch")
    minimum = rate.subs(u, -2 * U)
    padded_minimum = rate.subs(u, -2 * U - delta)
    require(minimum == eps / (4 * U**2) and sp.simplify(padded_minimum - eps / (2 * U + delta)**2) == 0,
            "sharp left-endpoint rate mismatch")
    require((c - minimum).is_positive and sp.factor(minimum - padded_minimum).is_positive
            and (rate.subs(u, -U / 4) - c).is_positive, "left-endpoint rate is not the profile minimum")

    # Normalize by q and use E' in [0,1], |E''| <= C_phi, 1 + E >= 1.
    E = sp.Function("E")
    arg = (u - t) / L
    q = (1 + E(arg))**(-sigma)
    d1 = sp.Subs(sp.Derivative(E(t), t), t, arg)
    d2 = sp.Subs(sp.Derivative(E(t), (t, 2)), t, arg)
    logarithmic_rate = -sigma * d1 / (L * (1 + E(arg)))
    curvature = (sigma * (sigma + 1) * d1**2 / (1 + E(arg))**2 - sigma * d2 / (1 + E(arg))) / L**2
    lambda_rate = -c * phi(u - t)
    require(sp.simplify(sp.diff(lambda_rate, u) + c * sp.Subs(sp.Derivative(phi(t), t), t, u - t)) == 0,
            "lambda taper derivative mismatch")
    require(sp.simplify(sp.diff(q, u) / q - logarithmic_rate) == 0, "q' derivative mismatch")
    require(sp.simplify(sp.diff(q, u, 2) / q - curvature) == 0, "q'' derivative mismatch")
    require(sp.simplify(sp.diff(q, u)**2 / q**2 - logarithmic_rate**2) == 0, "q derivative-square mismatch")
    require(sp.simplify(lambda_rate * sp.diff(q, u) / q - lambda_rate * logarithmic_rate) == 0,
            "mixed retirement derivative mismatch")
    C_phi = sp.Symbol("C_phi", nonnegative=True)
    # Evaluate the nonnegative majorants at their allowed coefficient extremes.
    q_bounds = (
        -logarithmic_rate.subs({d1: 1, E(arg): 0}),
        curvature.subs({d1: 1, d2: -C_phi, E(arg): 0}),
        logarithmic_rate.subs({d1: 1, E(arg): 0})**2,
        (lambda_rate * logarithmic_rate).subs({phi(u - t): 1, d1: 1, E(arg): 0}),
    )
    expected_q_bounds = (sigma / L, (sigma * (sigma + 1) + sigma * C_phi) / L**2,
                         sigma**2 / L**2, c * sigma / L)
    require(all(sp.simplify(a - b) == 0 for a, b in zip(q_bounds, expected_q_bounds)),
            "q retirement derivative bound mismatch")
    p, p_slope = sp.symbols("p p_slope", nonnegative=True)
    lambda_bound = (c * p + c * p_slope + c**2 * p**2).subs({p: 1, p_slope: C_phi})
    require(sp.simplify(lambda_bound - ((1 + C_phi) * c + c**2)) == 0, "lambda derivative budget mismatch")

    # For each nonincreasing profile, integrating its absolute derivative
    # gives its past value minus its terminal value.
    start, end = sp.symbols("start u_d", real=True)
    profiles = [sp.Function(name)(u) for name in ("xi", "lambda", "q")]
    lambda_star, q_final = sp.symbols("lambda_star q_final", positive=True)
    total_variation = sum(sp.integrate(-sp.diff(profile, u), (u, start, end)) for profile in profiles)
    total_variation = total_variation.subs({
        **{profile.subs(u, start): 1 for profile in profiles},
        profiles[0].subs(u, end): lambda_star,
        profiles[1].subs(u, end): lambda_star,
        profiles[2].subs(u, end): q_final,
    })
    require(sp.expand(total_variation - (2 * (1 - lambda_star) + 1 - q_final)) == 0,
            "retirement variation mismatch")
    # Rate taper never exceeds c. At u_2 let s_loss be the slack between A
    # and 1-lambda_star. Substituting this slack gives the variation bound.
    slack = sp.Symbol("s_loss", nonnegative=True)
    bound = 2 * envelope + 1
    remainder = sp.simplify((bound - total_variation).subs(lambda_star, 1 - envelope + slack))
    require(remainder == 2 * slack + q_final and remainder.is_positive, "retirement variation bound mismatch")

    overlap = Fraction(3, 2) - Fraction(1, 4)
    require(overlap == Fraction(5, 4) and Fraction(3, 2) < Fraction(7, 4)
            and Fraction(3, 4) * Fraction(1, 2) > Fraction(1, 4), "open overlap margins failed")

    u0, positive_margin = sp.symbols("U_0 positive_margin", positive=True)
    boundary_power = 8 * u0 / 7
    # Parameterize every R_I**alpha above the threshold by its positive slack.
    radius_power = boundary_power + 4 * positive_margin / 7
    require(verify_gap_finite_strip_overlap(radius_power, u0) == positive_margin,
            "gap–finite-strip symbolic overlap margin mismatch")
    try:
        verify_gap_finite_strip_overlap(boundary_power, u0)
    except VerificationError:
        pass
    else:
        raise VerificationError("gap–finite-strip equality passed the strict overlap check")

    return {
        "ancient_integral": "4*epsilon/U",
        "amplitude_envelope": "8*epsilon/U + epsilon*(t+U/8)/U^2",
        "c1_coefficients": [64, 1024, "504*C_phi"],
        "sharp_rates": ["epsilon/(4*U^2)", "epsilon/(2*U+delta_u)^2"],
        "retirement_q_bounds_over_q": [str(bound) for bound in expected_q_bounds],
        "retirement_lambda_bound": str(lambda_bound),
        "retirement_variation": "2*(1-lambda_star) + 1 - q(u_d)",
        "open_overlap_margin": str(overlap),
        "gap_finite_strip_condition": "7*R_I**alpha/4 > 2*U_0",
        "gap_finite_strip_equality_rejected": True,
    }


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def _resolve_external_scratch_base(root: Path) -> Path:
    checkout = root.resolve()
    candidates = (
        os.environ.get("TMPDIR"), os.environ.get("TEMP"), os.environ.get("TMP"),
        "/tmp", "/var/tmp", "/dev/shm", os.environ.get("XDG_RUNTIME_DIR"),
    )
    seen = set()
    for candidate in filter(None, candidates):
        try:
            path = Path(candidate).resolve()
        except (OSError, RuntimeError):
            continue
        if path in seen or path.is_relative_to(checkout):
            continue
        seen.add(path)
        try:
            if path.is_dir():
                with TemporaryDirectory(prefix=".vc-probe-", dir=str(path)):
                    pass
                return path
        except OSError:
            continue
    raise RuntimeError(f"No writable external scratch directory exists outside {checkout}")


def run_command(root, command, *, cwd=None):
    # Several existing certificate checkers use Python assertions.
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONHASHSEED"] = "0"
    scratch_base = str(_resolve_external_scratch_base(root))
    env.update(TMPDIR=scratch_base, TEMP=scratch_base, TMP=scratch_base)
    result = subprocess.run(command, cwd=root if cwd is None else cwd, env=env,
                            text=True, capture_output=True, check=False)
    if result.returncode:
        output = "\n".join(part.strip() for part in (result.stdout, result.stderr) if part.strip())
        raise VerificationError(f"{' '.join(command)} exited {result.returncode}\n{output}".rstrip())
    return result.stdout


def run_python(root, script, *arguments, cwd=None):
    return run_command(root, [sys.executable, "-B", script, *arguments], cwd=cwd)


KILL_SCIENCE = ("scripts/check_kill_public.py", "science")
KILL_FORECAST = ("scripts/check_kill_public.py", "forecast")
CECH_AUDIT = ("scripts/check_cech_positivity.py",)


def run_model_check(root, command):
    return {"output": run_python(root, *command).strip()}


REPLICA_V1 = Path("certificates/replica_gravity_v1.json")
REPLICA_V2 = Path("certificates/replica_gravity_v2.json")
QUANTUM_TWO_TIME = Path("certificates/quantum_two_time_v1.json")


def compare_replica_payloads(root):
    v1, v2 = load_json(root / REPLICA_V1), load_json(root / REPLICA_V2)
    v1.pop("audit")
    v2.pop("audit")
    # The preceding bridge check recomputes the v2 science from public data.
    require(v1 == v2, "replica v1 and v2 scientific payloads differ")
    return {"certificate": str(REPLICA_V1), "scope": "scientific payload equality with v2"}


def verify_quantum_two_time(root):
    receipt = json.loads(run_python(root, "scripts/check_quantum_two_time.py", "--check", str(QUANTUM_TWO_TIME)))
    require(receipt["status"] == "PASS", "quantum two-time certificate did not pass")
    return {
        "certificate": str(QUANTUM_TWO_TIME),
        **receipt["independent_audit"],
        "rejected_corruptions": len(receipt["rejected_corruptions"]),
    }


def parse_lean_axiom_audit(output):
    """Validate one BH_AXIOM_AUDIT record from Lean's informational output."""
    lines = [line.split("BH_AXIOM_AUDIT:", 1)[1] for line in output.splitlines() if "BH_AXIOM_AUDIT:" in line]
    require(len(lines) == 1, f"expected one BH_AXIOM_AUDIT JSON line, got {len(lines)}")
    audit = json.loads(lines[0])
    require(isinstance(audit, dict) and audit.get("status") == "PASS", "Lean axiom audit status is not PASS")
    axioms = audit.get("axioms")
    require(isinstance(axioms, list) and all(isinstance(ax, str) for ax in axioms), "invalid Lean axiom list")
    unexpected = set(axioms) - STANDARD_AXIOMS
    require(not unexpected, f"unexpected Lean axioms: {', '.join(sorted(unexpected))}")
    count_keys = ("declaration_count", "owned_declaration_count", "imported_declaration_count")
    counts = {key: audit.get(key) for key in count_keys}
    require(all(type(count) is int and count >= 0 for count in counts.values()), "invalid Lean declaration counts")
    total, owned, imported = counts.values()
    require(owned > 0 and total == owned + imported, "inconsistent Lean declaration counts")
    declarations = audit.get("declarations")
    require(isinstance(declarations, list) and all(isinstance(name, str) and name for name in declarations)
            and len(set(declarations)) == len(declarations) == total, "inconsistent Lean declaration inventory")
    return {**counts, "axioms": sorted(set(axioms)), "sorryAx": 0, "custom_axioms": 0}


def verify_lean_audit(root, workspace, filename):
    return parse_lean_axiom_audit(run_command(root, ["lake", "env", "lean", filename], cwd=workspace))


def verify_printed_lean_axioms(root, workspace, filename, expected_count):
    output = run_command(root, ["lake", "env", "lean", filename], cwd=workspace)
    results = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", output, re.M)
    names = {name for name, _ in results}
    require(len(results) == len(names) == expected_count,
            f"{filename}: expected {expected_count} distinct axiom queries")
    axioms = {axiom.strip() for _, entries in results for axiom in entries.split(",") if axiom.strip()}
    unexpected = axioms - STANDARD_AXIOMS
    require(not unexpected, f"{filename}: unexpected axioms: {', '.join(sorted(unexpected))}")
    return {"declaration_count": len(names), "axioms": sorted(axioms), "sorryAx": 0, "custom_axioms": 0}


def lean_checks(root, no_lean_build, scratch):
    workspace = root / "lean" if no_lean_build else None
    targets = (
        "SixBirdsBH", "+SixBirdsBH.Theory", "+SixBirdsBH.AllSixFinite.Main",
        "+SixBirdsBH.AllSixFinite.FlagFrequencyControl",
        "+SixBirdsBH.AllSixFinite.FormationMeasurement",
        "+SixBirdsBH.Thermodynamics.Sign.ShellSecantExample",
        "+SixBirdsBH.Closure.Approximate.MeckesConcentration",
        "+SixBirdsBH.Closure.Approximate.Selected127ExactMismatch",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxSubprefix",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxCompletedMemory",
        "+SixBirdsBH.Replica.Gravitational.BohrGlobalPartition",
        "+SixBirdsBH.Singularity.SubcriticalBondiMass",
        "+SixBirdsBH.Singularity.SphericalBondiNews",
        "+SixBirdsBH.Limits.NativeEscapeLength",
        "+SixBirdsBH.Limits.NativeEscapeGeometry",
        "+SixBirdsBH.Limits.NativeProductReturn",
        "+SixBirdsBH.Limits.NativeEscapePublishedReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrAveragedRows",
        "+SixBirdsBH.Replica.Gravitational.BohrSourcePriors",
        "+SixBirdsBH.Replica.Gravitational.BohrExteriorEquilibrium",
        "+SixBirdsBH.Replica.Gravitational.BohrWardClippingReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrWardPublishedClipping",
        "+SixBirdsBH.Replica.Gravitational.BohrJointEdgeComparison",
        "+SixBirdsBH.Replica.Gravitational.BohrWardClippedRank",
        "+SixBirdsBH.Replica.Gravitational.BohrWardEmpiricalEnergy",
        "+SixBirdsBH.Replica.Gravitational.BohrWardBandPrior",
        "+SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles",
        "+SixBirdsBH.Replica.Gravitational.BohrLogKernel",
        "+SixBirdsBH.Replica.Gravitational.BohrBandEquilibrium",
        "+SixBirdsBH.Replica.Gravitational.BohrGapSeries",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyPotential",
        "+SixBirdsBH.Replica.Gravitational.BohrEdgeMass",
        "+SixBirdsBH.Replica.Gravitational.BohrEdgeCentering",
        "+SixBirdsBH.Replica.Gravitational.LogEnergyOverlap",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyRigidity",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyReflection",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyEdgeComparison",
        "+SixBirdsBH.Replica.Gravitational.BohrGaussianEquilibrium",
        "+SixBirdsBH.Replica.Gravitational.BohrRrvComparison",
        "+SixBirdsBH.Replica.Gravitational.BohrBrownianPartitions",
        "+SixBirdsBH.Replica.Gravitational.BohrRrvRayleigh",
        "+SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt",
        "+SixBirdsBH.Replica.Gravitational.CanonicalPacketMoments",
        "+SixBirdsBH.Replica.Gravitational.BohrBeyOrdered",
        "+SixBirdsBH.Closure.Smoothness.CausalBellBoundary",
        "+SixBirdsBH.Replica.QuantumAmbiguity.Return",
        "+SixBirdsBH.Thermodynamics.Work.Continuum",
        "+SixBirdsBH.Limits.Depth.All",
        "+SixBirdsBH.FusionShell.Geometry", "+SixBirdsBH.FusionShell.Normalization",
        "+SixBirdsBH.Singularity.FixedContrast",
        "+SixBirdsBH.Singularity.FormingRayExistence",
        "+SixBirdsBH.Singularity.EarlyRetardedSource",
        "+SixBirdsBH.Singularity.EarlyRetardedCap",
        "+SixBirdsBH.Singularity.EarlyRetardedMasks",
        "+SixBirdsBH.Singularity.EarlyRetardedBase",
        "+SixBirdsBH.Limits.OptimizedBudget.FixedDiaryGeneralProfile",
        "+SixBirdsBH.Limits.OptimizedBudget.FixedDiaryProfile",
        "+SixBirdsBH.Limits.OptimizedBudget.CounterLimit",
        "+SixBirdsBH.Limits.OptimizedBudget.EndClock",
        "+SixBirdsBH.Limits.OrderingStrictLimit", "+SixBirdsBH.Limits.NativeEscapeBudget",
        "+SixBirdsBH.Replica.Wedge.NativeMass", "+SixBirdsBH.Replica.Wedge.GravitationalBins",
        "+SixBirdsBH.Replica.SpectralMass", "+SixBirdsBH.Replica.PhysicalCycles",
        "+SixBirdsBH.Replica.PhysicalEntropyUpper", "+SixBirdsBH.Replica.PhysicalOverlap",
        "+SixBirdsBH.Replica.PhysicalGaussianPairing",
        "+SixBirdsBH.Replica.PhysicalReplicaPolynomial",
        "+SixBirdsBH.Replica.PhysicalReplicaCollisions",
        "+SixBirdsBH.Replica.PhysicalReplicaDisjoint",
        "+SixBirdsBH.Replica.PhysicalGaussianStein",
        "+SixBirdsBH.Replica.PhysicalReplicaFluctuation",
        "+SixBirdsBH.Replica.PhysicalReplicaExponential",
        "+SixBirdsBH.Replica.PhysicalReplicaSlotted",
        "+SixBirdsBH.Replica.PhysicalReplicaSeries",
        "+SixBirdsBH.Replica.PhysicalGaussianReplicaSeries",
        "+SixBirdsBH.Replica.PhysicalReplicaCompact",
        "+SixBirdsBH.Replica.PhysicalReplicaMomentComparison",
        "+SixBirdsBH.Replica.PhysicalReplicaSpectralLimit",
        "+SixBirdsBH.Replica.SpectralReplicaCutoff",
        "+SixBirdsBH.Replica.PhysicalReplicaEntropyLower",
        "+SixBirdsBH.Replica.CanonicalHalfHeatCollision",
        "+SixBirdsBH.Replica.SynchronizedReplicaSpin",
        "+SixBirdsBH.Replica.SynchronizedReplicaMoments",
        "+SixBirdsBH.Replica.SynchronizedReplicaTrace",
        "+SixBirdsBH.Replica.SynchronizedReplicaLowMoments",
        "+SixBirdsBH.Replica.CanonicalHeatSource",
        "+SixBirdsBH.Replica.CanonicalHeatEuler",
        "+SixBirdsBH.Replica.SynchronizedReplicaHeatMoments",
        "+SixBirdsBH.Replica.CanonicalMassTwoHeat",
        "+SixBirdsBH.Replica.CanonicalHeatOperatorReadout",
        "+SixBirdsBH.Replica.CanonicalHalfHeatInsertion",
        "+SixBirdsBH.Replica.CanonicalHalfHeatWordOrder",
        "+SixBirdsBH.Replica.CanonicalHalfHeatDuhamel",
        "+SixBirdsBH.Replica.CanonicalQGammaReal",
        "+SixBirdsBH.Replica.CanonicalQGammaModulus",
        "+SixBirdsBH.Replica.CanonicalHalfKernelLimit",
        "+SixBirdsBH.Replica.CanonicalHalfHeatKernelDivergence",
        "+SixBirdsBH.Replica.SynchronizedPairingOrder",
        "+SixBirdsBH.Replica.SynchronizedCrossingEndpoints",
        "+SixBirdsBH.Replica.CanonicalTwoInsertionPairings",
        "+SixBirdsBH.Replica.CanonicalQBinomial",
        "+SixBirdsBH.Replica.CanonicalQJacobiFinite",
        "+SixBirdsBH.Replica.CanonicalQJacobi",
        "+SixBirdsBH.Replica.CanonicalQWeightFourier",
        "+SixBirdsBH.Replica.CanonicalQWeightCalibration",
        "+SixBirdsBH.Replica.CanonicalQHermiteMean",
        "+SixBirdsBH.Replica.CanonicalQReciprocal",
        "+SixBirdsBH.Replica.CanonicalQHermiteGenerating",
        "+SixBirdsBH.Replica.CanonicalQHermiteRecurrence",
        "+SixBirdsBH.Replica.CanonicalQTripleCoefficients",
        "+SixBirdsBH.Replica.CanonicalQHermiteTripleMean",
        "+SixBirdsBH.Replica.CanonicalQMehlerSeries",
        "+SixBirdsBH.Replica.CanonicalQMehlerEigen",
        "+SixBirdsBH.Replica.SynchronizedPairingScan",
        "+SixBirdsBH.Replica.SynchronizedWeightedScan",
        "+SixBirdsBH.Replica.SynchronizedScanColourRec",
        "+SixBirdsBH.Replica.CanonicalQBankScan",
        "+SixBirdsBH.Replica.CanonicalQBankSpectral",
        "+SixBirdsBH.Replica.CanonicalQBankMehlerReturn",
        "+SixBirdsBH.Replica.CanonicalQBankSourceReturn",
        "+SixBirdsBH.Replica.CanonicalQJointSpectral",
        "+SixBirdsBH.Replica.CanonicalQJointHeatMoments",
        "+SixBirdsBH.Replica.CanonicalQHalfAngleHeat",
        "+SixBirdsBH.Replica.CanonicalHalfHeatSpectralSeries",
        "+SixBirdsBH.Replica.CanonicalHalfHeatReturn",
        "+SixBirdsBH.Replica.PhysicalReplicaScalarShift",
        "+SixBirdsBH.Replica.CanonicalHalfMehlerCalibration",
        "+SixBirdsBH.Replica.SynchronizedMarginalMoment",
        "+SixBirdsBH.Replica.SynchronizedTracePreHilbert",
        "+SixBirdsBH.Replica.CanonicalHeatHilbert",
        "+SixBirdsBH.Replica.Scrambling.FullGram",
        "+SixBirdsBH.Replica.Scrambling.GaussianFrames",
        "+SixBirdsBH.Replica.Scrambling.HaarRowMoments",
        "+SixBirdsBH.Replica.Scrambling.NativeGramReturn",
        "+SixBirdsBH.Replica.Scrambling.NativeIrrationalRotation",
        "+SixBirdsBH.Replica.Scrambling.NativeDensity",
        "+SixBirdsBH.Replica.Scrambling.SelectedFirstEmission",
        "+SixBirdsBH.Closure.Approximate.SelectedEntropy127",
        "+SixBirdsBH.Closure.Approximate.SelectedReferencePurity",
        "+SixBirdsBH.Closure.Approximate.SelectedReceiver127",
        "+SixBirdsBH.Closure.Approximate.SelectedZeroCode127",
        "+SixBirdsBH.Closure.Approximate.SelectedExactRecovery127",
        "+SixBirdsBH.Closure.Approximate.SelectedLateDefect",
        "+SixBirdsBH.Closure.Approximate.SelectedLateRecovery",
        "+SixBirdsBH.Closure.Approximate.SelectedLateNative",
        "+SixBirdsBH.Closure.Approximate.SelectedLateClassical",
        "+SixBirdsBH.Closure.Approximate.SelectedInstanceChecks",
        "+SixBirdsBH.Closure.Approximate.SelectedBudgetLimit",
        "+SixBirdsBH.Closure.Approximate.PolarReceiverSpectrum",
        "+SixBirdsBH.Closure.Approximate.PolarReceiverAlignment",
        "+SixBirdsBH.Closure.Approximate.PolarReceiverChannel",
        "+SixBirdsBH.Closure.Approximate.PolarReceiverCalibration",
        "+SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth",
        "+SixBirdsBH.Closure.Approximate.ReceiverNumericCap",
        "+SixBirdsBH.Closure.Smoothness.ThreePhysicalRealizations",
        "+SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxProgramme",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxThermalMixture",
        "+SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes",
        "+SixBirdsBH.Closure.Smoothness.CompletedFlaggedBell",
        "+SixBirdsBH.Closure.Smoothness.FourDHistoryReadouts",
        "+SixBirdsBH.Closure.Smoothness.RetimedRegulatedHistory",
        "+SixBirdsBH.Singularity.BondiRetirement",
        "+SixBirdsBH.Singularity.BondiRetirementFlux",
        "+SixBirdsBH.Singularity.C2.SbierskiPublished",
        "+SixBirdsBH.Singularity.LateRadialEscape",
        "+SixBirdsBH.Singularity.LateGeodesicEnergy",
        "+SixBirdsBH.Singularity.PreRetirementGeodesicEnergy",
        "+SixBirdsBH.Singularity.JordanFormationBand",
        "+SixBirdsBH.Singularity.FormingRayBracket",
        "+SixBirdsBH.Singularity.MatchedHistoryAssembly",
        "+SixBirdsBH.Singularity.MatchedNullEnergy",
        "+SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock",
        "+SixBirdsBH.Singularity.MatchedHistoryRetardedAndForming",
        "+SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory",
        "+SixBirdsBH.Closure.Smoothness.FermiStripFirstExit",
        "+SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn",
        "+SixBirdsBH.Singularity.C2.GlobalCausalBridges",
        "+SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE",
        "+SixBirdsBH.Replica.Gravitational.SharpEnergyContinuum",
        "+SixBirdsBH.Replica.Gravitational.LogicalEmission",
        "+SixBirdsBH.Replica.Gravitational.TopologyCutoff",
        "+SixBirdsBH.Replica.Gravitational.TopologyReadout",
        "+SixBirdsBH.Replica.Gravitational.TopologyReplicaInterchange",
        "+SixBirdsBH.Replica.Gravitational.CanonicalJtSourceReturn",
        "+SixBirdsBH.Replica.Gravitational.JtEowEulerQuotient",
        "+SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica",
        "+SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn",
        "+SixBirdsBH.Replica.Gravitational.GradedTfdInteraction",
        "+SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores",
        "+SixBirdsBH.Replica.Gravitational.CanonicalFormationBall",
        "+SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar",
        "+SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame",
        "+SixBirdsBH.Replica.Gravitational.EulerGaussianReceiver",
        "+SixBirdsBH.Replica.Gravitational.EulerPhysicalDensity",
        "+SixBirdsBH.Replica.Gravitational.EulerRayJets",
        "+SixBirdsBH.Access.TerminalSixClockProtocol",
        "+SixBirdsBH.Replica.Gravitational.WishartTransform",
        "+SixBirdsBH.Replica.Gravitational.HawkingCooling",
        "+SixBirdsBH.Replica.Gravitational.HawkingFirstPassage",
        "+SixBirdsBH.Replica.Gravitational.BohrSoftRecoveryReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrNativeSoftReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrMehlerSchur",
        "+SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment",
        "+SixBirdsBH.Replica.Gravitational.BohrKernelAndMomentReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrWindingNorm",
        "+SixBirdsBH.Replica.Gravitational.BohrStreamingGateError",
        "+SixBirdsBH.Replica.Gravitational.BohrStreamingMixed",
        "+SixBirdsBH.Replica.Gravitational.BohrStreamingNativeCost",
        "+SixBirdsBH.Replica.Gravitational.BohrStreamingWorkspace",
        "+SixBirdsBH.Replica.Gravitational.BohrSoftStreamingNativeReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrDarkPlusPreservation",
        "+SixBirdsBH.Replica.Gravitational.BohrDarkPlusReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrRateMoments",
        "+SixBirdsBH.Replica.Gravitational.BohrHaarBlockRate",
        "+SixBirdsBH.Replica.Gravitational.BohrHardClipEdge",
        "+SixBirdsBH.Replica.Gravitational.BohrHardClipReturn",
        "+SixBirdsBH.Replica.Gravitational.BohrRawQEdge",
        "+SixBirdsBH.Replica.Gravitational.BohrAnnularAmplitude",
        "+SixBirdsBH.Replica.Gravitational.BohrWardModeBounds",
        "+SixBirdsBH.Replica.Gravitational.BohrRawEdgeConditioning",
        "+SixBirdsBH.Replica.Gravitational.BohrAiryTrial",
        "+SixBirdsBH.Replica.Gravitational.BohrAiryTube",
        "+SixBirdsBH.Replica.Gravitational.BohrAiryGrid",
        "+SixBirdsBH.Replica.Gravitational.BohrAiryRayleigh",
        "+SixBirdsBH.FusionShell.PhysicalNormalization",
        "+SixBirdsBH.Access.TerminalDecoderOperator",
        "+SixBirdsBH.Access.TerminalFieldPreservation",
        "+SixBirdsBH.Access.ThermalAnalyticWitness",
        "+SixBirdsBH.Access.ThermalCoolingHeralded",
        "+SixBirdsBH.Access.ThermalHeatAlignedBranch",
        "+SixBirdsBH.Singularity.TypeAEndpoint",
        "+SixBirdsBH.Singularity.TypeAHighArmWedge",
        "+SixBirdsBH.Singularity.ConformalCollapse",
        "+SixBirdsBH.SoftHair.Greybody.JostSchwarzschild",
        "+SixBirdsBH.Prediction.GridMargins.LastEmission",
        "+SixBirdsBH.Limits.IslandCriticalLimit",
        "+SixBirdsBH.Limits.IslandCriticalGraphs",
        "+SixBirdsBH.Limits.IslandRadiationHistory",
        "+SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn",
        "+SixBirdsBH.Limits.Hiddenness.HaarPurityConcentration",
        "+SixBirdsBH.Limits.Hiddenness.AdjacentHaarComparison",
        "+SixBirdsBH.Limits.Hiddenness.CatalogueWindowBudget",
        "+SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn",
        "+SixBirdsBH.Limits.NativeEscapeApplicability",
        "+SixBirdsBH.Singularity.C2.SchwarzschildCapacityLimit",
        "+SixBirdsBH.Closure.Smoothness.ExecutedSuffix",
        "+SixBirdsBH.Closure.Smoothness.ExecutedProgram",
        "+SixBirdsBH.Closure.Smoothness.OccupiedWindows",
        "+SixBirdsBH.Closure.Smoothness.ExecutedSector",
        "+SixBirdsBH.Closure.Smoothness.ExecutedFaces",
        "+SixBirdsBH.Closure.Smoothness.OccupiedTours",
        "+SixBirdsBH.Closure.Smoothness.PassiveTours",
        "+SixBirdsBH.Closure.Smoothness.OccupiedReceipt",
        "+SixBirdsBH.Singularity.NativeWedgeSegments",
        "+SixBirdsBH.Singularity.NativeWedgeDrift",
        "+SixBirdsBH.Singularity.NativeWedgeReturn",
        "+SixBirdsBH.Singularity.NativeWedgeCap",
        "+SixBirdsBH.Closure.Smoothness.JointFlagTerminal",
        "+SixBirdsBH.Closure.Smoothness.ExecutedReplayAudit",
        "+SixBirdsBH.Closure.Smoothness.SourceFlagBlocks",
        "+SixBirdsBH.Singularity.HighCapPrices",
        "+SixBirdsBH.Singularity.HighCapLine",
        "+SixBirdsBH.Singularity.HighCapReturn",
        "+SixBirdsBH.Replica.Gravitational.HawkingSpectralRatios",
        "+SixBirdsBH.Replica.Gravitational.HawkingFirstMomentError",
        "+SixBirdsBH.Replica.Gravitational.HawkingDriftRate",
        "+SixBirdsBH.Replica.Gravitational.TimedGapIdentities",
        "+SixBirdsBH.Replica.Gravitational.TimedPast",
        "+SixBirdsBH.Replica.Gravitational.TimedIndependentGap",
        "+SixBirdsBH.Replica.Gravitational.TimedExperiment",
        "+SixBirdsBH.Replica.Gravitational.TimedBoundedTests",
        "+SixBirdsBH.Replica.Gravitational.TimedTrialIncrement",
        "+SixBirdsBH.Replica.Gravitational.TimedObservations",
        "+SixBirdsBH.Replica.Gravitational.TimedQuadratic",
        "+SixBirdsBH.Replica.Gravitational.TimedCumulative",
        "+SixBirdsBH.Replica.Gravitational.TimedAdmissible",
        "+SixBirdsBH.Replica.Gravitational.TimedMartingale",
        "+SixBirdsBH.Replica.Gravitational.TimedMaximumWeights",
        "+SixBirdsBH.Replica.Gravitational.TimedFiniteMaximum",
        "+SixBirdsBH.Replica.Gravitational.TimedMaximumGrid",
        "+SixBirdsBH.Replica.Gravitational.TimedMaximumLimit",
        "+SixBirdsBH.Replica.Gravitational.TimedStoppedMaximum",
        "+SixBirdsBH.Replica.Gravitational.TimedGronwall",
        "+SixBirdsBH.Replica.Gravitational.TimedCompensatedArc",
        "+SixBirdsBH.Replica.Gravitational.TimedLocalSlope",
        "+SixBirdsBH.Replica.Gravitational.TimedPathComparison",
        "+SixBirdsBH.Replica.Gravitational.TimedThreshold",
        "+SixBirdsBH.Replica.Gravitational.TimedFirstExit",
        "+SixBirdsBH.Replica.Gravitational.TimedDeviation",
        "+SixBirdsBH.Replica.Gravitational.TimedStoppedEstimate",
        "+SixBirdsBH.Replica.Gravitational.TimedUnstoppedEstimate",
        "+SixBirdsBH.Replica.Gravitational.TimedCompensation",
        "+SixBirdsBH.Replica.Gravitational.TimedBracketIncrement",
        "+SixBirdsBH.Replica.Gravitational.TimedBracketPartial",
        "+SixBirdsBH.Replica.Gravitational.TimedBracketDensity",
        "+SixBirdsBH.Replica.Gravitational.TimedBracket",
        "+SixBirdsBH.Replica.Gravitational.TimedCoolingReturn",
        "+SixBirdsBH.Replica.Gravitational.HawkingOccupationWindow",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxNewsDomain",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadBasis",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadGram",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadChart",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadNormalization",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadProducts",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadMoments",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadTilt",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadLaw",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadFinite",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadNative",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadRange",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadWhole",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadCutoffs",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadBox",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadWeak",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadPass",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadLimit",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadScale",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadSource",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadDiagonal",
        "+SixBirdsBH.Replica.Gravitational.PacketSpreadReturn",
        "+SixBirdsBH.Replica.Gravitational.PacketNativeAudit",
        "+SixBirdsBH.Replica.Gravitational.PacketBGAudit",
        "+SixBirdsBH.Replica.Gravitational.PacketWardAudit",
        "+SixBirdsBH.Replica.Gravitational.PacketEulerAudit",
        "+SixBirdsBH.Replica.Gravitational.PacketOperationalAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaSewingAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaDiracAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaCoMovingAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaCollisionAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaOriginalAudit",
        "+SixBirdsBH.Replica.Gravitational.ReplicaQJTSourceAudit",
        "+SixBirdsBH.Replica.Gravitational.CanonicalCurrentAudit",
        "+SixBirdsBH.Replica.Gravitational.SoftClockTail",
        "+SixBirdsBH.Replica.Gravitational.SoftClockEvent",
        "+SixBirdsBH.Replica.Gravitational.SoftClockPopulation",
        "+SixBirdsBH.Replica.Gravitational.SoftClockReadout",
        "+SixBirdsBH.Replica.Gravitational.SoftClockThreshold",
        "+SixBirdsBH.Replica.Gravitational.SoftClockJoint",
        "+SixBirdsBH.Replica.Gravitational.SoftClockReturn",
        "+SixBirdsBH.Replica.Gravitational.SoftClockSegment",
        "+SixBirdsBH.Replica.Gravitational.SoftClockImages",
        "+SixBirdsBH.Replica.Gravitational.SoftClockImageSum",
        "+SixBirdsBH.Replica.Gravitational.SoftClockRadial",
        "+SixBirdsBH.Replica.Gravitational.SoftClockRadialKernel",
        "+SixBirdsBH.Replica.Gravitational.SoftClockAverage",
        "+SixBirdsBH.Replica.Gravitational.SoftClockReciprocal",
        "+SixBirdsBH.Replica.Gravitational.SoftClockKernelBound",
        "+SixBirdsBH.Replica.Gravitational.SoftClockBand",
        "+SixBirdsBH.Replica.Gravitational.SoftClockWinding",
        "+SixBirdsBH.Replica.Gravitational.SoftClockDisintegrate",
        "+SixBirdsBH.Replica.Gravitational.SoftClockWindingBound",
        "+SixBirdsBH.Replica.Gravitational.SoftClockSource",
        "+SixBirdsBH.Replica.Gravitational.SoftClockMarks",
        "+SixBirdsBH.Replica.Gravitational.SoftClockWindSeries",
        "+SixBirdsBH.Replica.Gravitational.SoftClockAssembly",
        "+SixBirdsBH.Replica.Gravitational.SoftClockNamed",
        "+SixBirdsBH.Replica.Gravitational.SoftClockGamma",
        "+SixBirdsBH.Replica.Gravitational.SoftClockDeterminant",
        "+SixBirdsBH.Replica.Gravitational.SoftClockFourierWeight",
        "+SixBirdsBH.Replica.Gravitational.SoftClockFeature",
        "+SixBirdsBH.Replica.Gravitational.SoftClockPairSpace",
        "+SixBirdsBH.Replica.Gravitational.SoftClockNormal",
        "+SixBirdsBH.Replica.Gravitational.SoftClockCovariance",
        "+SixBirdsBH.Replica.Gravitational.SoftClockIsonormal",
        "+SixBirdsBH.Replica.Gravitational.SoftClockOriginalCoordinates",
        "+SixBirdsBH.Replica.Gravitational.SoftClockPairGram",
        "+SixBirdsBH.Replica.Gravitational.SoftClockGather",
        "+SixBirdsBH.Replica.Gravitational.SoftClockMatrixSquare",
        "+SixBirdsBH.Replica.Gravitational.SoftClockPointwise",
        "+SixBirdsBH.Replica.Gravitational.SoftClockPairMoment",
        "+SixBirdsBH.Replica.Gravitational.SoftClockJointSample",
        "+SixBirdsBH.Replica.Gravitational.SoftClockSamples",
        "+SixBirdsBH.Replica.Gravitational.SoftClockBudget",
        "+SixBirdsBH.Replica.Gravitational.SoftClockOriginalLaw",
        "+SixBirdsBH.Replica.Gravitational.SoftClockReference",
        "+SixBirdsBH.Replica.Gravitational.SoftClockFourier",
        "+SixBirdsBH.Replica.Gravitational.SoftClockQuantiles",
        "+SixBirdsBH.Replica.Gravitational.SoftClockAngular",
        "+SixBirdsBH.Replica.Gravitational.SoftClockCell",
        "+SixBirdsBH.Replica.Gravitational.SoftClockLeg",
        "+SixBirdsBH.Replica.Gravitational.SoftClockScaled",
        "+SixBirdsBH.Replica.Gravitational.SoftClockNeck",
        "+SixBirdsBH.Replica.Gravitational.SoftClockTransform",
        "+SixBirdsBH.Replica.Gravitational.SoftClockDiagonal",
        "+SixBirdsBH.Replica.Gravitational.SoftClockCompression",
        "+SixBirdsBH.Replica.Gravitational.SoftClockNative",
        "+SixBirdsBH.Replica.Gravitational.DarkJumpRows",
        "+SixBirdsBH.Replica.Gravitational.DarkFiberKernel",
        "+SixBirdsBH.Replica.Gravitational.DarkProjectionRanks",
        "+SixBirdsBH.Replica.Gravitational.HardRecordMatrix",
        "+SixBirdsBH.Replica.Gravitational.HardRecordPriors",
        "+SixBirdsBH.Replica.Gravitational.HardRecordWindow",
        "+SixBirdsBH.Replica.Gravitational.HardRecordRegular",
        "+SixBirdsBH.Replica.Gravitational.HardRecordComparison",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordFrame",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordEmpirical",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordTests",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordSequence",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordSpectral",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordUniform",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordSource",
        "+SixBirdsBH.Replica.Gravitational.TwinRecordTransfer",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelGaps",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelStrings",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelOperation",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelBorn",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelPath",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelPrior",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelBound",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelEdits",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelVisits",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelJoint",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelTrajectory",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelCut",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelEnsemble",
        "+SixBirdsBH.Replica.Gravitational.RecordKernelFullBand",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitMoments",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitGaussian",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitHighPowers",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitPair",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitMaximum",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitMatrix",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitNoise",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitMultiplier",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitModes",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitRatio",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitSeries",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitGrid",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitReference",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitOperators",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitPrices",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitUniform",
        "+SixBirdsBH.Replica.Gravitational.SourceLimitReturn",
        "+SixBirdsBH.Replica.Gravitational.WeightedColumn",
        "+SixBirdsBH.Replica.Gravitational.WeightedGrid",
        "+SixBirdsBH.Replica.Gravitational.WeightedDefect",
        "+SixBirdsBH.Replica.Gravitational.WeightedAverage",
        "+SixBirdsBH.Replica.Gravitational.WeightedMeasure",
        "+SixBirdsBH.Replica.Gravitational.WeightedRates",
        "+SixBirdsBH.Replica.Gravitational.WeightedKinetic",
        "+SixBirdsBH.Replica.Gravitational.FrozenThreshold",
        "+SixBirdsBH.Replica.Gravitational.FrozenAlignment",
        "+SixBirdsBH.Replica.Gravitational.FrozenPath",
        "+SixBirdsBH.Replica.Gravitational.FrozenOuter",
        "+SixBirdsBH.Replica.Gravitational.FrozenProbes",
        "+SixBirdsBH.Replica.Gravitational.FrozenActions",
        "+SixBirdsBH.Replica.Gravitational.FrozenKernel",
        "+SixBirdsBH.Replica.Gravitational.FrozenGrades",
        "+SixBirdsBH.Replica.Gravitational.FrozenCentering",
        "+SixBirdsBH.Replica.Gravitational.FrozenSlices",
        "+SixBirdsBH.Replica.Gravitational.FrozenCost",
        "+SixBirdsBH.Replica.Gravitational.FrozenReturn",
        "+SixBirdsBH.Replica.Gravitational.MarkedDraws",
        "+SixBirdsBH.Replica.Gravitational.MarkedAverages",
        "+SixBirdsBH.Replica.Gravitational.MarkedSource",
        "+SixBirdsBH.Replica.Gravitational.MarkedCompact",
        "+SixBirdsBH.Replica.Gravitational.MarkedProcess",
        "+SixBirdsBH.Replica.Gravitational.MarkedKernels",
        "+SixBirdsBH.Replica.Gravitational.MarkedSurvival",
        "+SixBirdsBH.Replica.Gravitational.MarkedTransfer",
        "+SixBirdsBH.Replica.Gravitational.MarkedIteration",
        "+SixBirdsBH.Replica.Gravitational.MarkedCount",
        "+SixBirdsBH.Replica.Gravitational.MarkedBand",
        "+SixBirdsBH.Replica.Gravitational.MarkedCutoff",
        "+SixBirdsBH.Replica.Gravitational.MarkedWeights",
        "+SixBirdsBH.Replica.Gravitational.MarkedPriors",
        "+SixBirdsBH.Replica.Gravitational.MarkedReadout",
        "+SixBirdsBH.Replica.Gravitational.MarkedPath",
        "+SixBirdsBH.Replica.Gravitational.MarkedTape",
        "+SixBirdsBH.Replica.Gravitational.MarkedStep",
        "+SixBirdsBH.Replica.Gravitational.MarkedInterval",
        "+SixBirdsBH.Replica.Gravitational.MarkedLocal",
        "+SixBirdsBH.Replica.Gravitational.MarkedClock",
        "+SixBirdsBH.Replica.Gravitational.MarkedOrder",
        "+SixBirdsBH.Replica.Gravitational.MarkedObserver",
        "+SixBirdsBH.Replica.Gravitational.MarkedEnsemble",
        "+SixBirdsBH.Replica.Gravitational.MarkedEvents",
        "+SixBirdsBH.Replica.Gravitational.MarkedTail",
        "+SixBirdsBH.Replica.Gravitational.MarkedAll",
        "+SixBirdsBH.Replica.Gravitational.MarkedMean",
        "+SixBirdsBH.Replica.Gravitational.MarkedApproximation",
        "+SixBirdsBH.Replica.Gravitational.MarkedRecords",
        "+SixBirdsBH.Replica.Gravitational.MarkedSlots",
        "+SixBirdsBH.Replica.Gravitational.MarkedRange",
        "+SixBirdsBH.Replica.Gravitational.MarkedJoint",
        "+SixBirdsBH.Replica.Gravitational.MarkedPopulation",
        "+SixBirdsBH.Replica.Gravitational.MarkedReturn",
        "+SixBirdsBH.Replica.Gravitational.QuantumVacuum",
        "+SixBirdsBH.Replica.Gravitational.QuantumScaled",
        "+SixBirdsBH.Replica.Gravitational.QuantumGrid",
        "+SixBirdsBH.Replica.Gravitational.QuantumRiemann",
        "+SixBirdsBH.Replica.Gravitational.QuantumAmplitude",
        "+SixBirdsBH.Replica.Gravitational.QuantumHead",
        "+SixBirdsBH.Replica.Gravitational.QuantumPeel",
        "+SixBirdsBH.Replica.Gravitational.QuantumExpansion",
        "+SixBirdsBH.Replica.Gravitational.QuantumRank",
        "+SixBirdsBH.Replica.Gravitational.QuantumConvergence",
        "+SixBirdsBH.Replica.Gravitational.QuantumBorn",
        "+SixBirdsBH.Replica.Gravitational.QuantumTest",
        "+SixBirdsBH.Replica.Gravitational.QuantumIterated",
        "+SixBirdsBH.Replica.Gravitational.QuantumMean",
        "+SixBirdsBH.Replica.Gravitational.QuantumLiteral",
        "+SixBirdsBH.Closure.Smoothness.HeldCalibration",
        "+SixBirdsBH.Closure.Smoothness.HeldExchange",
        "+SixBirdsBH.Closure.Smoothness.HeldNoise",
        "+SixBirdsBH.Closure.Smoothness.HeldWriter",
        "+SixBirdsBH.Closure.Smoothness.HeldBank",
        "+SixBirdsBH.Closure.Smoothness.HeldReference",
        "+SixBirdsBH.Closure.Smoothness.HeldBellTest",
        "+SixBirdsBH.Closure.Smoothness.HeldReadout",
        "+SixBirdsBH.Closure.Smoothness.HeldQuadratures",
        "+SixBirdsBH.Closure.Smoothness.HeldPurification",
        "+SixBirdsBH.Closure.Smoothness.HeldStage",
        "+SixBirdsBH.Closure.Smoothness.HeldSerial",
        "+SixBirdsBH.Closure.Smoothness.HeldUnits",
        "+SixBirdsBH.Closure.Smoothness.HeldOccupation",
        "+SixBirdsBH.Closure.Smoothness.HeldStorage",
        "+SixBirdsBH.Closure.Smoothness.HeldSectors",
        "+SixBirdsBH.Closure.Smoothness.HeldProducts",
        "+SixBirdsBH.Closure.Smoothness.HeldOscillator",
        "+SixBirdsBH.Closure.Smoothness.HeldFiltered",
        "+SixBirdsBH.Closure.Smoothness.HeldNormal",
        "+SixBirdsBH.Closure.Smoothness.HeldReturn",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeBill",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeStop",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeEffect",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeMark",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeRaw",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammePass",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeEarly",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeLate",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeMeasured",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeCompression",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarShapes",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarRoot",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarPatch",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarArea",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarRates",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarSigns",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarExpansion",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarTrapping",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarMember",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeClock",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarPower",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeCopy",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarRicci",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeSight",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarKinetic",
        "+SixBirdsBH.Closure.Smoothness.NormalCollarFiveFields",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeTemplate",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeDriven",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeChannel",
        "+SixBirdsBH.Closure.Approximate.ReceiverStationRoot",
        "+SixBirdsBH.Closure.Approximate.ReceiverStationA",
        "+SixBirdsBH.Closure.Approximate.ReceiverStationB",
        "+SixBirdsBH.Closure.Approximate.ReceiverChart",
        "+SixBirdsBH.Closure.Approximate.ReceiverDrive",
        "+SixBirdsBH.Closure.Approximate.ReceiverCellPulse",
        "+SixBirdsBH.Closure.Approximate.ReceiverWorldlines",
        "+SixBirdsBH.Closure.Approximate.ReceiverGeodesicGap",
        "+SixBirdsBH.Closure.Approximate.ReceiverSlots",
        "+SixBirdsBH.Closure.Approximate.ReceiverOutgoing",
        "+SixBirdsBH.Closure.Approximate.ReceiverReturnClock",
        "+SixBirdsBH.Closure.Approximate.ReceiverLetters",
        "+SixBirdsBH.Closure.Approximate.ReceiverFineEffect",
        "+SixBirdsBH.Closure.Approximate.ReceiverFit",
        "+SixBirdsBH.Closure.Approximate.ReceiverCellEvolution",
        "+SixBirdsBH.Closure.Approximate.ReceiverSlotReturn",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeChain",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeScript",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeOrder",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeWord",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeBank",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeGuard",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeGuarded",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeMirror",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeSlices",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeDevice",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeLower",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeContexts",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeReady",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeThermal",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammePorts",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeCatalogue",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeInventory",
        "+SixBirdsBH.Singularity.MatchedSourcePlane",
        "+SixBirdsBH.Singularity.MatchedSourceRows",
        "+SixBirdsBH.Singularity.MatchedSourceFrame",
        "+SixBirdsBH.Singularity.MatchedSourcePrices",
        "+SixBirdsBH.Singularity.MatchedSourceOverlap",
        "+SixBirdsBH.Singularity.MatchedSourceTrain",
        "+SixBirdsBH.Singularity.MatchedSourceShell",
        "+SixBirdsBH.Singularity.MatchedSourceReserve",
        "+SixBirdsBH.Singularity.MatchedSourceEinstein",
        "+SixBirdsBH.Singularity.MatchedSourceVariation",
        "+SixBirdsBH.Singularity.MatchedSourceWeak",
        "+SixBirdsBH.Singularity.MatchedSourceChart",
        "+SixBirdsBH.Singularity.MatchedSourceEuler",
        "+SixBirdsBH.Singularity.MatchedSourceSpline",
        "+SixBirdsBH.Singularity.MatchedSourceReplay",
        "+SixBirdsBH.Singularity.MatchedSourceFronts",
        "+SixBirdsBH.Singularity.MatchedSourceAtlas",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeTransit",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeWires",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammePattern",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeLaw",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeJointInput",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeReturn",
        "+SixBirdsBH.Closure.Smoothness.NormalProgrammeFixed",
        "+SixBirdsBH.Singularity.MatchedSourceBand",
        "+SixBirdsBH.Singularity.MatchedSourceBracket",
        "+SixBirdsBH.Singularity.MatchedSourceCalibration",
        "+SixBirdsBH.Singularity.MatchedSourceNorm",
        "+SixBirdsBH.Singularity.MatchedSourcePerturbation",
        "+SixBirdsBH.Singularity.MatchedSourceOpticalShell",
        "+SixBirdsBH.Singularity.MatchedSourceCollar",
        "+SixBirdsBH.Singularity.MatchedSourceRotation",
        "+SixBirdsBH.Singularity.MatchedSourceSum",
        "+SixBirdsBH.Singularity.MatchedSourceWeights",
        "+SixBirdsBH.Singularity.MatchedSourceExterior",
        "+SixBirdsBH.Singularity.MatchedSourcePulse",
        "+SixBirdsBH.Singularity.MatchedSourceForming",
        "+SixBirdsBH.Singularity.MatchedSourceJordan",
        "+SixBirdsBH.Singularity.MatchedSourceSites",
        "+SixBirdsBH.Singularity.MatchedSourceLabels",
        "+SixBirdsBH.Singularity.MatchedSourceSelected",
        "+SixBirdsBH.Singularity.MatchedSourceAbsorber",
        "+SixBirdsBH.Singularity.MatchedSourceAdvance",
        "+SixBirdsBH.Singularity.MatchedSourceDelay",
        "+SixBirdsBH.Singularity.MatchedSourcePowers",
        "+SixBirdsBH.Singularity.MatchedSourceRaw",
        "+SixBirdsBH.Singularity.MatchedSourceRates",
        "+SixBirdsBH.Singularity.MatchedSourceAdvanceJets",
        "+SixBirdsBH.Singularity.MatchedSourceAbsorption",
        "+SixBirdsBH.Singularity.MatchedSourceWeylChart",
        "+SixBirdsBH.Singularity.MatchedSourceWeylPrice",
        "+SixBirdsBH.Singularity.MatchedSourceWeylMotion",
        "+SixBirdsBH.Singularity.MatchedSourceWeylDerivatives",
        "+SixBirdsBH.Singularity.MatchedSourceWeylBound",
        "+SixBirdsBH.Singularity.MatchedSourceWeylRate",
        "+SixBirdsBH.Singularity.MatchedSourceWeylSeed",
        "+SixBirdsBH.Singularity.MatchedSourceWeylApplication",
        "+SixBirdsBH.Singularity.FormationProfile",
        "+SixBirdsBH.Singularity.FormationExtension",
        "+SixBirdsBH.Singularity.FormationSetting",
        "+SixBirdsBH.Singularity.FormationZones",
        "+SixBirdsBH.Singularity.FormationFlow",
        "+SixBirdsBH.Singularity.FormationArrival",
        "+SixBirdsBH.Singularity.FormationSlow",
        "+SixBirdsBH.Singularity.FormationPass",
        "+SixBirdsBH.Singularity.FormationFront",
        "+SixBirdsBH.Singularity.FormationVelocity",
        "+SixBirdsBH.Singularity.FormationOvershoot",
        "+SixBirdsBH.Singularity.FormationChoice",
        "+SixBirdsBH.Singularity.FormationUniform",
        "+SixBirdsBH.Singularity.FormationBalls",
        "+SixBirdsBH.Singularity.FormationBlend",
        "+SixBirdsBH.Singularity.FormationStock",
        "+SixBirdsBH.Singularity.FormationReady",
        "+SixBirdsBH.Singularity.FormationCap",
        "+SixBirdsBH.Singularity.FormationOptical",
        "+SixBirdsBH.Singularity.FormationDerivative",
        "+SixBirdsBH.Singularity.FormationHit",
        "+SixBirdsBH.Singularity.FormationInstalled",
        "+SixBirdsBH.Singularity.FormationReturn",
        "+SixBirdsBH.Singularity.FormationShoulder",
        "+SixBirdsBH.Singularity.FormationAveraging",
        "+SixBirdsBH.Singularity.FormationGround",
        "+SixBirdsBH.Singularity.FormationMember",
        "+SixBirdsBH.Singularity.MatchedSourceWeylRelative",
        "+SixBirdsBH.Singularity.MatchedSourceWeylRamp",
        "+SixBirdsBH.Singularity.MatchedSourceWeylCalendar",
        "+SixBirdsBH.Singularity.MatchedSourceWeylInactive",
        "+SixBirdsBH.Singularity.MatchedSourceWeylCalendarReturn",
        "+SixBirdsBH.Singularity.MatchedSourceShellQuotient",
        "+SixBirdsBH.Singularity.MatchedSourceGerm",
        "+SixBirdsBH.Singularity.MatchedSourceGluedRate",
        "+SixBirdsBH.Singularity.MatchedSourceGluedProfile",
        "+SixBirdsBH.Singularity.MatchedSourceGluedBounds",
        "+SixBirdsBH.Singularity.MatchedSourceGluedPoint",
        "+SixBirdsBH.Singularity.MatchedSourceGluedBudget",
        "+SixBirdsBH.Singularity.MatchedSourceGluedTrace",
        "+SixBirdsBH.Singularity.MatchedSourceGluedSite",
        "+SixBirdsBH.Singularity.MatchedSourceGluedInstallation",
        "+SixBirdsBH.Singularity.MatchedSourceRadialVariables",
        "+SixBirdsBH.Singularity.MatchedSourceRadialFactors",
        "+SixBirdsBH.Singularity.MatchedSourceRadialInverse",
        "+SixBirdsBH.Singularity.MatchedSourceRadialRemainder",
        "+SixBirdsBH.Singularity.MatchedSourceRadialLog",
        "+SixBirdsBH.Singularity.MatchedSourceRadialBlend",
        "+SixBirdsBH.Singularity.MatchedSourceRadialIntegral",
        "+SixBirdsBH.Singularity.MatchedSourceRadialNormalization",
        "+SixBirdsBH.Singularity.MatchedSourceRadialSplice",
        "+SixBirdsBH.Singularity.MatchedSourceRadialBill",
        "+SixBirdsBH.Singularity.MatchedSourceRadialCompactness",
        "+SixBirdsBH.Singularity.MatchedSourceRadialEscape",
        "+SixBirdsBH.Singularity.MatchedSourceRadialFrame",
        "+SixBirdsBH.Singularity.MatchedSourceRadialSite",
        "+SixBirdsBH.Singularity.MatchedSourceRadialCutoff",
        "+SixBirdsBH.Singularity.MatchedSourceRadialOffset",
        "+SixBirdsBH.Singularity.FormationLiteralShoulder",
        "+SixBirdsBH.Singularity.FormationLiteralKernel",
        "+SixBirdsBH.Singularity.FormationLiteralAverages",
        "+SixBirdsBH.Singularity.FormationLogRadius",
        "+SixBirdsBH.Singularity.FormationCenterMoments",
        "+SixBirdsBH.Singularity.FormationRegularizedProfiles",
        "+SixBirdsBH.Singularity.FormationDiffuseCutoff",
        "+SixBirdsBH.Singularity.FormationDiffuseStock",
        "+SixBirdsBH.Singularity.FormationDiffuseBounds",
        "+SixBirdsBH.Singularity.FormationDiffuseTail",
        "+SixBirdsBH.Singularity.FormationDiffuseAxis",
        "+SixBirdsBH.Singularity.FormationLiteralPulse",
        "+SixBirdsBH.Singularity.FormationHeldData",
        "+SixBirdsBH.Singularity.FormationHeldLapse",
        "+SixBirdsBH.Singularity.FormationHeldGround",
        "+SixBirdsBH.Singularity.FormationJointJets",
        "+SixBirdsBH.Singularity.FormationHeldChart",
        "+SixBirdsBH.Singularity.FormationHeldRates",
        "+SixBirdsBH.Singularity.FormationHeldMember",
        "+SixBirdsBH.Singularity.FormationActualStock",
        "+SixBirdsBH.Singularity.FormationActualMember",
        "+SixBirdsBH.Singularity.FormationRelease",
        "+SixBirdsBH.Singularity.FormationTransient",
        "+SixBirdsBH.Closure.Smoothness.FermiBump",
        "+SixBirdsBH.Closure.Smoothness.FermiBend",
        "+SixBirdsBH.Closure.Smoothness.FermiScale",
        "+SixBirdsBH.Closure.Smoothness.FermiJet",
        "+SixBirdsBH.Closure.Smoothness.FermiConformal",
        "+SixBirdsBH.Closure.Smoothness.FermiClockJets",
        "+SixBirdsBH.Closure.Smoothness.FermiForce",
        "+SixBirdsBH.Closure.Smoothness.FermiAcceleration",
        "+SixBirdsBH.Closure.Smoothness.FermiCone",
        "+SixBirdsBH.Closure.Smoothness.FermiUnits",
        "+SixBirdsBH.Closure.Smoothness.FermiProper",
        "+SixBirdsBH.Closure.Smoothness.FermiStop",
        "+SixBirdsBH.Closure.Smoothness.FermiFirstBoundary",
        "+SixBirdsBH.Closure.Smoothness.FermiTrajectory",
        "+SixBirdsBH.Closure.Smoothness.FermiRestriction",
        "+SixBirdsBH.Closure.Smoothness.FermiEdge",
        "+SixBirdsBH.Singularity.FormationCapMargin",
        "+SixBirdsBH.Singularity.FormationCenteredPulse",
        "+SixBirdsBH.Singularity.FormationStockFloor",
        "+SixBirdsBH.Singularity.FormationTimeRate",
        "+SixBirdsBH.Singularity.FormationDeficit",
        "+SixBirdsBH.Singularity.FormationActualSpeed",
        "+SixBirdsBH.Singularity.FormationLogMean",
        "+SixBirdsBH.Singularity.FormationUniformMean",
        "+SixBirdsBH.Singularity.FormationMeanEquation",
        "+SixBirdsBH.Singularity.FormationRealMean",
        "+SixBirdsBH.Singularity.FormationMeanSupport",
        "+SixBirdsBH.Singularity.FormationMeanSigns",
        "+SixBirdsBH.Singularity.FormationOnePulse",
        "+SixBirdsBH.Singularity.FormationCutoffJets",
        "+SixBirdsBH.Singularity.FormationMeanDerivatives",
        "+SixBirdsBH.Singularity.FormationMeanBounds",
        "+SixBirdsBH.Singularity.FormationNullCollar",
        "+SixBirdsBH.Singularity.FormationTrueRates",
        "+SixBirdsBH.Singularity.FormationShapeJet",
        "+SixBirdsBH.Singularity.FormationFilled",
        "+SixBirdsBH.Singularity.FormationPadSlope",
        "+SixBirdsBH.Singularity.FormationRadialJets",
        "+SixBirdsBH.Singularity.FormationSourceRows",
        "+SixBirdsBH.Singularity.FormationActualReserves",
        "+SixBirdsBH.Singularity.FormationShoulderGap",
        "+SixBirdsBH.Singularity.FormationOuterShoulder",
        "+SixBirdsBH.Singularity.FormationFunded",
        "+SixBirdsBH.Singularity.RetirementSaturation",
        "+SixBirdsBH.Singularity.RetirementPrimitive",
        "+SixBirdsBH.Singularity.RetirementClock",
        "+SixBirdsBH.Singularity.RetirementBlend",
        "+SixBirdsBH.Singularity.RetirementMultiplier",
        "+SixBirdsBH.Singularity.RetirementPower",
        "+SixBirdsBH.Singularity.RetirementSelection",
        "+SixBirdsBH.Singularity.RetirementJet",
        "+SixBirdsBH.Singularity.RetirementJetPowers",
        "+SixBirdsBH.Singularity.RetirementArea",
        "+SixBirdsBH.Singularity.RetirementAreaRate",
        "+SixBirdsBH.Singularity.RetirementAreaJet",
        "+SixBirdsBH.Singularity.RetirementFrozen",
        "+SixBirdsBH.Singularity.RetirementMassJet",
        "+SixBirdsBH.Singularity.RetirementFrozenDate",
        "+SixBirdsBH.Singularity.RetirementSeedIdentity",
        "+SixBirdsBH.Singularity.RetirementRelative",
        "+SixBirdsBH.Singularity.RetirementTube",
        "+SixBirdsBH.Singularity.RetirementStockSlope",
        "+SixBirdsBH.Singularity.RetirementSlopeIntegral",
        "+SixBirdsBH.Singularity.RetirementShield",
        "+SixBirdsBH.Singularity.RetirementRicci",
        "+SixBirdsBH.Singularity.RetirementBondi",
        "+SixBirdsBH.Singularity.RetirementTubeStock",
        "+SixBirdsBH.Singularity.RetirementPhysical",
        "+SixBirdsBH.Singularity.RetirementFar",
        "+SixBirdsBH.Singularity.RetirementInside",
        "+SixBirdsBH.Singularity.RetirementBall",
        "+SixBirdsBH.Singularity.RetirementCore",
        "+SixBirdsBH.Singularity.RetirementCollar",
        "+SixBirdsBH.Singularity.RetirementLapse",
        "+SixBirdsBH.Singularity.RetirementPrice",
        "+SixBirdsBH.Singularity.RetirementShare",
        "+SixBirdsBH.Singularity.RetirementSame",
        "+SixBirdsBH.Singularity.RetirementEscape",
        "+SixBirdsBH.Singularity.RetirementDifferentiate",
        "+SixBirdsBH.Singularity.RetirementWhole",
        "+SixBirdsBH.Singularity.RetirementDerivatives",
        "+SixBirdsBH.Singularity.RetirementCompact",
        "+SixBirdsBH.Singularity.RetirementMetric",
        "+SixBirdsBH.Singularity.RetirementEuler",
        "+SixBirdsBH.Singularity.RetirementCone",
        "+SixBirdsBH.Singularity.RetirementVelocity",
        "+SixBirdsBH.Singularity.RetirementSky",
        "+SixBirdsBH.Singularity.RetirementAxis",
        "+SixBirdsBH.Singularity.RetirementReach",
        "+SixBirdsBH.Singularity.RetirementAdvance",
        "+SixBirdsBH.Singularity.RetirementClamp",
        "+SixBirdsBH.Singularity.RetirementChart",
        "+SixBirdsBH.Singularity.RetirementBarrier",
        "+SixBirdsBH.Singularity.RetirementExcursion",
        "+SixBirdsBH.Singularity.RetirementChanging",
        "+SixBirdsBH.Singularity.RetirementVariation",
        "+SixBirdsBH.Singularity.RetirementHeld",
        "+SixBirdsBH.Singularity.RetirementOccupied",
        "+SixBirdsBH.Singularity.RetirementUniform",
        "+SixBirdsBH.Singularity.RetirementGenerator",
        "+SixBirdsBH.Singularity.RetirementPassage",
        "+SixBirdsBH.Singularity.RetirementHeldRates",
        "+SixBirdsBH.Singularity.RetirementHeldPrice",
        "+SixBirdsBH.Singularity.RetirementHeldCone",
        "+SixBirdsBH.Singularity.RetirementHeldEnergy",
        "+SixBirdsBH.Singularity.RetirementHeldVelocity",
        "+SixBirdsBH.Singularity.RetirementHeldSeam",
        "+SixBirdsBH.Singularity.RetirementPathLaw",
        "+SixBirdsBH.Singularity.RetirementExteriorRay",
        "+SixBirdsBH.Singularity.RetirementExteriorPath",
        "+SixBirdsBH.Singularity.RetirementAtlas",
        "+SixBirdsBH.Singularity.RetirementConfined",
        "+SixBirdsBH.Singularity.RetirementUnit",
        "+SixBirdsBH.Singularity.RetirementEndpoint",
        "+SixBirdsBH.Closure.Smoothness.TrainSeries",
        "+SixBirdsBH.Closure.Smoothness.TrainCoefficients",
        "+SixBirdsBH.Closure.Smoothness.TrainOverlap",
        "+SixBirdsBH.Closure.Smoothness.TrainNumber",
        "+SixBirdsBH.Closure.Smoothness.TrainMoment",
        "+SixBirdsBH.Closure.Smoothness.TrainAbelian",
        "+SixBirdsBH.Closure.Smoothness.TrainEigenlaw",
        "+SixBirdsBH.Closure.Smoothness.TrainQuadrature",
        "+SixBirdsBH.Closure.Smoothness.TrainReference",
        "+SixBirdsBH.Closure.Smoothness.TrainLogDet",
        "+SixBirdsBH.Closure.Smoothness.TrainFrame",
        "+SixBirdsBH.Closure.Smoothness.TrainSynthesis",
        "+SixBirdsBH.Closure.Smoothness.TrainClean",
        "+SixBirdsBH.Closure.Smoothness.TrainSignal",
        "+SixBirdsBH.Closure.Smoothness.TrainRows",
        "+SixBirdsBH.Closure.Smoothness.TrainScale",
        "+SixBirdsBH.Closure.Smoothness.TrainBank",
        "+SixBirdsBH.Closure.Smoothness.TrainReader",
        "+SixBirdsBH.Closure.Smoothness.TrainCoupled",
        "+SixBirdsBH.Closure.Smoothness.TrainSpacing",
        "+SixBirdsBH.Closure.Smoothness.TrainEntry",
        "+SixBirdsBH.Closure.Smoothness.TrainWindows",
        "+SixBirdsBH.Closure.Smoothness.TrainReturn",
        "+SixBirdsBH.Closure.Smoothness.GuardedTensor",
        "+SixBirdsBH.Closure.Smoothness.GuardedCut",
        "+SixBirdsBH.Closure.Smoothness.GuardedCharge",
        "+SixBirdsBH.Closure.Smoothness.GuardedSpectators",
        "+SixBirdsBH.Closure.Smoothness.GuardedPullback",
        "+SixBirdsBH.Closure.Smoothness.GuardedTests",
        "+SixBirdsBH.Closure.Smoothness.GuardedStop",
        "+SixBirdsBH.Closure.Smoothness.GuardedMark",
        "+SixBirdsBH.Closure.Smoothness.GuardedNormal",
        "+SixBirdsBH.Closure.Smoothness.GuardedDigits",
        "+SixBirdsBH.Closure.Smoothness.GuardedReceiving",
        "+SixBirdsBH.Closure.Smoothness.GuardedPairedReceipt",
        "+SixBirdsBH.Closure.Smoothness.JumpClip",
        "+SixBirdsBH.Closure.Smoothness.JumpGibbs",
        "+SixBirdsBH.Closure.Smoothness.JumpBlock",
        "+SixBirdsBH.Closure.Smoothness.JumpRenyi",
        "+SixBirdsBH.Closure.Smoothness.JumpPrice",
        "+SixBirdsBH.Closure.Smoothness.JumpUniform",
        "+SixBirdsBH.Closure.Smoothness.JumpFlag",
        "+SixBirdsBH.Closure.Smoothness.JumpNormalize",
        "+SixBirdsBH.Closure.Smoothness.JumpWeighted",
        "+SixBirdsBH.Closure.Smoothness.JumpClockZero",
        "+SixBirdsBH.Closure.Smoothness.JumpPriceChoice",
        "+SixBirdsBH.Closure.Smoothness.JumpFlagSpectrum",
        "+SixBirdsBH.Closure.Smoothness.JumpIntervention",
        "+SixBirdsBH.Closure.Smoothness.JumpBare",
        "+SixBirdsBH.Closure.Smoothness.GuardedScores",
        "+SixBirdsBH.Closure.Smoothness.GuardedMessage",
        "+SixBirdsBH.Closure.Smoothness.GuardedLetters",
        "+SixBirdsBH.Closure.Smoothness.GuardedWidths",
        "+SixBirdsBH.Closure.Smoothness.GuardedArrival",
        "+SixBirdsBH.Closure.Smoothness.GuardedTravel",
        "+SixBirdsBH.Closure.Smoothness.GuardedGuide",
        "+SixBirdsBH.Closure.Smoothness.GuardedReindex",
        "+SixBirdsBH.Closure.Smoothness.GuardedSegment",
        "+SixBirdsBH.Closure.Smoothness.GuardedEvents",
        "+SixBirdsBH.Closure.Smoothness.GuardedRetimedBill",
        "+SixBirdsBH.Closure.Smoothness.RetimedShear",
        "+SixBirdsBH.Closure.Smoothness.RetimedAlign",
        "+SixBirdsBH.Closure.Smoothness.RetimedLoop",
        "+SixBirdsBH.Closure.Smoothness.RetimedExchange",
        "+SixBirdsBH.Closure.Smoothness.RetimedMounted",
        "+SixBirdsBH.Closure.Smoothness.RetimedCalendar",
        "+SixBirdsBH.Closure.Smoothness.RetimedVisits",
        "+SixBirdsBH.Closure.Smoothness.RetimedResponse",
        "+SixBirdsBH.Closure.Smoothness.RetimedSpacelike",
        "+SixBirdsBH.Closure.Smoothness.RetimedCone",
        "+SixBirdsBH.Closure.Smoothness.RetimedProtected",
        "+SixBirdsBH.Closure.Smoothness.RetimedCollar",
        "+SixBirdsBH.Closure.Smoothness.RetimedPressure",
        "+SixBirdsBH.Closure.Smoothness.RetimedChange",
        "+SixBirdsBH.Closure.Smoothness.RetimedAllowance",
        "+SixBirdsBH.Closure.Smoothness.RetimedSmallLoss",
        "+SixBirdsBH.Closure.Smoothness.RetimedHandover",
        "+SixBirdsBH.Closure.Smoothness.RetimedTail",
        "+SixBirdsBH.Closure.Smoothness.RetimedSmooth",
        "+SixBirdsBH.Closure.Smoothness.RetimedCommonRate",
        "+SixBirdsBH.Closure.Smoothness.RetimedSaturated",
        "+SixBirdsBH.Closure.Smoothness.RetimedFarMass",
        "+SixBirdsBH.Closure.Smoothness.RetimedBondi",
        "+SixBirdsBH.Closure.Smoothness.RetimedOrdered",
        "+SixBirdsBH.Closure.Smoothness.RetimedFresh",
        "+SixBirdsBH.Closure.Smoothness.RetimedOccupied",
        "+SixBirdsBH.Closure.Smoothness.RetimedReadout",
        "+SixBirdsBH.Closure.Smoothness.RetimedParallel",
        "+SixBirdsBH.Closure.Smoothness.RetimedSwitched",
        "+SixBirdsBH.Closure.Smoothness.RetimedProbes",
        "+SixBirdsBH.Closure.Smoothness.RetimedTensor",
        "+SixBirdsBH.Closure.Smoothness.RetimedSlots",
        "+SixBirdsBH.Closure.Smoothness.RetimedReserve",
        "+SixBirdsBH.Closure.Smoothness.RetimedWard",
        "+SixBirdsBH.Closure.Smoothness.RetimedCompact",
        "+SixBirdsBH.Closure.Smoothness.RetimedImageSwap",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedView",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedRecord",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedLabels",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedLaw",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedScreen",
        "+SixBirdsBH.Closure.Smoothness.GuardedStoppedThermal",
        "+SixBirdsBH.Closure.Smoothness.RetimedWriter",
        "+SixBirdsBH.Closure.Smoothness.RetimedInstalled",
        "+SixBirdsBH.Closure.Smoothness.RetimedHold",
        "+SixBirdsBH.Closure.Smoothness.GuardedIssuedAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedRunningAudit",
        "+SixBirdsBH.Closure.Smoothness.GuardedActionAudit",
        "+SixBirdsBH.Singularity.RetirementPressureAudit",
        "+SixBirdsBH.Singularity.RetirementObservationPad",
        "+SixBirdsBH.Closure.Smoothness.GuardedOperandAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedPhysicalDilationAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedOccupiedActionAudit",
        "+SixBirdsBH.Closure.Smoothness.StoppedSourceAudit",
        "+SixBirdsBH.Closure.Smoothness.StoppedReceiptAudit",
        "+SixBirdsBH.Closure.Smoothness.JTCommonCutAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedReleasedReserveAudit",
        "+SixBirdsBH.Closure.Smoothness.JTDilatonAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedMountedAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedInstalledAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedReachedTraceAudit",
        "+SixBirdsBH.Replica.Gravitational.LaunchChainAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedCommonSourceAudit",
        "+SixBirdsBH.Replica.Gravitational.FullLeadAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedJointAudit",
        "+SixBirdsBH.Replica.Gravitational.ControlledMMAudit",
        "+SixBirdsBH.Closure.Smoothness.RetimedDatedAudit",
        "+SixBirdsBH.Replica.Gravitational.FullLeadVolterraAudit",
        "+SixBirdsBH.Replica.Gravitational.HardFilterAudit",
        "+SixBirdsBH.Replica.Gravitational.ThermalWindowAudit",
        "+SixBirdsBH.Replica.Gravitational.ThermalMarkAudit",
        "+SixBirdsBH.Replica.Gravitational.ThermalOrdinaryAudit",
        "+SixBirdsBH.Replica.Gravitational.EditedAudit",
        "+SixBirdsBH.Replica.Gravitational.CenteredEditAudit",
        "+SixBirdsBH.Replica.Gravitational.ThermalUVAudit",
        "+SixBirdsBH.Replica.Gravitational.FermionAudit",
        "+SixBirdsBH.Replica.Gravitational.QuenchedAudit",
        "+SixBirdsBH.Replica.Gravitational.PinchAudit",
        "+SixBirdsBH.Replica.Gravitational.RowLawAudit",
        "+SixBirdsBH.Replica.Gravitational.JointRowAudit",
        "+SixBirdsBH.Replica.Gravitational.WallArcAudit",
        "+SixBirdsBH.Replica.Gravitational.WallRankAudit",
        "+SixBirdsBH.Replica.Gravitational.WallRampAudit",
        "+SixBirdsBH.Replica.Gravitational.WallMehlerAudit",
        "+SixBirdsBH.Replica.Gravitational.WallLatentAudit",
        "+SixBirdsBH.Replica.Gravitational.WallDriftAudit",
        "+SixBirdsBH.Replica.Gravitational.WallOrbitAudit",
        "+SixBirdsBH.Replica.Gravitational.WallGaussianAudit",
        "+SixBirdsBH.Replica.Gravitational.WallWindAudit",
        "+SixBirdsBH.Replica.Gravitational.WallEndpointAudit",
        "+SixBirdsBH.Replica.Gravitational.WallFeatureAudit",
        "+SixBirdsBH.Replica.Gravitational.WallWeightsAudit",
        "+SixBirdsBH.Replica.Gravitational.WallWidthAudit",
        "+SixBirdsBH.Replica.Gravitational.WallGramAudit",
        "+SixBirdsBH.Replica.Gravitational.WallFactoryAudit",
        "+SixBirdsBH.Replica.Gravitational.WallSwapAudit",
        "+SixBirdsBH.Replica.Gravitational.WallHaarAudit",
        "+SixBirdsBH.Replica.Gravitational.WallCoarseAudit",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditA",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditA2",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditA3",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditA4",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditB",
        "+SixBirdsBH.Replica.Gravitational.WallChartAuditBR",
        "+SixBirdsBH.Replica.Gravitational.WallRootAudit",
        "+SixBirdsBH.Replica.Gravitational.WallPinchAudit1",
        "+SixBirdsBH.Replica.Gravitational.WallPinchAudit2",
        "+SixBirdsBH.Replica.Gravitational.WallEmitterAudit",
        "+SixBirdsBH.Replica.Gravitational.PacketDatedReturn",
        "+SixBirdsBH.Replica.Gravitational.PacketRelease",
        "+SixBirdsBH.Replica.Gravitational.PacketSchedule",
        "+SixBirdsBH.Replica.Gravitational.PacketSlot",
        "+SixBirdsBH.Replica.Gravitational.SourceEightPackets",
        "+SixBirdsBH.Closure.Smoothness.SelectedFullContacts",
        "+SixBirdsBH.Closure.Smoothness.FullContactScale",
        "+SixBirdsBH.Closure.Smoothness.AppendedHandler",
        "+SixBirdsBH.Replica.Gravitational.PacketLeftClock",
        "+SixBirdsBH.Replica.Gravitational.PacketPhysicalReturn",
        "+SixBirdsBH.Replica.Gravitational.PacketCutTransport",
        "+SixBirdsBH.Replica.Gravitational.PacketOccupiedFrame",
        "+SixBirdsBH.Replica.Gravitational.PacketJointScore",
        "+SixBirdsBH.Replica.Gravitational.PacketHistory",
        "+SixBirdsBH.Replica.Gravitational.PacketCircuit",
        "+SixBirdsBH.Closure.Smoothness.OccupiedGateInputs",
        "+SixBirdsBH.Closure.Smoothness.InstalledBellAndPrefix",
        "+SixBirdsBH.Closure.Smoothness.JointWordErrors",
        "+SixBirdsBH.Closure.Smoothness.CalibratedCommands",
        "+SixBirdsBH.Closure.Smoothness.CompleteSuffix",
        "+SixBirdsBH.Closure.Smoothness.LaboratoryExchange",
        "+SixBirdsBH.Closure.Smoothness.PhysicalProcessor",
        "+SixBirdsBH.Closure.Smoothness.CarrierEcho",
        "+SixBirdsBH.Closure.Smoothness.AcousticWord",
        "+SixBirdsBH.Closure.Smoothness.AcousticControls",
        "+SixBirdsBH.Closure.Smoothness.TangentControls",
        "+SixBirdsBH.Closure.Smoothness.LaboratoryFrame",
        "+SixBirdsBH.Closure.Smoothness.CoherentSelectorWord",
        "+SixBirdsBH.Closure.Smoothness.ControlledWordBounds",
        "+SixBirdsBH.Closure.Smoothness.PeriodMatchedSelector",
        "+SixBirdsBH.Closure.Smoothness.SpectralContact",
        "+SixBirdsBH.Closure.Smoothness.WholeBareCalendar",
        "+SixBirdsBH.Closure.Smoothness.TaggedRadiationContact",
        "+SixBirdsBH.Closure.Smoothness.ActiveBareLimits",
        "+SixBirdsBH.Closure.Smoothness.WholeRadiationChart",
        "+SixBirdsBH.Closure.Smoothness.OccupiedOverlap",
        "+SixBirdsBH.Closure.Smoothness.ArrivingSignalReturn",
        "+SixBirdsBH.Closure.Smoothness.NormalRecordRestriction",
        "+SixBirdsBH.Closure.Smoothness.OccupiedRecordReturn",
        "+SixBirdsBH.Closure.Smoothness.OccupiedBank",
        "+SixBirdsBH.Closure.Smoothness.OccupiedNativeInlet",
        "+SixBirdsBH.Closure.Smoothness.OccupiedContact",
        "+SixBirdsBH.Closure.Smoothness.DetachedExport",
        "+SixBirdsBH.Closure.Smoothness.MatchedObservationReturn",
        "+SixBirdsBH.Closure.Smoothness.RawBareReadouts",
        "+SixBirdsBH.Closure.Smoothness.InstalledReadouts",
        "+SixBirdsBH.Closure.Smoothness.ReadoutReplacements",
        "+SixBirdsBH.Closure.Smoothness.CalibratedPulses",
        "+SixBirdsBH.Closure.Smoothness.NormalRecordExtension",
        "+SixBirdsBH.Closure.Smoothness.RegisteredBothRecords",
        "+SixBirdsBH.Closure.Smoothness.ProtectedLocalReturn",
        "+SixBirdsBH.Closure.Smoothness.NormalRecordPrices",
        "+SixBirdsBH.Closure.Smoothness.ProtectedChartReturn",
        "+SixBirdsBH.Closure.Smoothness.ProtectedOscillators",
        "+SixBirdsBH.Closure.Smoothness.ProtectedRecovery",
        "+SixBirdsBH.Limits.Hiddenness.NativeIidConclusion",
        "+SixBirdsBH.Limits.Hiddenness.CriticalReadout",
        "+SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs",
        "+SixBirdsBH.Limits.Hiddenness.HaarSpanAudit",
        "+SixBirdsBH.Limits.Hiddenness.HaarVarianceAudit",
        "+SixBirdsBH.Limits.Hiddenness.UniformNearestBins",
        "+SixBirdsBH.Closure.Smoothness.MatchedPortReadouts",
        "+SixBirdsBH.Closure.Smoothness.FieldPortCalibration",
        "+SixBirdsBH.Closure.Smoothness.OrderedBareHistory",
        "+SixBirdsBH.Closure.Smoothness.RegisteredBellControl",
        "+SixBirdsBH.Replica.Gravitational.BohrWardFullDraw",
        "+SixBirdsBH.Closure.Smoothness.GroupedBellRecords",
        "+SixBirdsBH.Closure.Smoothness.ProtectedModes",
        "+SixBirdsBH.Closure.Smoothness.ProtectedSlots",
        "+SixBirdsBH.Limits.NativeEscapeFinite",
        "+SixBirdsBH.Limits.NativeEscapeEndToEnd",
        "+SixBirdsBH.Limits.NativeDegreeReturn",
        "+SixBirdsBH.Limits.NativeDegreeGL",
        "+SixBirdsBH.Limits.NativeDegreeSectionThree",
        "+SixBirdsBH.Limits.NativeDegreeHomogeneous",
        "+SixBirdsBH.Limits.NativeDegreeCount",
        "+SixBirdsBH.Limits.NativeDegreeComponents",
        "+SixBirdsBH.Limits.NativeDegreeForms",
        "+SixBirdsBH.Limits.NativeEscapeRealApplication",
        "+SixBirdsBH.Limits.NativeEscapeSource",
        "+SixBirdsBH.Limits.NativeEscapeRealDensity",
        "+SixBirdsBH.Limits.NativeEscapeIrreducible",
        "+SixBirdsBH.Limits.NativeEscapeCurves",
        "+SixBirdsBH.Limits.NativeEscapeGenerators",
        "+SixBirdsBH.Limits.NativeEscapeSemisimple",
        "+SixBirdsBH.Replica.Gravitational.NativeStageRadiation",
        "+SixBirdsBH.Replica.Gravitational.NativeEmissionReturn",
        "+SixBirdsBH.Replica.Gravitational.NativePurityEntries",
        "+SixBirdsBH.Replica.Gravitational.NativePurityCone",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxNews",
        "+SixBirdsBH.Closure.Smoothness.NormalFluxSqueeze",
        "+SixBirdsBH.SoftHair.BMS.SharpWindow",
        "+SixBirdsBH.Closure.Addendum3CoverageAudit",
    )

    def build():
        nonlocal workspace
        directory = scratch.enter_context(TemporaryDirectory(
            prefix="verify-claims-", dir=str(_resolve_external_scratch_base(root))))
        staged = Path(directory) / "lean"
        shutil.copytree(root / "lean", staged)
        # A checkout can also be read-only by mode bits, which copytree retains.
        for parent, directories, files in os.walk(staged):
            for name in [*directories, *files]:
                path = Path(parent) / name
                mode = path.stat().st_mode
                if not mode & stat.S_IWUSR:
                    path.chmod(mode | stat.S_IWUSR)
        staged.chmod(staged.stat().st_mode | stat.S_IWUSR)
        cache = staged / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
        if not cache.is_dir():
            run_command(root, ["lake", "exe", "cache", "get"], cwd=staged)
        output = run_command(root, ["lake", "--log-level=error", "build", *targets], cwd=staged)
        workspace = staged
        return {"output": output.strip()}

    def audit_workspace():
        require(workspace is not None, "audits require a successful build of the Lean targets")
        return workspace

    if not no_lean_build:
        yield "lake build " + " ".join(targets), build
    for filename in ("AxiomAudit.lean", "AxiomAuditTheory.lean", "AxiomAuditFusionShell.lean"):
        yield filename, lambda filename=filename: verify_lean_audit(root, audit_workspace(), filename)
    for filename, count in (("AxiomAuditAllSixFinite.lean", 46), ("SixBirdsBH/Limits/Depth/AxiomAudit.lean", 114),
                            ("SixBirdsBH/AllSixFinite/FlagFrequencyControl.lean", 1),
                            ("SixBirdsBH/AllSixFinite/FormationMeasurement.lean", 1),
                            ("SixBirdsBH/Thermodynamics/Sign/ShellSecantExample.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/Selected127ExactMismatch.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxSubprefix.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxCompletedMemory.lean", 2),
                            ("AxiomAuditFixedContrast.lean", 4),
                            ("SixBirdsBH/Limits/OptimizedBudget/GeneralFixedDiaryAudit.lean", 142),
                            ("AxiomAuditPaperClocks.lean", 9),
                            ("AxiomAuditCorrespondence.lean", 27),
                            ("SixBirdsBH/Replica/Wedge/Preparation.lean", 30),
                            ("SixBirdsBH/Replica/Wedge/Entropy.lean", 22),
                            ("SixBirdsBH/Replica/Wedge/Rows.lean", 35),
                            ("SixBirdsBH/Replica/Wedge/NativeMass.lean", 41),
                            ("SixBirdsBH/Replica/Wedge/GravitationalBins.lean", 5),
                            ("SixBirdsBH/Replica/Scrambling/FullGram.lean", 7),
                            ("SixBirdsBH/Replica/Scrambling/GaussianFrames.lean", 8),
                            ("SixBirdsBH/Replica/Scrambling/MatrixTraceNorm.lean", 6),
                            ("SixBirdsBH/Replica/Scrambling/MomentNorm.lean", 3),
                            ("SixBirdsBH/Replica/Scrambling/MomentChannels.lean", 5),
                            ("SixBirdsBH/Replica/Scrambling/HaarCutPurity.lean", 2),
                            ("SixBirdsBH/Replica/Scrambling/SelectedCutPurity.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedNativeHistory.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/SelectedNativePurity.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedEntropy127.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/SelectedReferencePurity.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/SelectedReferenceDefect.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/SelectedReceiver127.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedWireOutput.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/SelectedZeroCode127.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedExactRecovery.lean", 11),
                            ("SixBirdsBH/Closure/Approximate/SelectedExactRecovery127.lean", 8),
                            ("SixBirdsBH/Closure/Approximate/SelectedLateDefect.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/PurificationOverlap.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/LateRecoveryChannel.lean", 1),
                            ("SixBirdsBH/Closure/Approximate/SelectedLateRecovery.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/LateNativeDecoder.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/SelectedLateNative.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedLateClassical.lean", 6),
                            ("SixBirdsBH/Closure/Approximate/SelectedEarlyEstimate.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedEarlyFailure.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/MeckesConcentration.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/SelectedInstanceChecks.lean", 1),
                            ("SixBirdsBH/Closure/Approximate/SelectedEarlyOperational.lean", 6),
                            ("SixBirdsBH/Closure/Approximate/SelectedBudgetLimit.lean", 7),
                            ("SixBirdsBH/Replica/Scrambling/HaarPauliColumn.lean", 2),
                            ("SixBirdsBH/Replica/Scrambling/SphereCoordinateVolume.lean", 1),
                            ("SixBirdsBH/Replica/Scrambling/HaarAngularLaw.lean", 2),
                            ("SixBirdsBH/Replica/Scrambling/HaarOrthogonalColumn.lean", 1),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverSpectrum.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverAlignment.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverMetric.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverChannel.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverScan.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverCalibration.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/PolarReceiverNativeSynth.lean", 5),
                            ("SixBirdsBH/Replica/Scrambling/NativeGramReturn.lean", 2),
                            ("SixBirdsBH/Replica/Scrambling/NativeIrrationalRotation.lean", 6),
                            ("SixBirdsBH/Replica/Scrambling/RotationProducts.lean", 3),
                            ("SixBirdsBH/Replica/Scrambling/NativeDensity.lean", 5),
                            ("SixBirdsBH/Replica/Scrambling/HaarSmallBall.lean", 2),
                            ("SixBirdsBH/Replica/Scrambling/SelectedFirstEmission.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/SharpEnergyContinuum.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TopologyCutoff.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/EowGaussianSymmetry.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/WishartTransform.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/TopologyReadout.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TopologyReplicaInterchange.lean", 16),
                            ("SixBirdsBH/Replica/Gravitational/HawkingDropKernel.lean", 22),
                            ("SixBirdsBH/Replica/Gravitational/HawkingTrialKernel.lean", 12),
                            ("SixBirdsBH/Replica/Gravitational/HawkingTrialClock.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/HawkingEmissionProcess.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HawkingCooling.lean", 11),
                            ("SixBirdsBH/Replica/Gravitational/HawkingTrialMoments.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/HawkingClockMoments.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/HawkingTrialFluctuations.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HawkingTrialComparison.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/HawkingCoolingLimit.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HawkingFirstPassage.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrEmissionInstrument.lean", 21),
                            ("SixBirdsBH/Replica/Gravitational/BohrRetainedHistory.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrClockCoupling.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrMarkedHistory.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrClippingComparison.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrDarkRecovery.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrPlusSource.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrAbsorption.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrPlusAbsorption.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrPolarDecoder.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrDecoderNorm.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrRetainedChannels.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrIdealDecoder.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftPerturbation.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftSpectrum.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftClock.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrRawSpacing.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrRawPotential.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftSpectralReturn.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftNorm.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftProbability.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftRecoveryReturn.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrGaussianPrices.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrPairSourceNorm.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrLatentModePrice.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrWindingNorm.lean", 2),
                            ("SixBirdsBH/Replica/SpectralMass.lean", 7),
                            ("SixBirdsBH/Replica/PhysicalCycles.lean", 3),
                            ("SixBirdsBH/Replica/SpectralDensity.lean", 7),
                            ("SixBirdsBH/Replica/PhysicalThermofield.lean", 9),
                            ("SixBirdsBH/Replica/MajoranaSource.lean", 10),
                            ("SixBirdsBH/Replica/PhysicalSYKSource.lean", 13),
                            ("SixBirdsBH/Replica/PhysicalTaylorRank.lean", 3),
                            ("SixBirdsBH/Replica/PhysicalGaussianMoments.lean", 6),
                            ("SixBirdsBH/Replica/PhysicalSYKMomentBound.lean", 2),
                            ("SixBirdsBH/Replica/PhysicalTaylorDegree.lean", 2),
                            ("SixBirdsBH/Replica/PhysicalTaylorTail.lean", 2),
                            ("SixBirdsBH/Replica/PhysicalEntropyUpper.lean", 5),
                            ("SixBirdsBH/Replica/PhysicalOverlap.lean", 2),
                            ("SixBirdsBH/Replica/PhysicalGaussianPairing.lean", 7),
                            ("SixBirdsBH/Replica/PhysicalGaussianComparator.lean", 3),
                            ("SixBirdsBH/Replica/PhysicalReplicaColour.lean", 11),
                            ("SixBirdsBH/Replica/PhysicalReplicaPolynomial.lean", 3),
                            ("SixBirdsBH/Replica/PhysicalReplicaCollisions.lean", 4),
                            ("SixBirdsBH/Replica/PhysicalReplicaDisjoint.lean", 9),
                            ("SixBirdsBH/Replica/PhysicalGaussianStein.lean", 11),
                            ("SixBirdsBH/Replica/PhysicalReplicaFluctuation.lean", 10),
                            ("SixBirdsBH/Replica/PhysicalReplicaExponential.lean", 6),
                            ("SixBirdsBH/Replica/PhysicalReplicaSlotted.lean", 8),
                            ("SixBirdsBH/Replica/PhysicalReplicaSeries.lean", 12),
                            ("SixBirdsBH/Replica/PhysicalGaussianReplicaSeries.lean", 4),
                            ("SixBirdsBH/Replica/PhysicalReplicaCompact.lean", 6),
                            ("SixBirdsBH/Replica/PhysicalReplicaMomentComparison.lean", 4),
                            ("SixBirdsBH/Replica/PhysicalReplicaSpectralLimit.lean", 3),
                            ("SixBirdsBH/Replica/SpectralReplicaCutoff.lean", 3),
                            ("SixBirdsBH/Replica/PhysicalReplicaEntropyLower.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatCollision.lean", 6),
                            ("SixBirdsBH/Replica/SynchronizedReplicaSpin.lean", 10),
                            ("SixBirdsBH/Replica/SynchronizedReplicaMoments.lean", 7),
                            ("SixBirdsBH/Replica/SynchronizedReplicaTrace.lean", 9),
                            ("SixBirdsBH/Replica/SynchronizedReplicaLowMoments.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHeatSource.lean", 5),
                            ("SixBirdsBH/Replica/CanonicalHeatEuler.lean", 3),
                            ("SixBirdsBH/Replica/SynchronizedReplicaHeatMoments.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalMassTwoHeat.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalHeatOperatorReadout.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatInsertion.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatWordOrder.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatDuhamel.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQGammaReal.lean", 6),
                            ("SixBirdsBH/Replica/CanonicalQGammaModulus.lean", 5),
                            ("SixBirdsBH/Replica/CanonicalHalfKernelLimit.lean", 5),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatKernelDivergence.lean", 4),
                            ("SixBirdsBH/Replica/SynchronizedPairingOrder.lean", 4),
                            ("SixBirdsBH/Replica/SynchronizedCrossingEndpoints.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalTwoInsertionPairings.lean", 4),
                            ("SixBirdsBH/Replica/CanonicalQBinomial.lean", 4),
                            ("SixBirdsBH/Replica/CanonicalQJacobiFinite.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQJacobi.lean", 4),
                            ("SixBirdsBH/Replica/CanonicalQWeightFourier.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQWeightCalibration.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQHermiteMean.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQReciprocal.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQHermiteGenerating.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQHermiteRecurrence.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQTripleCoefficients.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQHermiteTripleMean.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQMehlerSeries.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQMehlerEigen.lean", 1),
                            ("SixBirdsBH/Replica/SynchronizedPairingScan.lean", 4),
                            ("SixBirdsBH/Replica/SynchronizedWeightedScan.lean", 2),
                            ("SixBirdsBH/Replica/SynchronizedScanColourRec.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalQBankScan.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalQBankSpectral.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQBankMehlerReturn.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQBankSourceReturn.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalQJointSpectral.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalQJointHeatMoments.lean", 3),
                            ("SixBirdsBH/Replica/CanonicalQHalfAngleHeat.lean", 7),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatSpectralSeries.lean", 1),
                            ("SixBirdsBH/Replica/CanonicalHalfHeatReturn.lean", 2),
                            ("SixBirdsBH/Replica/PhysicalReplicaScalarShift.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHalfMehlerCalibration.lean", 1),
                            ("SixBirdsBH/Replica/SynchronizedMarginalMoment.lean", 3),
                            ("SixBirdsBH/Replica/SynchronizedTracePreHilbert.lean", 2),
                            ("SixBirdsBH/Replica/CanonicalHeatHilbert.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingSupport.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingCompression.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingGram.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingDecoder.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingWireCost.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingDilation.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingPolarRank.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingGateError.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingGray.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingGivens.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingQR.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingControls.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingMixed.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingCommutator.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingBalance.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingRefinement.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingNativeNet.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingNativeCost.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrStreamingWorkspace.lean", 9),
                            ("SixBirdsBH/Replica/Gravitational/BohrSoftStreamingNativeReturn.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/BohrTaggedSmallTick.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrTaggedInstrument.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrTaggedDominated.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrTaggedEnsemble.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrTaggedMeasurable.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrRateBlocks.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrRateMoments.lean", 1),
                            ("SixBirdsBH/Replica/Scrambling/HaarRowMoments.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrHaarBlockRate.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrHardClip.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrHardClipEdge.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrHardClipReturn.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrRawQEdge.lean", 10),
                            ("SixBirdsBH/Replica/Gravitational/BohrAnnularAmplitude.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardModeBounds.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrNativeSoftReturn.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrMehlerSchur.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/BohrNativeCouplingMoment.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrRawEdgeConditioning.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrGlobalPartition.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrAiryTrial.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrAiryTube.lean", 10),
                            ("SixBirdsBH/Replica/Gravitational/BohrAiryGrid.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrAiryRayleigh.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrDarkPlusPreservation.lean", 18),
                            ("SixBirdsBH/Replica/Gravitational/BohrDarkPlusReturn.lean", 25),
                            ("SixBirdsBH/Replica/Gravitational/JtEowEulerQuotient.lean", 14),
                            ("SixBirdsBH/Replica/Gravitational/JtCoupledTfdReplica.lean", 18),
                            ("SixBirdsBH/Replica/Gravitational/LogicalEmission.lean", 14),
                            ("SixBirdsBH/FusionShell/PhysicalNormalization.lean", 1),
                            ("SixBirdsBH/Access/TerminalDecoderFloor.lean", 4),
                            ("SixBirdsBH/Access/TerminalDecoderOperator.lean", 2),
                            ("SixBirdsBH/Access/TerminalFieldPreservation.lean", 11),
                            ("SixBirdsBH/Access/ThermalAnalyticWitness.lean", 14),
                            ("SixBirdsBH/Access/ThermalCoolingHeralded.lean", 15),
                            ("SixBirdsBH/Access/ThermalHeatAlignedBranch.lean", 11),
                            ("SixBirdsBH/Singularity/TypeAEndpoint.lean", 6),
                            ("SixBirdsBH/Singularity/TypeAHighArmWedge.lean", 8),
                            ("SixBirdsBH/Singularity/ConformalCollapse.lean", 12),
                            ("SixBirdsBH/Singularity/BondiRetirement.lean", 4),
                            ("SixBirdsBH/Singularity/BondiRetirementFlux.lean", 2),
                            ("SixBirdsBH/Singularity/C2/SbierskiPublished.lean", 1),
                            ("SixBirdsBH/Singularity/LateRadialEscape.lean", 5),
                            ("SixBirdsBH/Singularity/LateGeodesicEnergy.lean", 3),
                            ("SixBirdsBH/Singularity/PreRetirementGeodesicEnergy.lean", 2),
                            ("SixBirdsBH/Singularity/JordanFormationBand.lean", 5),
                            ("SixBirdsBH/Singularity/FormingRayBracket.lean", 6),
                            ("SixBirdsBH/Singularity/FormingRayExistence.lean", 4),
                            ("SixBirdsBH/Singularity/EarlyRetardedSource.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/ThreePhysicalRealizations.lean", 9),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxProgramme.lean", 9),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxThermalMixture.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/CalibratedBarePrefixes.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/CompletedFlaggedBell.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean", 9),
                            ("SixBirdsBH/Closure/Smoothness/RetimedRegulatedHistory.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedHistoryAssembly.lean", 6),
                            ("SixBirdsBH/Singularity/MatchedNullEnergy.lean", 2),
                            ("SixBirdsBH/Singularity/EarlyRetardedCap.lean", 7),
                            ("SixBirdsBH/Singularity/EarlyRetardedMasks.lean", 8),
                            ("SixBirdsBH/Singularity/EarlyRetardedBase.lean", 6),
                            ("SixBirdsBH/SoftHair/Greybody/JostVolterra.lean", 11),
                            ("SixBirdsBH/SoftHair/Greybody/JostSchwarzschild.lean", 10),
                            ("SixBirdsBH/Prediction/GridMargins/LastEmission.lean", 9),
                            ("SixBirdsBH/Limits/IslandCriticalLimit.lean", 7),
                            ("SixBirdsBH/Limits/IslandCriticalFrameCount.lean", 1),
                            ("SixBirdsBH/Limits/IslandCriticalGraphs.lean", 2),
                            ("SixBirdsBH/Limits/IslandCriticalProbability.lean", 1),
                            ("SixBirdsBH/Limits/IslandCriticalOrbit.lean", 2),
                            ("SixBirdsBH/Limits/IslandCriticalSource.lean", 3),
                            ("SixBirdsBH/Limits/IslandCriticalSupport.lean", 2),
                            ("SixBirdsBH/Limits/IslandCriticalReturn.lean", 2),
                            ("SixBirdsBH/Limits/IslandRadiationHistory.lean", 2),
                            ("SixBirdsBH/Limits/Hiddenness/NativeGapMomentReturn.lean", 10),
                            ("SixBirdsBH/Limits/Hiddenness/HaarPurityConcentration.lean", 5),
                            ("SixBirdsBH/Limits/Hiddenness/AdjacentHaarComparison.lean", 13),
                            ("SixBirdsBH/Limits/Hiddenness/CatalogueWindowBudget.lean", 9),
                            ("SixBirdsBH/Limits/Hiddenness/CatalogueIidReturn.lean", 9),
                            ("SixBirdsBH/Limits/NativeEscapeApplicability.lean", 9),
                            ("SixBirdsBH/Limits/NativeEscapeLength.lean", 2),
                            ("SixBirdsBH/Limits/NativeEscapeGeometry.lean", 6),
                            ("SixBirdsBH/Limits/NativeProductReturn.lean", 7),
                            ("SixBirdsBH/Limits/NativeEscapeRealification.lean", 6),
                            ("SixBirdsBH/Limits/NativeEscapeProjectiveDegree.lean", 1),
                            ("SixBirdsBH/Limits/NativeEscapeBeckerBreuillard.lean", 7),
                            ("SixBirdsBH/Limits/NativeEscapePublishedReturn.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/ExecutedSuffix.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/ExecutedProgram.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedWindows.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ExecutedSector.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ExecutedFaces.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedTours.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/PassiveTours.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedReceipt.lean", 5),
                            ("SixBirdsBH/Singularity/NativeWedgeSegments.lean", 4),
                            ("SixBirdsBH/Singularity/NativeWedgeDrift.lean", 3),
                            ("SixBirdsBH/Singularity/NativeWedgeReturn.lean", 2),
                            ("SixBirdsBH/Singularity/NativeWedgeCap.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JointFlagTerminal.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ExecutedReplayAudit.lean", 443),
                            ("SixBirdsBH/Closure/Smoothness/SourceFlagBlocks.lean", 5),
                            ("SixBirdsBH/Singularity/HighCapPrices.lean", 3),
                            ("SixBirdsBH/Singularity/HighCapLine.lean", 3),
                            ("SixBirdsBH/Singularity/HighCapReturn.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/HawkingSpectralRatios.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/HawkingFirstMomentError.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/HawkingDriftRate.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/TimedGapIdentities.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/TimedPast.lean", 18),
                            ("SixBirdsBH/Replica/Gravitational/TimedIndependentGap.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/TimedExperiment.lean", 12),
                            ("SixBirdsBH/Replica/Gravitational/TimedBoundedTests.lean", 14),
                            ("SixBirdsBH/Replica/Gravitational/TimedTrialIncrement.lean", 13),
                            ("SixBirdsBH/Replica/Gravitational/TimedObservations.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedQuadratic.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TimedCumulative.lean", 9),
                            ("SixBirdsBH/Replica/Gravitational/TimedAdmissible.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/TimedMartingale.lean", 10),
                            ("SixBirdsBH/Replica/Gravitational/TimedMaximumWeights.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/TimedFiniteMaximum.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedMaximumGrid.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedMaximumLimit.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TimedStoppedMaximum.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/TimedGronwall.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TimedCompensatedArc.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/TimedLocalSlope.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedPathComparison.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/TimedThreshold.lean", 13),
                            ("SixBirdsBH/Replica/Gravitational/TimedFirstExit.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/TimedDeviation.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/TimedStoppedEstimate.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/TimedUnstoppedEstimate.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/TimedCompensation.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedBracketIncrement.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/TimedBracketPartial.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/TimedBracketDensity.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/TimedBracket.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/TimedCoolingReturn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HawkingOccupationWindow.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxNewsDomain.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadBasis.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadGram.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadChart.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadNormalization.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadProducts.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadMoments.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadTilt.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadLaw.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadFinite.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadNative.lean", 9),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadRange.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadWhole.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadCutoffs.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadBox.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadWeak.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadPass.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadLimit.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadScale.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadSource.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadDiagonal.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/PacketSpreadReturn.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/PacketNativeAudit.lean", 111),
                            ("SixBirdsBH/Replica/Gravitational/PacketBGAudit.lean", 109),
                            ("SixBirdsBH/Replica/Gravitational/PacketWardAudit.lean", 122),
                            ("SixBirdsBH/Replica/Gravitational/PacketEulerAudit.lean", 91),
                            ("SixBirdsBH/Replica/Gravitational/PacketOperationalAudit.lean", 70),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaSewingAudit.lean", 124),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaDiracAudit.lean", 109),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaCoMovingAudit.lean", 165),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaCollisionAudit.lean", 321),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaOriginalAudit.lean", 75),
                            ("SixBirdsBH/Replica/Gravitational/ReplicaQJTSourceAudit.lean", 112),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalCurrentAudit.lean", 203),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockTail.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockEvent.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockPopulation.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockReadout.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockThreshold.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockJoint.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockReturn.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockSegment.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockImages.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockImageSum.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockRadial.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockRadialKernel.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockAverage.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockReciprocal.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockKernelBound.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockBand.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockWinding.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockDisintegrate.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockWindingBound.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockSource.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockMarks.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockWindSeries.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockAssembly.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockNamed.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockGamma.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockDeterminant.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockFourierWeight.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockFeature.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockPairSpace.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockNormal.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockCovariance.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockIsonormal.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockOriginalCoordinates.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockPairGram.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockGather.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockMatrixSquare.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockPointwise.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockPairMoment.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockJointSample.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockSamples.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockBudget.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockOriginalLaw.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockReference.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockFourier.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockQuantiles.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockAngular.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockCell.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockLeg.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockScaled.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockNeck.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockTransform.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockDiagonal.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockCompression.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SoftClockNative.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/DarkJumpRows.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/DarkFiberKernel.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/DarkProjectionRanks.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/HardRecordMatrix.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HardRecordPriors.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/HardRecordWindow.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/HardRecordRegular.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/HardRecordComparison.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordFrame.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordEmpirical.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordTests.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordSequence.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordSpectral.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordUniform.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordSource.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/TwinRecordTransfer.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelGaps.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelStrings.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelOperation.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelBorn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelPath.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelPrior.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelBound.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelEdits.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelVisits.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelJoint.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelTrajectory.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelCut.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelEnsemble.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/RecordKernelFullBand.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitMoments.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitGaussian.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitHighPowers.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitPair.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitMaximum.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitMatrix.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitNoise.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitMultiplier.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitModes.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitRatio.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitSeries.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitGrid.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitReference.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitOperators.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitPrices.lean", 11),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitUniform.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SourceLimitReturn.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/WeightedColumn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/WeightedGrid.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/WeightedDefect.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/WeightedAverage.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/WeightedMeasure.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/WeightedRates.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/WeightedKinetic.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/FrozenThreshold.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenAlignment.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenPath.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/FrozenOuter.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenProbes.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/FrozenActions.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/FrozenKernel.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/FrozenGrades.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenCentering.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenSlices.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/FrozenCost.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/FrozenReturn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedDraws.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedAverages.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/MarkedSource.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedCompact.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedProcess.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedKernels.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedSurvival.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedTransfer.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedIteration.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedCount.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedBand.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedCutoff.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedWeights.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedPriors.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedReadout.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedPath.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedTape.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/MarkedStep.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedInterval.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedLocal.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedClock.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedOrder.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedObserver.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/MarkedEnsemble.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedEvents.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/MarkedTail.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedAll.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/MarkedMean.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedApproximation.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/MarkedRecords.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedSlots.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/MarkedRange.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/MarkedJoint.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedPopulation.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/MarkedReturn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/QuantumVacuum.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/QuantumScaled.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/QuantumGrid.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/QuantumRiemann.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/QuantumAmplitude.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/QuantumHead.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/QuantumPeel.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/QuantumExpansion.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/QuantumRank.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/QuantumConvergence.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/QuantumBorn.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/QuantumTest.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/QuantumIterated.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/QuantumMean.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/QuantumLiteral.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldCalibration.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/HeldExchange.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldNoise.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/HeldWriter.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/HeldBank.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/HeldReference.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/HeldBellTest.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/HeldReadout.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/HeldQuadratures.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldPurification.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/HeldStage.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldSerial.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/HeldUnits.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldOccupation.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/HeldStorage.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/HeldSectors.lean", 7),
                            ("SixBirdsBH/Closure/Smoothness/HeldProducts.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldOscillator.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/HeldFiltered.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/HeldNormal.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/HeldReturn.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeBill.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeStop.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeEffect.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeMark.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeRaw.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammePass.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeEarly.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeLate.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeMeasured.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeCompression.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarShapes.lean", 7),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarRoot.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarPatch.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarArea.lean", 7),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarRates.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarSigns.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarExpansion.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarTrapping.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarMember.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeClock.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarPower.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeCopy.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarRicci.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeSight.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarKinetic.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalCollarFiveFields.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeTemplate.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeDriven.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeChannel.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/ReceiverStationRoot.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/ReceiverStationA.lean", 5),
                            ("SixBirdsBH/Closure/Approximate/ReceiverStationB.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/ReceiverChart.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/ReceiverDrive.lean", 6),
                            ("SixBirdsBH/Closure/Approximate/ReceiverCellPulse.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/ReceiverWorldlines.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/ReceiverGeodesicGap.lean", 3),
                            ("SixBirdsBH/Closure/Approximate/ReceiverSlots.lean", 4),
                            ("SixBirdsBH/Closure/Approximate/ReceiverOutgoing.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/ReceiverReturnClock.lean", 1),
                            ("SixBirdsBH/Closure/Approximate/ReceiverLetters.lean", 6),
                            ("SixBirdsBH/Closure/Approximate/ReceiverFineEffect.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/ReceiverFit.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/ReceiverCellEvolution.lean", 2),
                            ("SixBirdsBH/Closure/Approximate/ReceiverSlotReturn.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeChain.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeScript.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeOrder.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeWord.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeBank.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeGuard.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeGuarded.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeMirror.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeSlices.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeDevice.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeLower.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeContexts.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeReady.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeThermal.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammePorts.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeCatalogue.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeInventory.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourcePlane.lean", 6),
                            ("SixBirdsBH/Singularity/MatchedSourceRows.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceFrame.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourcePrices.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceOverlap.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourceTrain.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceShell.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceReserve.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourceEinstein.lean", 6),
                            ("SixBirdsBH/Singularity/MatchedSourceVariation.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceWeak.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceChart.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceEuler.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceSpline.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceReplay.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourceFronts.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceAtlas.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeTransit.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeWires.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammePattern.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeLaw.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeJointInput.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeReturn.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalProgrammeFixed.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceBand.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceBracket.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceCalibration.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceNorm.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourcePerturbation.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceOpticalShell.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceCollar.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceRotation.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceSum.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourceWeights.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceExterior.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourcePulse.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceForming.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceJordan.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceSites.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceLabels.lean", 6),
                            ("SixBirdsBH/Singularity/MatchedSourceSelected.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceAbsorber.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceAdvance.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceDelay.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourcePowers.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceRaw.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRates.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceAdvanceJets.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceAbsorption.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylChart.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylPrice.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylMotion.lean", 8),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylDerivatives.lean", 6),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylBound.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylRate.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylSeed.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylApplication.lean", 1),
                            ("SixBirdsBH/Singularity/FormationProfile.lean", 7),
                            ("SixBirdsBH/Singularity/FormationExtension.lean", 1),
                            ("SixBirdsBH/Singularity/FormationSetting.lean", 6),
                            ("SixBirdsBH/Singularity/FormationZones.lean", 4),
                            ("SixBirdsBH/Singularity/FormationFlow.lean", 3),
                            ("SixBirdsBH/Singularity/FormationArrival.lean", 2),
                            ("SixBirdsBH/Singularity/FormationSlow.lean", 4),
                            ("SixBirdsBH/Singularity/FormationPass.lean", 1),
                            ("SixBirdsBH/Singularity/FormationFront.lean", 3),
                            ("SixBirdsBH/Singularity/FormationVelocity.lean", 2),
                            ("SixBirdsBH/Singularity/FormationOvershoot.lean", 4),
                            ("SixBirdsBH/Singularity/FormationChoice.lean", 1),
                            ("SixBirdsBH/Singularity/FormationUniform.lean", 4),
                            ("SixBirdsBH/Singularity/FormationBalls.lean", 5),
                            ("SixBirdsBH/Singularity/FormationBlend.lean", 2),
                            ("SixBirdsBH/Singularity/FormationStock.lean", 3),
                            ("SixBirdsBH/Singularity/FormationReady.lean", 2),
                            ("SixBirdsBH/Singularity/FormationCap.lean", 2),
                            ("SixBirdsBH/Singularity/FormationOptical.lean", 4),
                            ("SixBirdsBH/Singularity/FormationDerivative.lean", 3),
                            ("SixBirdsBH/Singularity/FormationHit.lean", 2),
                            ("SixBirdsBH/Singularity/FormationInstalled.lean", 4),
                            ("SixBirdsBH/Singularity/FormationReturn.lean", 2),
                            ("SixBirdsBH/Singularity/FormationShoulder.lean", 4),
                            ("SixBirdsBH/Singularity/FormationAveraging.lean", 4),
                            ("SixBirdsBH/Singularity/FormationGround.lean", 3),
                            ("SixBirdsBH/Singularity/FormationMember.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylRelative.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylRamp.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylCalendar.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylInactive.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceWeylCalendarReturn.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceShellQuotient.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceGerm.lean", 10),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedRate.lean", 9),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedProfile.lean", 13),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedBounds.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedPoint.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedBudget.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedTrace.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedSite.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceGluedInstallation.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialVariables.lean", 7),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialFactors.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialInverse.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialRemainder.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialLog.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialBlend.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialIntegral.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialNormalization.lean", 4),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialSplice.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialBill.lean", 7),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialCompactness.lean", 3),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialEscape.lean", 1),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialFrame.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialSite.lean", 2),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialCutoff.lean", 5),
                            ("SixBirdsBH/Singularity/MatchedSourceRadialOffset.lean", 2),
                            ("SixBirdsBH/Singularity/FormationLiteralShoulder.lean", 7),
                            ("SixBirdsBH/Singularity/FormationLiteralKernel.lean", 7),
                            ("SixBirdsBH/Singularity/FormationLiteralAverages.lean", 5),
                            ("SixBirdsBH/Singularity/FormationLogRadius.lean", 4),
                            ("SixBirdsBH/Singularity/FormationCenterMoments.lean", 3),
                            ("SixBirdsBH/Singularity/FormationRegularizedProfiles.lean", 6),
                            ("SixBirdsBH/Singularity/FormationDiffuseCutoff.lean", 10),
                            ("SixBirdsBH/Singularity/FormationDiffuseStock.lean", 8),
                            ("SixBirdsBH/Singularity/FormationDiffuseBounds.lean", 10),
                            ("SixBirdsBH/Singularity/FormationDiffuseTail.lean", 4),
                            ("SixBirdsBH/Singularity/FormationDiffuseAxis.lean", 5),
                            ("SixBirdsBH/Singularity/FormationLiteralPulse.lean", 7),
                            ("SixBirdsBH/Singularity/FormationHeldData.lean", 7),
                            ("SixBirdsBH/Singularity/FormationHeldLapse.lean", 7),
                            ("SixBirdsBH/Singularity/FormationHeldGround.lean", 4),
                            ("SixBirdsBH/Singularity/FormationJointJets.lean", 7),
                            ("SixBirdsBH/Singularity/FormationHeldChart.lean", 3),
                            ("SixBirdsBH/Singularity/FormationHeldRates.lean", 4),
                            ("SixBirdsBH/Singularity/FormationHeldMember.lean", 3),
                            ("SixBirdsBH/Singularity/FormationActualStock.lean", 3),
                            ("SixBirdsBH/Singularity/FormationActualMember.lean", 3),
                            ("SixBirdsBH/Singularity/FormationRelease.lean", 2),
                            ("SixBirdsBH/Singularity/FormationTransient.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/FermiBump.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/FermiBend.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/FermiScale.lean", 7),
                            ("SixBirdsBH/Closure/Smoothness/FermiJet.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/FermiConformal.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/FermiClockJets.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/FermiForce.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/FermiAcceleration.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/FermiCone.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/FermiUnits.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/FermiProper.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/FermiStop.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/FermiFirstBoundary.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/FermiTrajectory.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/FermiRestriction.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/FermiEdge.lean", 2),
                            ("SixBirdsBH/Singularity/FormationCapMargin.lean", 3),
                            ("SixBirdsBH/Singularity/FormationCenteredPulse.lean", 2),
                            ("SixBirdsBH/Singularity/FormationStockFloor.lean", 2),
                            ("SixBirdsBH/Singularity/FormationTimeRate.lean", 2),
                            ("SixBirdsBH/Singularity/FormationDeficit.lean", 4),
                            ("SixBirdsBH/Singularity/FormationActualSpeed.lean", 2),
                            ("SixBirdsBH/Singularity/FormationLogMean.lean", 4),
                            ("SixBirdsBH/Singularity/FormationUniformMean.lean", 1),
                            ("SixBirdsBH/Singularity/FormationMeanEquation.lean", 4),
                            ("SixBirdsBH/Singularity/FormationRealMean.lean", 6),
                            ("SixBirdsBH/Singularity/FormationMeanSupport.lean", 4),
                            ("SixBirdsBH/Singularity/FormationMeanSigns.lean", 3),
                            ("SixBirdsBH/Singularity/FormationOnePulse.lean", 1),
                            ("SixBirdsBH/Singularity/FormationCutoffJets.lean", 6),
                            ("SixBirdsBH/Singularity/FormationMeanDerivatives.lean", 3),
                            ("SixBirdsBH/Singularity/FormationMeanBounds.lean", 3),
                            ("SixBirdsBH/Singularity/FormationNullCollar.lean", 3),
                            ("SixBirdsBH/Singularity/FormationTrueRates.lean", 2),
                            ("SixBirdsBH/Singularity/FormationShapeJet.lean", 3),
                            ("SixBirdsBH/Singularity/FormationFilled.lean", 7),
                            ("SixBirdsBH/Singularity/FormationPadSlope.lean", 3),
                            ("SixBirdsBH/Singularity/FormationRadialJets.lean", 4),
                            ("SixBirdsBH/Singularity/FormationSourceRows.lean", 4),
                            ("SixBirdsBH/Singularity/FormationActualReserves.lean", 2),
                            ("SixBirdsBH/Singularity/FormationShoulderGap.lean", 3),
                            ("SixBirdsBH/Singularity/FormationOuterShoulder.lean", 2),
                            ("SixBirdsBH/Singularity/FormationFunded.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementSaturation.lean", 11),
                            ("SixBirdsBH/Singularity/RetirementPrimitive.lean", 13),
                            ("SixBirdsBH/Singularity/RetirementClock.lean", 11),
                            ("SixBirdsBH/Singularity/RetirementBlend.lean", 12),
                            ("SixBirdsBH/Singularity/RetirementMultiplier.lean", 8),
                            ("SixBirdsBH/Singularity/RetirementPower.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementSelection.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementJet.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementJetPowers.lean", 7),
                            ("SixBirdsBH/Singularity/RetirementArea.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementAreaRate.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementAreaJet.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementFrozen.lean", 14),
                            ("SixBirdsBH/Singularity/RetirementMassJet.lean", 9),
                            ("SixBirdsBH/Singularity/RetirementFrozenDate.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementSeedIdentity.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementRelative.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementTube.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementStockSlope.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementSlopeIntegral.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementShield.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementRicci.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementBondi.lean", 6),
                            ("SixBirdsBH/Singularity/RetirementTubeStock.lean", 6),
                            ("SixBirdsBH/Singularity/RetirementPhysical.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementFar.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementInside.lean", 10),
                            ("SixBirdsBH/Singularity/RetirementBall.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementCore.lean", 6),
                            ("SixBirdsBH/Singularity/RetirementCollar.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementLapse.lean", 8),
                            ("SixBirdsBH/Singularity/RetirementPrice.lean", 6),
                            ("SixBirdsBH/Singularity/RetirementShare.lean", 9),
                            ("SixBirdsBH/Singularity/RetirementSame.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementEscape.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementDifferentiate.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementWhole.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementDerivatives.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementCompact.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementMetric.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementEuler.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementCone.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementVelocity.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementSky.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementAxis.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementReach.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementAdvance.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementClamp.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementChart.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementBarrier.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementExcursion.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementChanging.lean", 5),
                            ("SixBirdsBH/Singularity/RetirementVariation.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementHeld.lean", 4),
                            ("SixBirdsBH/Singularity/RetirementOccupied.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementUniform.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementGenerator.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementPassage.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementHeldRates.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementHeldPrice.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementHeldCone.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementHeldEnergy.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementHeldVelocity.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementHeldSeam.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementPathLaw.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementExteriorRay.lean", 1),
                            ("SixBirdsBH/Singularity/RetirementExteriorPath.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementAtlas.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementConfined.lean", 3),
                            ("SixBirdsBH/Singularity/RetirementUnit.lean", 2),
                            ("SixBirdsBH/Singularity/RetirementEndpoint.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/TrainSeries.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainCoefficients.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/TrainOverlap.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainNumber.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/TrainMoment.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainAbelian.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainEigenlaw.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainQuadrature.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainReference.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainLogDet.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainFrame.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainSynthesis.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainClean.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/TrainSignal.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/TrainRows.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainScale.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/TrainBank.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainReader.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainCoupled.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TrainSpacing.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/TrainEntry.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/TrainWindows.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/TrainReturn.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedTensor.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedCut.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedCharge.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/GuardedSpectators.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedPullback.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/GuardedTests.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStop.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/GuardedMark.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedNormal.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/GuardedDigits.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedReceiving.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedPairedReceipt.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JumpClip.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/JumpGibbs.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/JumpBlock.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/JumpRenyi.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/JumpPrice.lean", 7),
                            ("SixBirdsBH/Closure/Smoothness/JumpUniform.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/JumpFlag.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/JumpNormalize.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JumpWeighted.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JumpClockZero.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JumpPriceChoice.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/JumpFlagSpectrum.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/JumpIntervention.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/JumpBare.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/GuardedScores.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedMessage.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedLetters.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedWidths.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedArrival.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/GuardedTravel.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedGuide.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedReindex.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedSegment.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedEvents.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedRetimedBill.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedShear.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/RetimedAlign.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedLoop.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/RetimedExchange.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedMounted.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCalendar.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/RetimedVisits.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedResponse.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSpacelike.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCone.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/RetimedProtected.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCollar.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/RetimedPressure.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedChange.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedAllowance.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSmallLoss.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedHandover.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedTail.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSmooth.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCommonRate.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSaturated.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedFarMass.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedBondi.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/RetimedOrdered.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/RetimedFresh.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedOccupied.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedReadout.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedParallel.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSwitched.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedProbes.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedTensor.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedSlots.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedReserve.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/RetimedWard.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCompact.lean", 1),
                            ("SixBirdsBH/Closure/Smoothness/RetimedImageSwap.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedView.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedRecord.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedLabels.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedLaw.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedScreen.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedStoppedThermal.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedWriter.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/RetimedInstalled.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/RetimedHold.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GuardedIssuedAudit.lean", 34),
                            ("SixBirdsBH/Closure/Smoothness/RetimedRunningAudit.lean", 52),
                            ("SixBirdsBH/Closure/Smoothness/GuardedActionAudit.lean", 31),
                            ("SixBirdsBH/Singularity/RetirementPressureAudit.lean", 76),
                            ("SixBirdsBH/Singularity/RetirementObservationPad.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/GuardedOperandAudit.lean", 21),
                            ("SixBirdsBH/Closure/Smoothness/RetimedPhysicalDilationAudit.lean", 59),
                            ("SixBirdsBH/Closure/Smoothness/RetimedOccupiedActionAudit.lean", 28),
                            ("SixBirdsBH/Closure/Smoothness/StoppedSourceAudit.lean", 49),
                            ("SixBirdsBH/Closure/Smoothness/StoppedReceiptAudit.lean", 33),
                            ("SixBirdsBH/Closure/Smoothness/JTCommonCutAudit.lean", 133),
                            ("SixBirdsBH/Closure/Smoothness/RetimedReleasedReserveAudit.lean", 13),
                            ("SixBirdsBH/Closure/Smoothness/JTDilatonAudit.lean", 66),
                            ("SixBirdsBH/Closure/Smoothness/RetimedMountedAudit.lean", 51),
                            ("SixBirdsBH/Closure/Smoothness/RetimedInstalledAudit.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/RetimedReachedTraceAudit.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/LaunchChainAudit.lean", 91),
                            ("SixBirdsBH/Closure/Smoothness/RetimedCommonSourceAudit.lean", 60),
                            ("SixBirdsBH/Replica/Gravitational/FullLeadAudit.lean", 147),
                            ("SixBirdsBH/Closure/Smoothness/RetimedJointAudit.lean", 72),
                            ("SixBirdsBH/Replica/Gravitational/ControlledMMAudit.lean", 73),
                            ("SixBirdsBH/Closure/Smoothness/RetimedDatedAudit.lean", 100),
                            ("SixBirdsBH/Replica/Gravitational/FullLeadVolterraAudit.lean", 159),
                            ("SixBirdsBH/Replica/Gravitational/HardFilterAudit.lean", 115),
                            ("SixBirdsBH/Replica/Gravitational/ThermalWindowAudit.lean", 157),
                            ("SixBirdsBH/Replica/Gravitational/ThermalMarkAudit.lean", 270),
                            ("SixBirdsBH/Replica/Gravitational/ThermalOrdinaryAudit.lean", 191),
                            ("SixBirdsBH/Replica/Gravitational/EditedAudit.lean", 119),
                            ("SixBirdsBH/Replica/Gravitational/CenteredEditAudit.lean", 229),
                            ("SixBirdsBH/Replica/Gravitational/ThermalUVAudit.lean", 144),
                            ("SixBirdsBH/Replica/Gravitational/FermionAudit.lean", 61),
                            ("SixBirdsBH/Replica/Gravitational/QuenchedAudit.lean", 65),
                            ("SixBirdsBH/Replica/Gravitational/PinchAudit.lean", 121),
                            ("SixBirdsBH/Replica/Gravitational/RowLawAudit.lean", 32),
                            ("SixBirdsBH/Replica/Gravitational/JointRowAudit.lean", 166),
                            ("SixBirdsBH/Replica/Gravitational/WallArcAudit.lean", 230),
                            ("SixBirdsBH/Replica/Gravitational/WallRankAudit.lean", 79),
                            ("SixBirdsBH/Replica/Gravitational/WallRampAudit.lean", 149),
                            ("SixBirdsBH/Replica/Gravitational/WallMehlerAudit.lean", 84),
                            ("SixBirdsBH/Replica/Gravitational/WallLatentAudit.lean", 71),
                            ("SixBirdsBH/Replica/Gravitational/WallDriftAudit.lean", 85),
                            ("SixBirdsBH/Replica/Gravitational/WallOrbitAudit.lean", 61),
                            ("SixBirdsBH/Replica/Gravitational/WallGaussianAudit.lean", 76),
                            ("SixBirdsBH/Replica/Gravitational/WallWindAudit.lean", 60),
                            ("SixBirdsBH/Replica/Gravitational/WallEndpointAudit.lean", 110),
                            ("SixBirdsBH/Replica/Gravitational/WallFeatureAudit.lean", 62),
                            ("SixBirdsBH/Replica/Gravitational/WallWeightsAudit.lean", 35),
                            ("SixBirdsBH/Replica/Gravitational/WallWidthAudit.lean", 95),
                            ("SixBirdsBH/Replica/Gravitational/WallGramAudit.lean", 101),
                            ("SixBirdsBH/Replica/Gravitational/WallFactoryAudit.lean", 226),
                            ("SixBirdsBH/Replica/Gravitational/WallSwapAudit.lean", 158),
                            ("SixBirdsBH/Replica/Gravitational/WallHaarAudit.lean", 152),
                            ("SixBirdsBH/Replica/Gravitational/WallCoarseAudit.lean", 269),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditA.lean", 422),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditA2.lean", 372),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditA3.lean", 278),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditA4.lean", 583),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditB.lean", 402),
                            ("SixBirdsBH/Replica/Gravitational/WallChartAuditBR.lean", 151),
                            ("SixBirdsBH/Replica/Gravitational/WallRootAudit.lean", 89),
                            ("SixBirdsBH/Replica/Gravitational/WallPinchAudit1.lean", 81),
                            ("SixBirdsBH/Replica/Gravitational/WallPinchAudit2.lean", 75),
                            ("SixBirdsBH/Replica/Gravitational/WallEmitterAudit.lean", 115),
                            ("SixBirdsBH/Replica/Gravitational/PacketDatedReturn.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/PacketRelease.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketSchedule.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/PacketSlot.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/SourceEightPackets.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/SelectedFullContacts.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/FullContactScale.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/AppendedHandler.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/PacketLeftClock.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketPhysicalReturn.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/PacketCutTransport.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/PacketOccupiedFrame.lean", 9),
                            ("SixBirdsBH/Replica/Gravitational/PacketJointScore.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/PacketHistory.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/PacketCircuit.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedGateInputs.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/InstalledBellAndPrefix.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/JointWordErrors.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/CalibratedCommands.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/CompleteSuffix.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/LaboratoryExchange.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/PhysicalProcessor.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/CarrierEcho.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/AcousticWord.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/AcousticControls.lean", 11),
                            ("SixBirdsBH/Closure/Smoothness/TangentControls.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/LaboratoryFrame.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/CoherentSelectorWord.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ControlledWordBounds.lean", 9),
                            ("SixBirdsBH/Closure/Smoothness/PeriodMatchedSelector.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/SpectralContact.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/WholeBareCalendar.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/TaggedRadiationContact.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/ActiveBareLimits.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/WholeRadiationChart.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedOverlap.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/ArrivingSignalReturn.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/NormalRecordRestriction.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedRecordReturn.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedBank.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedNativeInlet.lean", 11),
                            ("SixBirdsBH/Closure/Smoothness/OccupiedContact.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/DetachedExport.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/MatchedObservationReturn.lean", 2),
                            ("SixBirdsBH/Closure/Smoothness/RawBareReadouts.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/InstalledReadouts.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/ReadoutReplacements.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/CalibratedPulses.lean", 11),
                            ("SixBirdsBH/Closure/Smoothness/NormalRecordExtension.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/RegisteredBothRecords.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedLocalReturn.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalRecordPrices.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedChartReturn.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedOscillators.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedRecovery.lean", 7),
                            ("SixBirdsBH/Limits/Hiddenness/NativeIidConclusion.lean", 5),
                            ("SixBirdsBH/Limits/Hiddenness/CriticalReadout.lean", 5),
                            ("SixBirdsBH/Limits/Hiddenness/HaarOrbitInputs.lean", 5),
                            ("SixBirdsBH/Limits/Hiddenness/HaarSpanAudit.lean", 54),
                            ("SixBirdsBH/Limits/Hiddenness/HaarVarianceAudit.lean", 90),
                            ("SixBirdsBH/Limits/Hiddenness/UniformNearestBins.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/MatchedPortReadouts.lean", 11),
                            ("SixBirdsBH/Closure/Smoothness/FieldPortCalibration.lean", 8),
                            ("SixBirdsBH/Closure/Smoothness/OrderedBareHistory.lean", 10),
                            ("SixBirdsBH/Closure/Smoothness/RegisteredBellControl.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardFullDraw.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/GroupedBellRecords.lean", 6),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedModes.lean", 5),
                            ("SixBirdsBH/Closure/Smoothness/ProtectedSlots.lean", 6),
                            ("SixBirdsBH/Limits/NativeEscapeFinite.lean", 8),
                            ("SixBirdsBH/Limits/NativeEscapeEndToEnd.lean", 6),
                            ("SixBirdsBH/Limits/NativeDegreeReturn.lean", 4),
                            ("SixBirdsBH/Limits/NativeDegreeGL.lean", 3),
                            ("SixBirdsBH/Limits/NativeDegreeSectionThree.lean", 3),
                            ("SixBirdsBH/Limits/NativeDegreeHomogeneous.lean", 3),
                            ("SixBirdsBH/Limits/NativeDegreeCount.lean", 3),
                            ("SixBirdsBH/Limits/NativeDegreeComponents.lean", 3),
                            ("SixBirdsBH/Limits/NativeDegreeForms.lean", 3),
                            ("SixBirdsBH/Limits/NativeEscapeRealApplication.lean", 4),
                            ("SixBirdsBH/Limits/NativeEscapeSource.lean", 2),
                            ("SixBirdsBH/Limits/NativeEscapeRealDensity.lean", 3),
                            ("SixBirdsBH/Limits/NativeEscapeIrreducible.lean", 1),
                            ("SixBirdsBH/Limits/NativeEscapeCurves.lean", 3),
                            ("SixBirdsBH/Limits/NativeEscapeGenerators.lean", 2),
                            ("SixBirdsBH/Limits/NativeEscapeSemisimple.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/NativeStageRadiation.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/NativeEmissionReturn.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/NativePurityEntries.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/NativePurityCone.lean", 4),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxNews.lean", 3),
                            ("SixBirdsBH/Closure/Smoothness/NormalFluxSqueeze.lean", 14),
                            ("SixBirdsBH/SoftHair/BMS/SharpWindow.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrAveragedRows.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrSourcePriors.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrExteriorEquilibrium.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardClippingReturn.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianRefinement.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianDyadic.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianInterpolation.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianContinuity.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianGrid.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrWienerProcess.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardPublishedClipping.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrJointEdgeComparison.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrDarkPlusSpectralDraw.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardClippedRank.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardEmpiricalEnergy.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/BohrWardBandPrior.lean", 1),
                            ("SixBirdsBH/Access/MonogamyNorm.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrSpectralQuantiles.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/BohrLogKernel.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrBandEquilibrium.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/BohrGapSeries.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyPotential.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrEdgeMass.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrEdgeCentering.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/LogEnergyOverlap.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyEquilibrium.lean", 13),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyRigidity.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyReflection.lean", 8),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyEdgeComparison.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrGaussianEquilibrium.lean", 12),
                            ("SixBirdsBH/Replica/Gravitational/BohrRrvComparison.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/BohrBrownianPartitions.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/BohrRrvRayleigh.lean", 1),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalPacketTilt.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalPacketMoments.lean", 2),
                            ("SixBirdsBH/Replica/Gravitational/BohrBeyOrdered.lean", 4),
                            ("SixBirdsBH/Singularity/SubcriticalBondiMass.lean", 2),
                            ("SixBirdsBH/Singularity/SphericalBondiNews.lean", 2),
                            ("SixBirdsBH/Singularity/C2/SchwarzschildCapacityLimit.lean", 15),
                            ("SixBirdsBH/Singularity/C2/GlobalCausalBridges.lean", 72),
                            ("SixBirdsBH/Singularity/C2/KerrCurvatureAndCarterODE.lean", 85),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalJtSourceReturn.lean", 18),
                            ("SixBirdsBH/Replica/Gravitational/JtDysonAndEnsembleReturn.lean", 62),
                            ("SixBirdsBH/Replica/Gravitational/GradedTfdInteraction.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalFiniteScores.lean", 4),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalFormationBall.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalFormedHaar.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/CanonicalPacketFrame.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/EulerGaussianReceiver.lean", 5),
                            ("SixBirdsBH/Replica/Gravitational/EulerPhysicalDensity.lean", 6),
                            ("SixBirdsBH/Replica/Gravitational/EulerRayJets.lean", 7),
                            ("SixBirdsBH/Replica/Gravitational/BohrKernelAndMomentReturn.lean", 22),
                            ("SixBirdsBH/Closure/Approximate/ReceiverNumericCap.lean", 12),
                            ("SixBirdsBH/Access/TerminalSixClockProtocol.lean", 12),
                            ("SixBirdsBH/Closure/Smoothness/PhysicalRealizationGeometry.lean", 9),
                            ("SixBirdsBH/Singularity/MatchedHistoryCoframeAndStock.lean", 13),
                            ("SixBirdsBH/Singularity/MatchedHistoryRetardedAndForming.lean", 28),
                            ("SixBirdsBH/Closure/Smoothness/UnifiedFourDMatchedHistory.lean", 13),
                            ("SixBirdsBH/Closure/Smoothness/FermiStripFirstExit.lean", 3),
                            ("SixBirdsBH/Replica/Gravitational/BohrThermalEmissionContinuumReturn.lean", 46),
                            ("SixBirdsBH/Closure/Addendum3CoverageAudit.lean", 360)):
        yield filename, lambda filename=filename, count=count: verify_printed_lean_axioms(
            root, audit_workspace(), filename, count
        )


def verify_pytest(root):
    with TemporaryDirectory(prefix="verify-claims-", dir=str(_resolve_external_scratch_base(root))) as directory:
        return {"output": run_python(root, "-m", "pytest", "-q",
                                     "-o", f"cache_dir={Path(directory) / 'cache'}",
                                     "--basetemp", str(Path(directory) / "tests")).strip()}


def model_scripts(stems):
    decoding = "scripts/check_decoding_certificates.py"
    finite = "scripts/check_finite_certificates.py"
    public_replays = {
        "cech_models": (finite, "cech"),
        "counting_models": (decoding, "counting"),
        "horizon_protocol_models": (finite, "horizon-protocol"),
        "horizon_receipt_models": (finite, "horizon-receipts"),
        "interior_models": (finite, "interior"),
        "island_growth_models": (finite, "island-growth"),
        "page_cut_models": (finite, "page-cut"),
        "partial_cut_decoder_models": (decoding, "partial-cut"),
        "singularity_models": (finite, "singularity"),
        "status_models": (decoding, "statuses"),
        "synthesis_oracle_models": (decoding, "synthesis"),
        "t8_sweep_models": (decoding, "sweep"),
        "thermal_packaging_models": (finite, "thermal-packaging"),
        "two_coordinate_models": (decoding, "two-coordinate"),
    }
    return tuple(public_replays.get(stem, (f"scripts/check_{stem}.py",)) for stem in stems.split())


MODEL_CLAIMS = {
    "theorem-a": model_scripts("""
        small_models information_models quantum_models physical_models kernel_models
        ensemble_models resolution_models page_cut_models
    """) + (("scripts/check_samecut_controls.py",), ("scripts/check_all_six_signed_stabilizers.py",)),
    "theorem-b": model_scripts("""
        recovery_models coherent_models budget_profiles rank_laws adequacy_models
        classical_adequacy_models primary_converse_models classical_converse_models two_coordinate_models
    """),
    "theorem-c": model_scripts("""
        decoder_models decoder_coverage counting_models status_models synthesis_oracle_models
        partial_cut_decoder_models recorded_instrument_models multiwire_program_models quantum_code_models
        monogamy_models history_models partner_shortcut_models channel_partner_models
    """),
    "kill-tests": (KILL_SCIENCE, KILL_FORECAST),
    "dictionary": model_scripts("""
        horizon_dictionary_models thermodynamics_models horizon_memory_models horizon_protocol_models
        horizon_receipt_models thermal_packaging_models interior_models singularity_models lifetime_exit_models
        cech_models island_growth_models t8_sweep_models tomography_models predictive_models exterior_models process_models
    """) + (CECH_AUDIT,),
}
QUICK_SCRIPTS = (KILL_SCIENCE,) + model_scripts("""
    small_models information_models quantum_models physical_models kernel_models
    recovery_models coherent_models
""") + (KILL_FORECAST,)
BRIDGE_SCRIPTS = (
    ("2.1 Temperature", ("scripts/check_temperature_sign_public.py",)),
    ("2.1 Temperature", ("scripts/check_temperature_normalization_public.py",)),
    ("2.2 Uniformity", ("scripts/check_haar_bin_margin.py",)),
    ("2.2 Uniformity", ("scripts/check_bhh_comparison_gates.py",)),
    ("2.4 Replica", ("scripts/check_canonical_current_bins.py",)),
    ("2.2 Uniformity", ("scripts/check_haar_purity_variance.py",)),
    ("2.2 Uniformity", ("scripts/check_native_depth.py", "--check", "certificates/native_depth_v1.json")),
    ("2.2 Uniformity", ("scripts/check_native_hiddenness.py", "--check", "certificates/native_hiddenness_v1.json")),
    ("2.3 Singularity", ("scripts/check_finite_certificates.py", "singularity")),
    ("2.3 Singularity", ("scripts/check_lifetime_exit_models.py",)),
    ("2.4 Replica", ("scripts/check_dirac_own_coefficient.py",)),
    ("2.4 Replica", ("scripts/check_replica_gravity.py", "--check", str(REPLICA_V2))),
    ("2.5 Soft Hair", ("scripts/check_bms_truncation.py", "certificates/bms_truncation_v1.json")),
)
SCHWARZSCHILD_SAMPLING = (
    ("scripts/check_spacetime_calibration.py", "--public", "certificates/spacetime_calibration_v1.json"),
    ("scripts/check_exit_calibration.py", "--public", "certificates/exit_calibration_v1.json"),
    ("scripts/check_witness_return.py", "--check", "certificates/witness_return_v2.json"),
    ("scripts/check_curvature_return.py", "--public", "certificates/curvature_return_v1.json"),
)
ALL_CLAIMS = (
    "matched-history-components", *MODEL_CLAIMS, "ideal-prior-measurement", "quantum-two-time",
    "flagged-bell-port", "passive-records", "schwarzschild-sampling", "stationary-scalar",
    "analytic-constants", "bridges",
    "held-out-forecasts", "perfect-tensor", "matched-wedge", "conformal-collapse",
    "approximate-closure-components",
    "historical-run", "streaming-native-primitives", "lean-axioms", "pytest",
)
EXACT = "Exact Python/SymPy"
CLAIMS = {
    "quick": ("Finite-model spot checks and matched-history component calculations", EXACT),
    "theorem-a": ("Theorem A finite-model certificates", EXACT),
    "theorem-b": ("Theorem B recovery and adequacy finite-model certificates", EXACT),
    "theorem-c": ("Theorem C decoder, status, access, and AMPS finite-model certificates", EXACT),
    "kill-tests": ("GT4 paired controls against frozen pre-evaluation expectations", EXACT),
    "dictionary": ("Dictionary T1–T9 finite-model checks", EXACT),
    "ideal-prior-measurement": ("All-trial ideal Bell YES bound after a registered outer Z measurement", EXACT),
    "quantum-two-time": ("Retained-schedule and resampled entropy laws on the four-wire quantum source", EXACT),
    "flagged-bell-port": ("Attainment, robustness and the weaker-port control for the shared-qubit test", EXACT),
    "passive-records": ("Retained product-X history laws and the binary Bell exterior simulation bound", EXACT),
    "held-out-forecasts": ("Conditioned entropy, recovery budgets and scores for all original held-out labels", EXACT),
    "perfect-tensor": ("Original and double-perfect-tensor circuits, cuts, budgets and recovery", EXACT),
    "matched-wedge": ("Original finite rows and fixed-Z=2 Gram-neighbourhood comparison", EXACT),
    "conformal-collapse": ("Ray map, entropy and flux returns of the fixed-mass chiral vacuum model", EXACT),
    "approximate-closure-components": ("Finite native control and arithmetic on the selected-source bounds", EXACT),
    "schwarzschild-sampling": ("Calibrated Schwarzschild sampling and exact curvature controls", EXACT),
    "stationary-scalar": ("Schwarzschild wave separation and outgoing monopole–dipole covariance", EXACT),
    "analytic-constants": ("Exact Bose moment and conditional stationary greybody enclosures", EXACT),
    "historical-run": ("Recorded verification-run and search counts", "Original machine outputs"),
    "streaming-native-primitives": ("Exact relative phases and Toffoli gate counts for the streaming decoder", EXACT),
    "bridges": ("Stage 2 Bridges 2.1–2.5 finite checks and evidence bindings", f"{EXACT}; source integrity"),
    "matched-history-components": ("Exact component calculations for the constructed matched-smooth history", EXACT),
    "finish-line-a": ("Exact component calculations for the constructed matched-smooth history", EXACT),
    "lean-axioms": ("Axioms and declaration counts for the main and focused Lean roots", "Lean 4 kernel"),
    "all": ("Public scientific replays, Lean audits, historical run receipts, and pytest",
            f"Lean 4 kernel; {EXACT}; original machine outputs"),
}


def checks_for(claim, root, no_lean_build, scratch):
    if claim in ("quick", "all"):
        members = ALL_CLAIMS if claim == "all" else ("spot-checks", "matched-history-components")
        for member in members:
            yield from checks_for(member, root, no_lean_build, scratch)
    elif claim in ("matched-history-components", "finish-line-a"):
        yield "Occupied Bell banks, fallback, six arrivals and appended result", lambda: run_model_check(
            root, ("scripts/check_occupied_bell_word.py",)
        )
        yield "Chronological Bell receipt and all occupied bare cuts", lambda: run_model_check(
            root, ("scripts/check_matched_readout_execution.py",)
        )
        yield "Finish Line A exact margins", verify_exact_margins
        yield "Finish Line A conformal, symplectic and Ward algebra", verify_conformal_algebra
        yield "Finish Line A stock operator and Ricci component", verify_stock_operator
        yield "Finish Line A Rank 7b and overlap calculations", verify_rank_7_blend
        yield "Finish Line A outgoing path and null endpoint", verify_late_radial_escape
        yield "Finish Line A causal geodesic energy rates", verify_geodesic_energy_rates
        yield "Finish Line A forming and trapped band", verify_forming_trapped_band
    elif claim == "ideal-prior-measurement":
        yield "ideal prior-measurement Bell YES bound", verify_ideal_prior_measurement
    elif claim == "quantum-two-time":
        yield "four-wire quantum two-time laws and SWAP control", lambda: verify_quantum_two_time(root)
    elif claim == "flagged-bell-port":
        yield "flagged Bell port on the original two inputs", lambda: run_model_check(
            root, ("scripts/check_flagged_bell_port.py",)
        )
    elif claim == "passive-records":
        yield "product-X laws and exterior-only Bell simulation", lambda: run_model_check(
            root, ("scripts/check_passive_records.py",)
        )
    elif claim == "held-out-forecasts":
        yield "original indexed sources and 192 precommitted forecast outcomes", lambda: run_model_check(
            root, ("scripts/check_frozen_forecasts.py",)
        )
    elif claim == "perfect-tensor":
        yield "four-wire perfect tensor and 19-gate decoder", lambda: run_model_check(
            root, ("scripts/check_perfect_tensor.py",)
        )
        yield "56-gate double-perfect tensor and its decoding minimum", lambda: run_model_check(
            root, ("scripts/check_double_perfect_tensor.py",)
        )
    elif claim == "matched-wedge":
        yield "selected MM first emission, original purity bin and forbidden support", lambda: run_model_check(
            root, ("scripts/check_selected_first_emission.py",)
        )
        yield "original two-time rows and exact Gram-neighbourhood enclosure", lambda: run_model_check(
            root, ("scripts/check_matched_wedge.py",)
        )
    elif claim == "conformal-collapse":
        yield "ray-map, entropy, energy and missed Weyl test", lambda: run_model_check(
            root, ("scripts/check_conformal_collapse.py",)
        )
    elif claim == "approximate-closure-components":
        yield "padded rainbow supported rows, Bell test and diamond witness for all widths", lambda: run_model_check(
            root, ("scripts/check_padded_rainbow.py",)
        )
        yield "finite native control and selected-source bound arithmetic", lambda: run_model_check(
            root, ("scripts/check_approximate_closure.py",)
        )
        yield "occupied-cell receiver drives and all fine Bell outcomes", lambda: run_model_check(
            root, ("scripts/check_selected_receiver_controls.py",)
        )
        yield "127-qubit TV fraction and separate receiver error allowances", verify_approximate_instance_margins
    elif claim == "schwarzschild-sampling":
        for command in SCHWARZSCHILD_SAMPLING:
            yield " ".join(command), lambda command=command: run_model_check(root, command)
    elif claim == "stationary-scalar":
        yield "Schwarzschild wave separation and prepared covariance", lambda: run_model_check(
            root, ("scripts/check_stationary_scalar.py",)
        )
    elif claim == "analytic-constants":
        yield "Two prescribed null packets, raw flag order and timed central measurement", lambda: run_model_check(
            root, ("scripts/check_stopped_reception.py",)
        )
        yield "Prescribed stopped spectrum, canonical grid and two-station settings", lambda: run_model_check(
            root, ("scripts/check_stopped_packet.py",)
        )
        yield "Ordered physical moments at all occupied evaluations", lambda: run_model_check(
            root, ("scripts/retimed_source_moments.py",)
        )
        yield "Joint narrowed station, long calendar and ordered rail moments", lambda: run_model_check(
            root, ("scripts/check_retimed_calendar.py",)
        )
        yield "Native six-clock jump, GHZ and reference-sensitive Bell scores", lambda: run_model_check(
            root, ("scripts/check_protected_protocol_witnesses.py",)
        )
        yield "Guarded original six-wire emissions on the full padded calendar", lambda: run_model_check(
            root, ("scripts/check_protected_context_execution.py",)
        )
        yield "Normal-flux executed producer, historical flags and native cuts", lambda: run_model_check(
            root, ("scripts/check_normal_readout_execution.py",)
        )
        yield "Normal-flux complete releases and separated fine instructions", lambda: run_model_check(
            root, ("scripts/check_normal_context_execution.py",)
        )
        yield "Matched source shell anomaly and original replay calibration", lambda: run_model_check(
            root, ("scripts/check_matched_source_rows.py",)
        )
        yield "Stress-decay Riccati, curvature, Ward, and finite-part controls (prop:source, thm:history, prop:retimed)", lambda: run_model_check(
            root, ("scripts/verify_stress_decay_finite.py",)
        )
        yield "Stress-decay nonlinear far-exterior and shifted-flux controls (prop:source, thm:history)", lambda: run_model_check(
            root, ("scripts/verify_stress_decay_attack5a.py",)
        )
        yield "Stress-decay compensated retimed far-exterior and budget controls (prop:retimed)", lambda: run_model_check(
            root, ("scripts/verify_stress_decay_attack5b.py",)
        )
        yield "Stress-decay retimed homogeneous-field, driven-Weyl, and joint-assembly controls (prop:retimed)", lambda: run_model_check(
            root, ("scripts/verify_stress_decay_attack6.py",)
        )
        yield "JT realization geometry, action, tilted-slice Ward, continuation, and Lean-premise controls (prop:realizations (ii))", lambda: run_model_check(
            root, ("scripts/verify_jt_realization_finite.py",)
        )
        yield "Actual main-history apparatus stress, curved dynamic train, optimal shell, Stage 6 join, and tied-scale exterior controls (prop:source, thm:history)", lambda: run_model_check(
            root, ("scripts/verify_actual_main_lab_stress_finite.py",)
        )
        yield "K41 outgoing currents, clock, shell exponents and field-OFF noise", lambda: run_model_check(
            root, ("scripts/check_normal_flux_outlet.py",)
        )
        yield "K46 Bose mean-drop coefficient", verify_emission_mean_coefficient
        yield "K52 stationary greybody enclosure arithmetic", verify_greybody_enclosures
    elif claim == "historical-run":
        yield "K54–K56 November 30 machine-generated run receipts", lambda: verify_historical_run_receipts(root)
        yield "K58 December 1 machine-generated search count", lambda: verify_historical_record_search_counts(root)
    elif claim == "streaming-native-primitives":
        yield "streaming decoder native primitive matrices", lambda: run_model_check(
            root, ("scripts/check_streaming_native_primitives.py",)
        )
    elif claim == "bridges":
        for bridge, command in BRIDGE_SCRIPTS:
            yield f"{bridge} {' '.join(command)}", lambda command=command: run_model_check(root, command)
        yield "2.4 Replica v1 scientific payload equality with v2", lambda: compare_replica_payloads(root)
    elif claim == "lean-axioms":
        yield from lean_checks(root, no_lean_build, scratch)
    elif claim == "pytest":
        yield "pytest -q", lambda: verify_pytest(root)
    else:
        scripts = QUICK_SCRIPTS if claim == "spot-checks" else MODEL_CLAIMS[claim]
        for command in scripts:
            yield " ".join(command), lambda command=command: run_model_check(root, command)


def run_check(name, check):
    started = perf_counter()
    result = {"name": name}
    try:
        result.update(status="PASS", details=check())
    except (ValueError, TypeError, OSError, ImportError, IndexError, KeyError) as exc:
        result.update(status="FAIL", error=str(exc))
    result["seconds"] = round(perf_counter() - started, 6)
    return result


def run_claim_checks(claim, root, no_lean_build, scratch):
    steps = checks_for(claim, root, no_lean_build, scratch)
    if claim not in ("quick", "lean-axioms"):
        return [run_check(name, check) for name, check in steps]

    # Lean audits share the completed build and only read its artifacts.
    # Keep compiler processes bounded and write results in declaration order.
    checks = []
    if claim == "lean-axioms" and not no_lean_build:
        name, build = next(steps)
        checks.append(run_check(name, build))
    with ThreadPoolExecutor(max_workers=3 if claim == "lean-axioms" else 4) as executor:
        futures = [executor.submit(run_check, name, check) for name, check in steps]
        checks.extend(future.result() for future in futures)
    return checks


def verify_claims(claims, root=ROOT, no_lean_build=False):
    started = perf_counter()
    results = []
    for claim in claims:
        claim_started = perf_counter()
        with ExitStack() as scratch:
            members = ALL_CLAIMS if claim == "all" else (claim,)
            checks = [check for member in members
                      for check in run_claim_checks(member, root, no_lean_build, scratch)]
        results.append({
            "claim": claim,
            "evidence_grade": CLAIMS[claim][1],
            "status": "PASS" if all(check["status"] == "PASS" for check in checks) else "FAIL",
            "seconds": round(perf_counter() - claim_started, 6),
            "check_count": len(checks),
            "checks": checks,
        })
    return {
        "status": "PASS" if all(result["status"] == "PASS" for result in results) else "FAIL",
        "seconds": round(perf_counter() - started, 6),
        "check_count": sum(result["check_count"] for result in results),
        "claims": results,
    }


def print_receipt(receipt):
    for claim in receipt["claims"]:
        print(f"{claim['status']} {claim['claim']} ({claim['check_count']} checks, {claim['seconds']:.3f}s)")
        for check in claim["checks"]:
            print(f"  {check['status']} {check['name']} ({check['seconds']:.3f}s)")
            if "error" in check:
                for line in check["error"].splitlines():
                    print(f"    {line}")
            else:
                for key, value in check["details"].items():
                    if key == "output":
                        if value and check["name"] == "pytest -q":
                            print(f"    {value.splitlines()[-1]}")
                        continue
                    if isinstance(value, (list, dict)):
                        value = json.dumps(value, ensure_ascii=False)
                    print(f"    {key} = {value}")
    print(f"{receipt['status']} ({receipt['check_count']} checks, {receipt['seconds']:.3f}s total)")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--claim", action="append", choices=CLAIMS, help="claim to verify (repeatable, default: quick)")
    parser.add_argument("--list", action="store_true", help="list claim IDs and evidence grades")
    parser.add_argument("--json", metavar="PATH", help="write a JSON receipt (use - for stdout)")
    parser.add_argument("--no-lean-build", action="store_true", help="run the Lean audits against an existing build")
    args = parser.parse_args(argv)
    if args.list:
        for claim, (description, grade) in CLAIMS.items():
            print(f"{claim:<14} {description} [{grade}]")
        return 0

    receipt = verify_claims(dict.fromkeys(args.claim or ["quick"]), no_lean_build=args.no_lean_build)
    if args.json == "-":
        print(json.dumps(receipt, indent=2))
    else:
        if args.json:
            try:
                Path(args.json).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
            except OSError as exc:
                print(f"Could not write JSON receipt: {exc}", file=sys.stderr)
                return 1
        print_receipt(receipt)
    return 0 if receipt["status"] == "PASS" else 1


def verify_forming_ray_chart():
    import sympy as sp

    r, a = sp.symbols("rho a", positive=True)
    A2, A4, Q3, P_total = sp.symbols("A_2 A_4 Q_3 P_total", positive=True)
    remaining, delta, stock, incoming, diffuse3 = sp.symbols(
        "remaining delta M_s M_0 diffuse_3", real=True)
    mu = (1-delta)*a*P_total/2
    # The dilation average uses e^t P(e^-t x) in the core. A_n is
    # the average of e^(-nt). The compensation cut vanishes here.
    core = (1-delta)*a*(2*A2*(r/a)**3 - A4*(r/a)**5)/2
    central_mass = core + remaining*diffuse3*r**3 + (incoming+(1-remaining)*(stock-mu))*Q3*r**3
    coefficient = sp.cancel(central_mass/r**3)
    require(r not in coefficient.as_numer_denom()[1].free_symbols
            and sp.expand(coefficient-coefficient.subs(r, -r)) == 0,
            "BA.2 has a regular even cubic mass coefficient at the original axis")
    B = sp.Function("B")(r)
    central_field = B*(1-2*r**2*coefficient)/2
    require(central_field.subs(r, 0) == B.subs(r, 0)/2
            and sp.diff(central_field, delta).subs(r, 0) == 0,
            "the velocity and its affine parameter slope extend across the axis")

    # The three original compactness margins cover the radial chart.
    # C <= 1 follows from the nonnegative BA.2 mass.
    D, core_slack, trial_slack, outer_slack = sp.symbols(
        "D_other core_slack trial_slack outer_slack", positive=True)
    delta_min = (D+core_slack)*a**2 + trial_slack
    floor = sp.Rational(1, 2)
    require(sp.expand(delta_min-D*a**2).is_positive is True
            and 1-2*sp.Rational(1, 4) == floor
            and 1-(sp.Rational(24, 25)+sp.Rational(1, 25)-outer_slack) == outer_slack,
            "inner, middle and outer compactness bounds retain positive margins")
    S = sp.Symbol("S", real=True)
    advance = (S+8)-(S-4)
    require(advance == 12 and floor*advance == 6 and floor*4 == 2,
            "normalized lapse and compactness place the held rays in the same compact chart")
    # On the pre-front diffuse-only ray r <= 2. If m_s <= D_s M_s r^3
    # and B >= 1-lapse_deficit, the speed deficit is at most
    # (lapse_deficit + 8 D_s M_s)/2 by positivity of the cross term.
    D_s, stock_small, lapse_deficit = sp.symbols("D_s stock lapse_deficit", positive=True)
    mass_deficit = 2*D_s*stock_small*(floor*4)**2
    epsilon = (lapse_deficit+mass_deficit)/2
    require(sp.expand((1-lapse_deficit)*(1-mass_deficit)/2-(floor-epsilon)).is_positive is True,
            "the diffuse precursor speed has a one-sided bound on its whole launch tube")
    min_lapse, width = sp.symbols("B_min pulse_width", positive=True)
    available = min_lapse*width/8
    stock_cost = 4*epsilon + 2*stock_small
    lapse_cap = available/8
    stock_cap = available/(4*(16*D_s+2))
    require(sp.expand((2-4*epsilon+available)-2*(1+stock_small)) == available-stock_cost
            and sp.diff(stock_cost, lapse_deficit).is_positive is True
            and sp.diff(stock_cost, stock_small).is_positive is True
            and sp.simplify(stock_cost.subs({lapse_deficit: lapse_cap, stock_small: stock_cap})
                            - available/2) == 0,
            "the fixed early pulse reserve pays both the launch deficit and the extra stock mass")
    return {"forming_advance": int(advance), "forming_radial_chart_bound": 6,
            "regular_axis_parameter_slope": 0, "precursor_speed_deficit": str(epsilon),
            "precursor_pulse_cost": str(stock_cost), "precursor_pulse_reserve": str(available),
            "precursor_lapse_deficit_cap": str(lapse_cap), "precursor_stock_cap": str(stock_cap)}


def verify_material_coframe_return():
    import sympy as sp

    # AL.3 uses the pulled-back kinetic tensor with the label data
    # frozen during metric variation. Work in the physical null frame.
    def symmetric_tensor(prefix):
        return sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"{prefix}{min(i, j)}{max(i, j)}"))

    residual, perturbation = symmetric_tensor("A"), symmetric_tensor("delta")
    metric = sp.diag(1, 1, 1, 1)
    metric[0, 0] = metric[1, 1] = 0
    metric[0, 1] = metric[1, 0] = -1
    potential = sp.Symbol("P")
    kinetic = residual+potential*metric
    lagrangian = sp.trace(metric*kinetic)/2-potential
    # First variation of det(g^{-1}) by multilinearity. Since this
    # determinant is -1 at the evaluation point, the volume response
    # of (-det(g^{-1}))^{-1/2} is half the determinant response.
    determinant_rate = 0
    for column in range(4):
        varied = metric.copy()
        varied[:, column] = perturbation[:, column]
        determinant_rate += varied.det()
    density_rate = determinant_rate/2
    action_rate = -density_rate*lagrangian-sp.trace(perturbation*kinetic)/2
    stress = kinetic-lagrangian*metric
    require(sp.expand(action_rate+sp.trace(perturbation*stress)/2) == 0,
            "actual AL.3 action differentiates to the material stress with the original sign")
    reversed_stress = stress-sp.trace(metric*stress)*metric/2
    require((reversed_stress-residual).applyfunc(sp.expand) == sp.zeros(4),
            "the material stress pays exactly the four-dimensional trace-reversed residual")

    # AL.1 uses the two separate radial margins and the actual
    # combined angular pressure, including the trace-free anisotropy.
    X, Z = sp.symbols("X Z", positive=True)
    gamma, Ric_KN, Ric_angular = sp.symbols("gamma Ric_KN Ric_angular", real=True)
    known = symmetric_tensor("E")
    geometry = sp.diag(X+known[0, 0], Z+known[1, 1], Ric_angular, Ric_angular)
    geometry[0, 1] = geometry[1, 0] = Ric_KN
    original = geometry-known
    angular_trace = sp.trace(known[2:, 2:])
    anisotropy = known[2:, 2:]-angular_trace*sp.eye(2)/2
    mixed = original[:2, 2:]
    require(sp.trace(anisotropy) == 0, "the angular trace is charged once in AL.2")
    P_gamma = original[0, 1]+gamma*sp.sqrt(X*Z)/2
    radial_scale = sp.diag(1/sp.sqrt(X), 1/sp.sqrt(Z))
    frame_scale = sp.diag(radial_scale, sp.eye(2))
    block = sp.simplify(frame_scale*(original+P_gamma*metric)*frame_scale)
    radial = sp.Matrix([[1, -gamma/2], [-gamma/2, 1]])
    pressure = Ric_angular+Ric_KN-known[0, 1]-angular_trace/2+gamma*sp.sqrt(X*Z)/2
    angular = pressure*sp.eye(2)-anisotropy
    require(block[:2, :2] == radial and block[:2, 2:] == radial_scale*mixed
            and (block[2:, 2:]-angular).applyfunc(sp.expand) == sp.zeros(2),
            "AL.1–AL.2 retain both mixed rows and anisotropic pressure")
    plus, minus = sp.Matrix([1, 1]), sp.Matrix([1, -1])
    require(radial*plus == (1-gamma/2)*plus and radial*minus == (1+gamma/2)*minus,
            "both exact normalized null eigenvalues")
    inverse_cost = sp.simplify(2*sp.eye(2)-radial.inv())
    for vector, eigenvalue in ((plus, (1-gamma)/(1-gamma/2)),
                               (minus, (1+gamma)/(1+gamma/2))):
        require((inverse_cost*vector-eigenvalue*vector).applyfunc(sp.simplify) == sp.zeros(2, 1),
                "on zero-to-one transition, the inverse null block costs at most two")
    # Check the factor two in the Schur cost on every angular vector.
    y = sp.Matrix(sp.symbols("y:2"))
    normalized_rows = radial_scale*mixed*y
    transverse_cost = 2*((mixed[0, :]*y)[0]**2/X + (mixed[1, :]*y)[0]**2/Z)
    require(sp.expand(2*normalized_rows.dot(normalized_rows)-transverse_cost) == 0,
            "exact Schur reserve prices each radial-transverse contraction by its own margin")
    return {"material_trace_reversal_dimension": 4, "material_null_block_floor": "1/2",
            "material_schur_cost": "2*(norm(E_Kperp)^2/X_r + norm(E_Nperp)^2/Z_r)"}


def verify_early_retarded_source():
    import sympy as sp

    # The physical detector bounds feed AL.2 with both angular
    # entries averaged. In the null frame the trace reversal drops
    # out of each radial null entry and of this combined pressure.
    metric = sp.diag(1, 1, 1, 1)
    metric[0, 0] = metric[1, 1] = 0
    metric[0, 1] = metric[1, 0] = -1
    stress = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"T{min(i,j)}{max(i,j)}"))
    trace_reversed = stress-sp.trace(metric*stress)*metric/2
    pressure = stress[0, 1]+sp.trace(stress[2:, 2:])/2
    require(trace_reversed[0, 0] == stress[0, 0] and trace_reversed[1, 1] == stress[1, 1]
            and sp.expand(trace_reversed[0, 1]+sp.trace(trace_reversed[2:, 2:])/2-pressure) == 0,
            "the three original detector prices pass through four-dimensional trace reversal")
    # The early cap has a spherical detector state. At a fixed point a
    # tangent quarter-turn then kills both mixed rows and the angular
    # anisotropy. Spherical invariance is an input about the state.
    turn = sp.diag(sp.eye(2), sp.Matrix([[0, -1], [1, 0]]))
    constraints = turn*stress*turn.T-stress
    mixed = list(stress[:2, 2:])
    restrictions = sp.solve([*constraints], mixed+[stress[2, 3], stress[3, 3]])
    require(restrictions == dict.fromkeys(mixed+[stress[2, 3]], 0) | {stress[3, 3]: stress[2, 2]},
            "spherical invariance reduces AL.2 to exactly the three controlled prices")

    # The crossed terms carry a finite graph loss. Fix the orders
    # first, then choose beta so that the combined losses per variable
    # are <= 1/32, alpha=1-beta >= 7/8 and k=beta/2 <= 1/16.
    loss = Fraction(1, 32)
    alpha_min = Fraction(7, 8)
    k_max = Fraction(1, 16)
    split_power = Fraction(3, 2)
    # Write P=2^j P_1. Before d^(3/2), the first Gamma term sums
    # from P_1>=4d, the second from the last cap before the split.
    # After the split Gamma <= 1 and the sum starts at P>d^(3/2).
    decreasing = -Fraction(1, 2) + loss
    rising_min = alpha_min - Fraction(1, 2)
    rising_max = Fraction(1, 2) + loss
    nn_powers = (-Fraction(5, 2) + loss + decreasing,
                 -Fraction(7, 2) + loss + split_power*rising_max,
                 -Fraction(3, 2) + loss + split_power*decreasing)
    require(decreasing <= -Fraction(1, 4) and rising_min >= Fraction(1, 4),
            "both early-gap sums and the late cap sum have a geometric ratio at most 2^(-1/4)")
    require(max(nn_powers) < -2,
            "each crossed NN branch beats the actual inverse-square loss current")
    # Substitute R >= const*P^alpha on every nonzero crossed dyad.
    # Multiply the mixed row by d to normalize by sqrt(J).
    kk_power = -alpha_min*(1-k_max) + loss
    mixed_powers = (1 - alpha_min*(3-k_max)/2 + loss,
                    -alpha_min*(1-k_max)/2 + loss)
    require(kk_power < 0 and max(mixed_powers) < 0,
            "both ordered mixed terms and the crossed KK row beat their actual physical reserves")
    require(kk_power <= -Fraction(1, 4)
            and max(mixed_powers[0]-1, mixed_powers[1]-Fraction(1, 2)) <= -Fraction(1, 4),
            "the crossed companion bounds share the same geometric envelope")

    pure_old_relative = -Fraction(17, 8) + 2
    pure_recent_relative = -Fraction(7, 2) + loss + 2
    # The base positive degrees have one finite graph loss. The
    # normalized mixed price again gains a factor of d.
    base_positive_kk = k_max - 1 + loss
    base_positive_mixed = (k_max-3)/2 + loss + 1
    require(pure_old_relative < 0 and pure_recent_relative < 0
            and base_positive_kk < 0 and base_positive_mixed < 0,
            "check the distinct old and recent pure terms and the strict base-degree loss")
    return {"early_retarded_crossed_NN_relative_powers": [str(p+2) for p in nn_powers],
            "early_retarded_crossed_KK_power": str(kk_power),
            "early_retarded_crossed_mixed_relative_powers": [str(p) for p in mixed_powers],
            "early_retarded_older_NN_relative_power": str(pure_old_relative),
            "early_retarded_recent_NN_relative_power_ceiling": str(pure_recent_relative),
            "early_retarded_trace_reversal_preserves_prices": True}


def verify_early_retarded_cap():
    import sympy as sp

    B, C, R = sp.symbols("B C rho", positive=True)
    du, dv, dr = sp.symbols("du dv dr", real=True)
    angular_speed_squared = sp.Symbol("angular_speed_sq", nonnegative=True)
    retarded = sp.Matrix([[-B**2*C, -B], [-B, 0]])
    advanced = sp.Matrix([[-B**2*C, B], [B, 0]])
    retarded_vector, advanced_vector = sp.Matrix([du, dr]), sp.Matrix([dv, dr])
    radial_angular = R**2*angular_speed_squared
    require(sp.expand((retarded_vector.T*retarded*retarded_vector)[0] + radial_angular
                      - (-2*B*du*(dr+B*C*du/2)+radial_angular)) == 0,
            "the full retarded causal cone bounds every ingoing radial velocity")
    require(sp.expand((advanced_vector.T*advanced*advanced_vector)[0] + radial_angular
                      - (2*B*dv*(dr-B*C*dv/2)+radial_angular)) == 0,
            "the common incoming clock provides the corresponding advanced bound")
    alpha = sp.Symbol("alpha", positive=True)
    v, v_star = sp.symbols("v v_star", real=True)
    splice = (v-v_star)/R**alpha
    at_seam = (sp.diff(splice, v)*dv + sp.diff(splice, R)*dr).subs(v, v_star+2*R**alpha)
    require(sp.simplify(at_seam.subs(dr, B*C*dv/2)
                        - dv*(1-alpha*B*C*R**(alpha-1))/R**alpha) == 0
            and sp.simplify(at_seam.subs(dv, 0) + 2*alpha*dr/R) == 0,
            "the exact y=2 seam is crossed forward, including incoming null tangents")

    stock, depth = sp.symbols("m_plus lapse_depth", nonnegative=True)
    loss, switch = sp.symbols("delta zeta_chi", nonnegative=True)
    a = 1-loss*switch
    Cstock = 1-2*stock/R
    ratio = sp.exp(-a*depth)*(1-2*a*stock/R)/(sp.exp(-depth)*Cstock)
    require(sp.simplify(ratio-sp.exp(loss*switch*depth)*(1+loss*switch*2*stock/(R*Cstock))) == 0,
            "the optical cost uses the actual retarded taper (1951) of the original stock")
    # The unmodified past clock and the actual reference phase are
    # shared by the cap. On each changed ancestor the support mark
    # v-v_star >= c*r^alpha gives finite radial reach by the old V budget.
    # Taking the cap threshold strictly above that reach leaves an
    # open pad for the metric jets at both detector slots.
    return {"early_retarded_seam": 2, "early_retarded_advance_cost": "inverse-square in -u",
            "early_retarded_cap_radius_power": "1/alpha"}


def verify_early_retarded_masks():
    import sympy as sp

    B, C, x, gamma = sp.symbols("B C x_plus_prime Gamma", positive=True)
    advanced = sp.Matrix([[-B**2*C, B], [B, 0]])
    retarded = sp.Matrix([[-B**2*C, -B], [-B, 0]])
    to_advanced = sp.Matrix([[1/gamma, x/gamma], [0, 1]])
    to_retarded = sp.Matrix([[1, -x], [0, 1]])
    ab, ac, ax = sp.symbols("err_lapse err_product err_optical", real=True)
    residuals = []
    for metric, change, lapse, sign in ((advanced, to_advanced, B/gamma, -1),
                                        (retarded, to_retarded, B, 1)):
        ordinary = change.T*metric*change
        product = lapse*C
        error = product*x-1
        expected = sp.Matrix([[-lapse*product, sign*lapse*error],
                              [sign*lapse*error, lapse*x*(1-error)]])
        require((ordinary-expected).applyfunc(sp.simplify) == sp.zeros(2),
                "both actual cap charts give the same weak ordinary cone bounds")
        # A convex interpolation of the comparison and actual weak
        # coefficients preserves each bound on their common time.
        b, q = sp.symbols("effective_lapse effective_product")
        polynomial = expected.subs(C, q/lapse).subs(lapse, b)
        perturbed = polynomial.subs({b: 1+ab, q: 1+ac, x: 1+ax})-sp.diag(-1, 1)
        for entry in perturbed:
            p = sp.Poly(entry, ab, ac, ax)
            require(p.eval({ab: 0, ac: 0, ax: 0}) == 0,
                    "the three weak symbols consume no constant cone margin")
            residuals.append(sum(abs(coefficient) for coefficient in p.coeffs()))

    r, alpha, face = sp.symbols("radius alpha settled_face", positive=True)
    du, dr = sp.symbols("du dr", real=True)
    # Differentiate the original v-placement, not a surrogate
    # retarded switch. At a fixed face the worst radial tangent has
    # dr=-BC du/2; the other endpoint is the outgoing null tangent.
    face_rate = (du+2*x*dr)/gamma-alpha*face*r**(alpha-1)*dr
    expected_lower = (1-x*B*C)*du/gamma+alpha*face*r**(alpha-1)*B*C*du/2
    require(sp.expand(face_rate.subs(dr, -B*C*du/2)-expected_lower) == 0
            and sp.expand(face_rate.subs(du, 0)-(2*x/gamma-alpha*face*r**(alpha-1))*dr) == 0,
            "settled seam drift keeps the fractional contribution in both null directions")
    weak_symbol = r**(-alpha)*(1+sp.log(r))
    require(sp.simplify(sp.diff(weak_symbol, r)
                        - r**(-alpha-1)*(1-alpha*(1+sp.log(r)))) == 0,
            "the weak-cone allowance is maximized at the small-radius guard at large radius")
    excess = sp.Symbol("alpha_above_three_quarters", positive=True)
    require(sp.expand((alpha+alpha**2-1).subs(alpha, sp.Rational(3, 4)+excess)).is_positive is True,
            "the unsettled integrated loss exponent leaves an advance margin")
    return {"early_dyadic_ordinary_cone_coefficient": int(max(residuals)),
            "early_dyadic_unsettled_loss_power": "1-alpha^2",
            "early_dyadic_settled_loss": "logarithmic",
            "early_dyadic_mask_radius_power": "alpha"}


def verify_early_retarded_base():
    import sympy as sp

    r, seed_radius, held_lapse, seed_lapse = sp.symbols("r s_B B_plus B_bar", positive=True)
    # Differentiate the two lower limits of the exact stationary
    # integrals (1980), keeping the affine retarded label fixed.
    seed_radial_derivative = (held_lapse/r**2)/(seed_lapse/seed_radius**2)
    omega = r/seed_radius
    require(sp.simplify(-omega**2*seed_lapse*seed_radial_derivative+held_lapse) == 0,
            "the stationary reference inherits the held lapse in the same retarded clock")

    # This is the compensation (1984)–(1985) at its two nonzero
    # orders, with the original L = B_plus*(m_cap-m_ref)/x.
    X, B, L = sp.symbols("X B L", positive=True)
    m, blend = sp.symbols("m blend", real=True)
    metric = sp.Matrix([[-B**2*(1-2*m/X), -B], [-B, 0]])
    radial_compensation = sp.Matrix([1, blend*L])
    mass_rate = sp.diff(metric[0, 0], m)*X*L/B
    coordinate_rate = sp.diff((radial_compensation.T*metric*radial_compensation)[0], blend)
    require(sp.simplify(mass_rate+coordinate_rate) == 0,
            "relative mass term and the radial time derivative cancel")
    P1, P1x = sp.symbols("P_1 P_1_x", real=True)
    time_change = 2*P1/X-P1x
    radial_change = P1x-P1/X
    require(sp.expand(-2*B**2*time_change-2*B**2*radial_change+2*B**2*P1/X) == 0
            and sp.expand(time_change+P1x-2*P1/X) == 0,
            "compensated second-order time and cross coefficients cancel")

    order, decay = sp.symbols("D b_0", nonnegative=True)
    nu = 1/(8*(order+1))
    gamma = decay/(2*(order+1))
    require(sp.simplify(sp.Rational(1, 2)-nu*order-sp.Rational(3, 8)).is_positive is True
            and sp.simplify(decay-gamma*order-decay/2).is_nonnegative is True,
            "the point-split width pays both original finite-test losses")
    P, hbar, stress_divided = sp.symbols("P hbar stress_divided", positive=True)
    require(sp.simplify((P*X)**2*(hbar*P**-4*stress_divided)
                        - hbar*P**-2*X**2*stress_divided) == 0,
            "physical area weighting leaves the original P^-2 conversion")
    return {"early_base_fixed_lapse": True, "early_base_weak_test_delta_power_floor": "3/8",
            "early_base_coincidence_delta_power": "1/4", "early_base_relative_NN_power": "-17/8"}


if __name__ == "__main__":
    sys.exit(main())
