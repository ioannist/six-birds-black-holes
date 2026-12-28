#!/usr/bin/env python3
"""Focused exact checks for the actual preparation's higher-jet return.

Checks profile derivative envelopes, the finite material bootstrap bill,
restored layer and threshold coefficients, and the covariant Euclidean
carrier used by the new dressed-vacuum construction. This is not a proof
interpreter for the continuum estimates or a semiclassical solver.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import comb, factorial
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/prepared_source_jets_v1.json"
SOURCES = [
    "review/work/P9_SMOOTHNESS/FlatPreparedSourceJetReturn.md",
    "review/work/P9_SMOOTHNESS/ConformalMaterialRegionResponse.md",
    "review/work/P9_SMOOTHNESS/ActualPreparedSourceMetricReturn.md",
    "review/work/P9_SMOOTHNESS/DressedOpticalVacuumReturn.md",
    "scripts/check_prepared_source_jets.py",
]


def exp_upper(x, n=48):
    total = sum((x**j / factorial(j) for j in range(n)), Q(0))
    return total + x**n / factorial(n) / (1 - x / Q(n + 1))


def profile_envelopes():
    assert exp_upper(Q(4, 3)) < 4
    assert exp_upper(Q(2)) < 8
    x, u = sp.symbols("x u")
    poly = sp.Integer(1)
    rows = []
    for j in range(17):
        terms = sp.Poly(poly, x, u).terms()
        coefficient_sum = sum(
            (Q(abs(int(c)), 4**degrees[0]) for degrees, c in terms), Q(0)
        )
        assert coefficient_sum <= 2 ** (10 * j) * factorial(j)
        maximum = 1 if j == 0 else (2 * j) ** (2 * j)
        envelope = 16 * coefficient_sum * maximum
        assert envelope < 2**1024
        rows.append({"order": j, "terms": len(terms),
                     "normalised_sup_bound_binary_bits":
                     envelope.numerator.bit_length()})
        # d^j exp(-1/u(x)) = exp(-1/u) u^(-2j) poly_j(x,u),
        # with u(x)=1-16x^2. This independently computes its coefficients.
        up = -32 * x
        poly = sp.expand(up * poly - 2*j*u*up*poly
                         + u*u*(sp.diff(poly, x)+up*sp.diff(poly, u)))

    # f(t)=exp(-1/t): bound every derivative term z^n exp(-z)
    # by n^n, z=1/t. Quotient recursion prices the actual smooth step.
    z = sp.symbols("z")
    poly = sp.Integer(1)
    f_bounds = []
    for j in range(17):
        bound = sum(abs(int(c)) * (n[0]**n[0] if n[0] else 1)
                    for n, c in sp.Poly(poly, z).terms())
        f_bounds.append(bound)
        poly = sp.expand(z*z*(poly-sp.diff(poly, z)))
    inverse = [Q(8)]
    for n in range(1, 17):
        inverse.append(8 * sum(comb(n, k)*2*f_bounds[k]*inverse[n-k]
                               for k in range(1, n+1)))
    step = [sum(comb(n, k)*f_bounds[k]*inverse[n-k]
                for k in range(n+1)) for n in range(17)]
    edge = [2**n * sum(comb(n, k)*step[k]*step[n-k]
                      for k in range(n+1)) for n in range(17)]
    assert all(v < 2**16384 for v in edge)
    p_log2 = 2**20
    reference_log2 = 4096 + 12*20000 + 1024 + 2*16384
    assert reference_log2 < p_log2
    return {"bump_orders": rows,
            "body_edge_orders_checked": len(edge),
            "largest_body_edge_bound_binary_bits":
                max(v.numerator.bit_length() for v in edge),
            "reference_jet_log2_bound": reference_log2,
            "P_log2": p_log2}


def source_bills():
    e = [1]
    for _ in range(4):
        e.append(1024*(1+e[-1]))
    assert e[-1] < 2**42
    assert e[-1]*2**20 < 2**62
    # All four actual beta losses, and the force-composition degree.
    betas = [str(Q(1, 2**(j+1))) for j in range(5)]
    degrees = [(2*k+4)*(k+3)+(k+2)+4 for k in (1, 3, 5, 7)]
    assert max(degrees) == 193 < 1024
    assert 20*((1 << 20)+(1 << 62)) < 1 << 68
    source_log2 = 12*(1 << 68)+64*(1 << 20)+300000+256
    assert source_log2 < 1 << 75 < 1 << 80
    # Compare binary logarithms only: never construct 2^(2^80) or exp(2^200).
    assert (1 << 80)+(1 << 20)+1024 < 1 << 90
    assert (1 << 90) < (1 << 199)
    assert (1 << 80)+110 < (1 << 199)
    assert (1 << 199) > 1000
    assert Q(1, 2**1000) < Q(1, 128)
    assert Q(1, 2**1000) < Q(1, 2**28)
    assert 300000 > 200000 + 20012 + 3
    return {"material_bootstrap_exponents_base_P": e,
            "material_Holder_exponents": betas,
            "force_polynomial_degrees": degrees,
            "material_C9_log2_bound": "2^62",
            "advected_V_C8_log2_bound": "2^68",
            "source_H4_H6_log2_bound": "2^80",
            "AF_metric_prefactor_log2_bound": "2^90",
            "canonical_M_log": "2^200",
            "AF5_and_B0_upper": "exp(-2^199) < 2^-1000",
            "AF5_threshold": "1/128", "B0_threshold": "2^-28"}


def analytic_normalizations():
    pi = sp.pi
    diameter, mu = sp.symbols("D mu", positive=True)
    def c(n):
        return sp.gamma(n-sp.Rational(3, 2))/((4*pi)**sp.Rational(3, 2)
                                               * sp.gamma(n))
    f2 = diameter**2*(1/(8*pi)+c(3)/2)
    h3 = diameter**2*(1/(48*pi)+c(4)/2)
    assert sp.simplify(f2/(2*pi)-9*diameter**2/(128*pi**2)) == 0
    assert sp.simplify(h3/pi-11*diameter**2/(384*pi**2)) == 0
    assert sp.simplify(c(3)-1/(32*pi)) == 0
    assert sp.simplify(c(4)-1/(64*pi)) == 0
    # Differentiating the split point in the actual restored second kinetic
    # insertion cancels its fixed local logarithm. Omitting it does not.
    split_derivative = 1/(32*pi**2*diameter)
    restoration = sp.log(2/(mu*diameter))/(32*pi**2)
    assert sp.simplify(split_derivative+sp.diff(restoration, diameter)) == 0
    assert split_derivative != 0
    # The metric-source Holder multiplier's radial integral has an explicit
    # finite bound, using 2<e<3, gamma>1/480, D>=719/720.
    multiplier_bound = Q(9, 2)*Q(720, 719)**2+Q(480**2, 32)
    assert multiplier_bound < 2**18
    assert 2*480 < 2**12
    # The complete mixed Wick-square vertex has a REAL output-threshold log.
    P, Qv, Kv = sp.symbols("P Q K", positive=True)
    pq = (Kv-P-Qv)/2
    overall_scale_log = (P+Qv+Kv)/64-(P+Qv)/96-Kv/48+pq/96
    assert sp.simplify(overall_scale_log) == 0
    threshold = (sp.Rational(1, 288)+sp.Rational(1, 96))/2
    assert threshold == sp.Rational(1, 144)
    # Covariant combined-anomaly contact, not a frequency-cutoff guess.
    assert -3*Q(1, 288) == -Q(1, 96)
    # Frequency Gaussian factors for the actual covariant 4D heat fiber.
    t, kappa = sp.symbols("t kappa", positive=True)
    heat3 = (4*pi*t)**(-sp.Rational(3, 2))
    i0 = sp.integrate(sp.exp(-t*kappa*kappa), (kappa, 0, sp.oo))
    i2 = sp.integrate(kappa*kappa*sp.exp(-t*kappa*kappa),
                      (kappa, 0, sp.oo))
    assert sp.simplify(heat3*i0-1/(16*pi*t*t)) == 0
    assert sp.simplify(heat3*i2-1/(32*pi*t**3)) == 0
    # The Dini split at t=4/z^2 has no unpriced sixth derivative.
    assert sp.simplify(sp.integrate(t**(-sp.Rational(1, 2)),
                                    (t, 0, 1))-2) == 0
    assert 6*12**3*factorial(3) < 2**20
    assert Q(1, 1)-Q(1, 120*3*2) == Q(719, 720)
    return {"positive_chain_f3_coefficient": "9/(128*pi^2)",
            "positive_chain_P3_coefficient": "11/(384*pi^2)",
            "P2_split_and_restoration_derivative_cancel": True,
            "optical_Holder_integral_bound": str(multiplier_bound),
            "Wick_square_overall_scale_log": "0",
            "Wick_square_output_log_coefficient": "hbar*P/(144*pi^2)",
            "first_Born_conformal_contact": "hbar/(288*pi^2)",
            "integrated_heat_frequencies": ["1/(16*pi*t^2)",
                                             "1/(32*pi*t^3)"],
            "fourth_derivative_Dini_split": True,
            "bridge_sixth_moment_envelope": 6*12**3*factorial(3)}


def actual_euclidean_and_resolvent():
    r, t, h, ell = sp.symbols("r t h ell", real=True)
    a = sp.Function("a")(r)
    v = sp.Function("v")(t, r)
    w = sp.exp(-a/2)*v
    lap = lambda f: sp.diff(f, r, 2)+2*sp.diff(f, r)/r
    covariant = (-sp.exp(-2*a)*sp.diff(w, t, 2)-lap(w)
                 -sp.diff(a, r)*sp.diff(w, r)
                 -(lap(a)+sp.diff(a, r)**2)*w/3)
    actual = sp.simplify(sp.exp(a/2)*covariant)
    expected = (-sp.exp(-2*a)*sp.diff(v, t, 2)-lap(v)
                +(lap(a)/6-sp.diff(a, r)**2/12)*v)
    assert sp.simplify(actual-expected) == 0
    # Off-diagonal derivatives need the actual ordered words/seagull.
    base = sp.Matrix([[4, 1, 0], [1, 5, 1], [0, 1, 3]])
    first = sp.diag(1, -1, 2)
    second = sp.Matrix([[1, 1, 0], [1, 0, 1], [0, 1, -1]])
    cross = sp.diag(1, 2, 3)
    inv = (base+h*first+ell*second+h*ell*cross).inv()
    mixed = inv.diff(h, ell).subs({h: 0, ell: 0})
    rr = base.inv()
    ordered = rr*first*rr*second*rr+rr*second*rr*first*rr-rr*cross*rr
    assert mixed == ordered
    assert mixed != rr*first*rr*second*rr
    assert mixed != ordered+rr*cross*rr
    return {"covariant_U4_fiber": True,
            "mixed_inverse_entries_checked": 9,
            "ordered_terms_required": 2, "seagull_required": True}


def result():
    return {"schema": "bh-prepared-source-jets-v1",
            "scope": "Exact profile/finite-bootstrap and source/heat normalization "
                     "checks. Continuum regularity, renormalized estimates and "
                     "nonlinear gravity are not inferred from this certificate.",
            "profiles": profile_envelopes(), "source_bills": source_bills(),
            "normalizations": analytic_normalizations(),
            "new_operator_identities": actual_euclidean_and_resolvent(),
            "source_hashes": {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
                              for p in SOURCES},
            "nonlinear_Einstein_solution": False,
            "milestone_accepted": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    payload = result()
    encoded = (json.dumps(payload, sort_keys=True, indent=2)+"\n").encode()
    if args.write:
        CERT.write_bytes(encoded)
    else:
        assert CERT.read_bytes() == encoded, "certificate differs from current exact checks"
    print("PASS: 17 bump/17 edge orders, four material bootstrap steps, "
          "restored source/mixed/heat normalizations and covariant U4/9 resolvent entries.")
    print("Scope: mathematical source applicability; nonlinear coupled preparation remains open.")
    print("certificate_sha256="+hashlib.sha256(encoded).hexdigest())


if __name__ == "__main__":
    main()
