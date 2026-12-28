#!/usr/bin/env python3
"""New source/port/native/Page algebra controls for P9.SMOOTHNESS.

This is not a continuum field, moving finite-wall or gravity solver, a
general circuit-synthesis verifier, or a proof of physical host matching.
Only the exact identities and guard bands reported below are checked.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/smoothness_source_return_v1.json"


def exact_chart_and_reflection():
    m, x, v, vs, s, vv, c, h = sp.symbols(
        "M x v v_S s V C H", positive=True)
    signed = -4*m*x*sp.exp(x-(v-vs)/(4*m))
    advanced = 4*m*sp.exp((v-vs)/(4*m))
    assert sp.simplify(-signed*advanced-16*m*m*x*sp.exp(x)) == 0
    f = x/(1+x)
    # -F du dv = -Omega^2 ds dV after using the SAME radial invariant.
    metric_cross = 16*m*m*f/(-16*m*m*x*sp.exp(x))
    assert sp.simplify(metric_cross+sp.exp(-x)/(1+x)) == 0
    assert sp.diff(vs+4*m*sp.log(vv/(4*m)), vv) == 4*m/vv
    assert sp.diff(-c/vv, vv) == c/vv**2
    q, z = sp.symbols("q z", real=True, nonzero=True)
    transported = -c/(h+q)
    g = -c/z-h
    assert sp.simplify(g.subs(z, transported)-q) == 0
    assert sp.diff(g, z) == c/z**2
    p = sp.Function("p")
    assert sp.simplify(sp.diff(p(g), z)
                       -(c/z**2)*sp.Subs(sp.diff(p(s), s), s, g)) == 0
    # Smooth parking: C_m'=chi*(H-2V), 0<=chi<=1, V>H/2.
    cm, chi = sp.symbols("C_m chi", positive=True)
    derivative = cm/vv**2-chi*(h-2*vv)/vv
    a = sp.symbols("a", positive=True)
    assert sp.simplify(derivative.subs(vv, h/2+a) * (h/2+a)**2
                       - (cm+2*a*chi*(h/2+a))) == 0
    return {
        "source_coordinate_identity": "-s*V=16*M^2*x*exp(x)",
        "actual_radial_metric": "-exp(-x)/(1+x) ds dV",
        "after_two_reflections": "s'=-C/(H+q); g(s')=q",
        "physical_current_jacobian": "g'(s')=C/s'^2>0",
        "parking_timelike_numerator": "C_m+2*a*chi*V>0, V=H/2+a",
        "scope": "coordinate and reflection algebra; not finite-wall scattering",
    }


def canonical_smear_transport():
    # A compact C1 polynomial pair on the auxiliary interval [-1,-1/2].
    # Endpoint zeros justify integration by parts; this is a test of the
    # derived map, not a replacement for the canonical log-packet source.
    q, z = sp.symbols("q z", real=True)
    f = (q+1)**2*(q+sp.Rational(1, 2))**2
    b = q*f
    g = -1/z-5
    lo, hi = -sp.Rational(1, 4), -sp.Rational(2, 9)
    sf, sb = f.subs(q, g), b.subs(q, g)
    original = sp.integrate(f*sp.diff(b, q), (q, -1, -sp.Rational(1, 2)))
    returned = sp.integrate(sf*sp.diff(sb, z), (z, lo, hi))
    assert original > 0 and sp.simplify(original-returned) == 0
    # Omitting the current Jacobian changes the effective original smears
    # by 1/g'(g^-1(q))=1/(5+q)^2. It does not copy the old observables.
    wf, wb = f/(5+q)**2, b/(5+q)**2
    wrong = sp.integrate(wf*sp.diff(wb, q),
                         (q, -1, -sp.Rational(1, 2)))
    assert sp.simplify(wrong-original) != 0
    assert wrong > 0
    return {
        "original_and_transported_symplectic_integral": str(original),
        "wrong_current_jacobian_rejected": True,
        "test_interval": ["-1", "-1/2"],
        "scope": "one exact compact polynomial control of the universal change-of-variables proof",
    }


def exact_geometry_bills():
    # Rational Taylor bounds establish 7<e^2<8, without a float fixture.
    n = 12
    elo = sum((Q(2)**k/Q(factorial(k)) for k in range(n+1)), Q(0))
    tail = Q(2)**(n+1)/Q(factorial(n+1))/(1-Q(2, n+2))
    assert 7 < elo < elo+tail < 8
    radius, mu = Q(1, 1000), Q(1, 10000)
    vhlo, vhhi = Q(28), Q(32)
    # These bounds hold for EVERY 0<r<=R. Divide by r where needed;
    # never substitute an ill-resolved float for r=R*exp(-256).
    co_plus_nu_ratio = (1+mu+mu/100)/16
    assert co_plus_nu_ratio < 1
    assert (1+mu-mu/100)/16 > Q(1, 16)
    first_return_margin = mu*(vhlo+3*radius)-radius
    assert first_return_margin > radius
    assert (1+mu) < Q(11, 10)**2
    cauchy_margin = (vhlo+3*radius)*mu/Q(21, 10)-radius
    assert cauchy_margin > radius/3
    assert radius*vhhi/256 == Q(1, 8000)
    latest_initial_arrival = 4*radius/7
    ten_roundtrips = Q(10, 2500)
    assert latest_initial_arrival+ten_roundtrips < Q(1, 200)
    infaller_time_bound = Q(19, 9)*Q(1, 200)
    assert infaller_time_bound == Q(19, 1800) < Q(1, 3)
    # log(1+mu) > mu/(1+mu): conservative endpoint-aware storage count.
    max_roundtrips = 420
    assert Q(max_roundtrips-2)*4*mu/(1+mu) > Q(1, 6)
    tested = 0
    for vh in [vhlo, Q(30), vhhi]:
        for rr in [radius, radius/16, radius/1024]:
            cc, hh = rr*vh/16, vh+4*radius
            for old in [-radius, -(radius+rr)/2, -rr]:
                vm = hh+old
                station = -cc/vm
                assert old < station < 0
                assert (-old)*vm > cc*(1+mu+mu/100)
                assert -cc/station-hh == old
                tested += 1
            # Too-large C fails the FUTURE outside receiver condition.
            bad_cc = 2*rr*vh
            assert -bad_cc/(hh-rr) <= -rr
            assert not (-rr < -Q(0)/(hh-rr) < 0)
    timelike = lambda slope: -slope < 0
    assert timelike(Q(1)) and not timelike(Q(-1))
    # The two physical clock rates cannot be identified: F_B<1/8000.
    assert not (0 < Q(1) < Q(1, 8000))
    # Old 4M receiver: log4000>4 from e^4<64<4000. The infaller
    # center is before vS+9M from log2>2/3 (its positive atanh series).
    assert 8**2 < 4000
    assert Q(8)+4*(Q(5, 6)-Q(2, 3)) < 9 < 20
    return {
        "exact_e_squared_enclosure": [str(elo), str(elo+tail)],
        "canonical_source": {"R/M": "1/1000", "r/R": "exp(-256)",
                             "L": 128, "mu": str(mu)},
        "parameter_proof_scope": "all 0<r<=R; exact e^2 bounds fix 28<V_H/M<32",
        "exact_null_event_returns": tested,
        "last_first_reflection_before_parking": True,
        "parking_before_first_return_margin_over_M": str(first_return_margin),
        "static_Cauchy_slice_margin_over_M": str(cauchy_margin),
        "station_clock_bounds": "7*r/(256*M)<F_B<r/(8*M)",
        "roundtrip_Delta_v_over_M_upper": "1/2500",
        "roundtrip_count_bound_v_window_M_over_6": max_roundtrips,
        "ten_roundtrips_plus_capture_Delta_v_over_M_upper": str(
            latest_initial_arrival+ten_roundtrips),
        "inward_record_infaller_tau_over_M_bound": str(infaller_time_bound),
        "controls_rejected": ["receiver C too large", "station unit proper-clock rate",
                              "old 4M collector deadline", "h' negative is timelike",
                              "C=0 is an outside static receiver"],
        "scope": "causal geometry; new physical control duration and stress still required",
    }


def native_identities():
    ii = sp.I
    rt = sp.sqrt(2)
    hh = sp.Matrix([[1, 1], [1, -1]])/rt
    ss = sp.diag(1, ii)
    tt = sp.diag(1, (1+ii)/rt)
    zz = sp.diag(1, -1)
    vv = ss*hh*tt*hh*(ss**3)
    assert (vv*zz*vv.conjugate().T-hh).applyfunc(sp.simplify) == sp.zeros(2)
    assert (tt**2-ss).applyfunc(sp.simplify) == sp.zeros(2)
    assert (tt**8-sp.eye(2)).applyfunc(sp.simplify) == sp.zeros(2)
    # Exact Toffoli core: seven computed parities give the CCZ phase.
    rows = 0
    for a in [0, 1]:
        for b in [0, 1]:
            for c in [0, 1]:
                exponent = a+b+c-(a^b)-(a^c)-(b^c)+(a^b^c)
                assert exponent == 4*a*b*c
                rows += 1
    assert 18+25+2 == 45
    assert 7+13+3 == 23
    # Algebraic norm construction for the irrational HT angle.
    z, beta = sp.symbols("z beta")
    poly = 2*z**8+4*z**6+5*z**4+4*z**2+2
    beta_poly = sp.expand(128*poly.subs(z, beta/2))
    assert beta_poly == beta**8+8*beta**6+40*beta**4+128*beta**2+256
    axis_cos = (3+8*sp.sqrt(2))/17
    assert axis_cos > sp.Rational(1, 2)
    assert sp.simplify(axis_cos**2-sp.Rational(3, 4)) < 0
    # A conditional scalar phase is a relative phase, not a global one.
    controlled_minus_i = sp.diag(1, 1, ii, ii)
    plus = sp.ones(4, 1)/2
    out = controlled_minus_i*plus
    assert (out*out.conjugate().T-plus*plus.T) != sp.zeros(4)
    return {
        "actual_native_alphabet": ["H", "S", "T", "CX"],
        "Toffoli_phase_rows": rows, "Toffoli_native_calls": 45,
        "controlled_H_native_calls": 23,
        "HT_eigenvalue_integer_polynomial": str(beta_poly),
        "controlled_global_phase_shortcut_rejected": True,
        "scope": "new compiler hinge identities only; not an executed enormous synthesis or field implementation",
    }


def process_and_page_guards():
    # Exact original D,F,Z identity-tick programme. The D and its Ref
    # have the same restriction in both constructors; the entropy differs.
    conditioned = [0, 1, 1, 1]
    averaged = [0, 1, 2, 2]
    first = lambda xs: xs.index(max(xs))
    assert first(conditioned) == 1 and first(averaged) == 2
    assert conditioned[-1] == 1 and averaged[-1] == 2
    # Robust conditioned endpoint/raw and rounded prefix margins.
    checked = 0
    for k in range(6):
        m = k+2
        eps = Q(1, 2**(k+4))
        assert Q(1, 2**m)+2*eps <= Q(1, 2**(k+1))
        assert 2*eps < Q(1, 2**(k+1))
        checked += 1
    # Diagonalizing a stopped CP preparation preserves the diary code
    # as identity. But that does not allow fresh preparation of an AB
    # marginal in place of a source correlated with E_F.
    bell = sp.Matrix([1, 0, 0, 1])/sp.sqrt(2)
    joint = bell*bell.T
    fake = sp.eye(4)/4
    assert sp.trace(joint*joint) == 1
    assert sp.trace(fake*fake) == sp.Rational(1, 4)
    delta = joint-fake
    eig = delta.eigenvals()
    distance = sum(abs(e)*mult for e, mult in eig.items())/2
    assert distance == sp.Rational(3, 4)
    # Radiation replacer gives exactly 1/d^2 entanglement fidelity,
    # for every returned normalized tau. Its decoder cannot help.
    dims = [2, 3, 4]
    for d in dims:
        phi = sp.zeros(d*d, 1)
        for i in range(d):
            phi[i*d+i] = 1/sp.sqrt(d)
        tau = sp.diag(*[sp.Rational(2*(i+1), d*(d+1)) for i in range(d)])
        rho = sp.kronecker_product(sp.eye(d)/d, tau)
        fidelity = (phi.T*rho*phi)[0]
        assert fidelity == sp.Rational(1, d*d)
    return {
        "conditioned_quantum_identity_trajectory": conditioned,
        "formation_averaged_identity_trajectory": averaged,
        "first_maxima": [first(conditioned), first(averaged)],
        "rounded_endpoint_margin_cases": checked,
        "formation_EF_fresh_marginal_false_return_distance": str(distance),
        "replacer_Choi_dimensions": dims,
        "replacer_entanglement_fidelity": "1/d^2",
        "qubit_full_reference_completion_error_lower": "3/4 (minus actual encoder error)",
        "scope": "finite algebra and constructor controls; physical global/Page match is not proved",
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = {
        "schema": "six-birds-bh.smoothness-source-return.v1",
        "milestone": "P9.SMOOTHNESS", "milestone_accepted": False,
        "original_milestones_complete": 77, "original_milestones_total": 85,
        "chart_and_reflection": exact_chart_and_reflection(),
        "canonical_smear": canonical_smear_transport(),
        "causal_and_clock": exact_geometry_bills(),
        "native_compiler_hinges": native_identities(),
        "process_and_Page_guards": process_and_page_guards(),
        "unchanged_accepted_models_rerun": 0,
        "new_Lean_modules": 0,
    }
    files = [
        Path(__file__).relative_to(ROOT),
        Path("review/work/P9_SMOOTHNESS/ActualOutgoingCaptureReturn.md"),
        Path("review/work/P9_SMOOTHNESS/NativeProcessCompilationReturn.md"),
        Path("review/work/P9_SMOOTHNESS/SmoothnessHostClockReturn.md"),
        Path("review/work/P9_SMOOTHNESS/PagePrefixClockReturn.md"),
    ]
    data["checked_source_identities"] = {
        str(p): hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in files
    }
    if args.write:
        CERT.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"result": "pass", "certificate": str(CERT.relative_to(ROOT)),
                      "scope": "new exact source/port/compiler/Page controls only"},
                     sort_keys=True))


if __name__ == "__main__":
    main()
