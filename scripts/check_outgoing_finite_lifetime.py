#!/usr/bin/env python3
"""Focused controls/model for the new outgoing receiver and finite lifetime.

Exact calculus and rational budget checks are separated from numerical
quadrature illustrations. Neither proves a moving prepared-state bound,
coupled Einstein evolution, finite global host or its Page clock.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/outgoing_finite_lifetime_v1.json"


def exact_calculus():
    x, m = sp.symbols("x M", positive=True)
    dx_du = -x/(4*m*(1+x))
    ell = sp.log(x/(1+x))
    ell_prime = sp.simplify(sp.diff(ell, x)*dx_du)
    assert ell_prime == -1/(4*m*(1+x)**2)
    ell_second = sp.simplify(sp.diff(ell_prime, x)*dx_du)
    assert ell_second == -x/(8*m*m*(1+x)**4)
    primitive = (sp.log(x)-sp.log(1+x)+1/(1+x)
                 +1/(2*(1+x)**2))
    assert sp.simplify(sp.diff(primitive, x)-1/(x*(1+x)**3)) == 0
    u = sp.symbols("u", real=True)
    ll = sp.Function("ell")(u)
    y = sp.exp(-ll/2)
    assert sp.simplify(4*sp.diff(y, u, 2)/y
                       -(sp.diff(ll, u)**2-2*sp.diff(ll, u, 2))) == 0
    z, c, h = sp.symbols("z C H", real=True, nonzero=True)
    g = -c/z-h
    schwarzian = sp.simplify(sp.diff(g, z, 3)/sp.diff(g, z)
                              -sp.Rational(3, 2)*(sp.diff(g, z, 2)/sp.diff(g, z))**2)
    assert schwarzian == 0
    # Distinguish coordinate energy from physically normalized Killing energy.
    q = sp.symbols("q", real=True)
    inverse = -c/(h+q)
    gp = sp.diff(g, z).subs(z, inverse)
    weight = -inverse/(4*m)
    assert sp.simplify(weight*gp-(h+q)/(4*m)) == 0
    # The actual tail is affine with slope ONE, not just positive slope.
    p1, u1, diary = sp.symbols("P1 U1 q_D", real=True)
    out_u = u1+diary-p1
    assert sp.simplify((p1+u-u1).subs(u, out_u)-diary) == 0
    assert sp.diff(p1+u-u1, u) == 1
    assert sp.diff(p1+2*(u-u1), u) != 1
    return {
        "old_log_derivative": str(ell_prime),
        "old_log_second_derivative": str(ell_second),
        "finite_energy_primitive_checked": True,
        "negative_flux_convexity_identity": "4*y''/y=ell'^2-2*ell'', y=exp(-ell/2)",
        "selected_double_reflection_Schwarzian": str(schwarzian),
        "occupation_Killing_weight": "(-sprime/(4*M))*gprime=(H+q)/(4*M)",
        "actual_affine_diary_inverse": "u=U1+q_D-P1, P'=1",
        "scope": "new exact calculus only, not global geometric or quantum implementability",
    }


def rational_bills():
    # Source energy and support inequalities use the constants from the
    # WRITTEN analytic proof, rather than numerical quadrature acceptance.
    assert Q(129)+2058**2 < 2**23
    assert Q(1060) < 2048
    assert 5-Q(1) == 4
    assert 5+Q(1, 250) == Q(1251, 250)
    assert Q(51, 10)-5 == Q(1, 10)
    assert Q(1, 8000) < 1
    # N_B>2^-193 and epsilon>M2^-542 price this new station, not old clocks.
    rho_exponent = 193+542+20
    assert rho_exponent == 755
    b1_exponent = 750+12+8
    assert b1_exponent < 800
    error_exp = 1610-4096
    assert error_exp == -2486
    assert (2000+error_exp)//2 == -243
    instant_exp = 80+193+2*542
    assert instant_exp < 1360
    assert 1360+8-4096//2 == -680
    # Use the note's sharper <2^-688 coefficient after its displayed
    # constants; this independent looser bound ALSO pays the chosen margin.
    assert -680+960//2+100 < -80
    # Use the new stronger station bound from x>=z/(1+z), rather
    # than incorrectly promoting the older coarse 7rho/256 bound.
    assert Q(7, 64)/(1+Q(1, 4000)) > Q(1, 32)
    assert 6**2 > 32  # F_B>rho/32 gives N_B>sqrt(rho)/6.
    return {
        "analytic_vacuum_energy_numerator_bound": "129+2058^2<2^23",
        "diary_affine_support_left_offset_M": ["4", "1251/250"],
        "diary_affine_support_width_M": "1/10",
        "proper_sensor_radius_lower": "rho_B>M*2^-755",
        "stationary_error_energy_upper": "2^-2486/M at lambda*M=2^4096",
        "conditional_integrated_RMS": "<2^-243 IF actual K_*/M<=2^2000",
        "independent_looser_SUM_price": "2^-680*sqrt(K_*/M)*2^100; <2^-80 IF K_*/M<=2^960",
        "actual_K_star_proved": False,
        "source_reference_moment_condition_proved_by_this_check": False,
    }


def numerical_source():
    """A reproducible quadrature illustration, explicitly not an enclosure."""
    mp.mp.dps = 70
    bump = lambda z: mp.exp(-1/(1-z*z)) if abs(z) < 1 else mp.mpf(0)
    normal = mp.quad(bump, [-1, 0, 1])
    assert 0 < normal < 1
    c = 1/normal

    @lru_cache(None)
    def row(tq):
        t = mp.mpf(tq.numerator)/tq.denominator
        z = 2*t-1
        if tq == 0:
            chi, cp, cpp = mp.mpf(1), mp.mpf(0), mp.mpf(0)
        elif tq == 1:
            chi, cp, cpp = mp.mpf(0), mp.mpf(0), mp.mpf(0)
        else:
            az = abs(z)
            tail = c*mp.quad(bump, [az, (az+1)/2, 1])
            chi = tail if t >= mp.mpf(".5") else 1-tail
            eta = c*bump(z)
            eta_prime = -2*z*eta/(1-z*z)**2
            cp, cpp = -2*eta, -4*eta_prime
        xx = mp.lambertw(mp.exp(-(2048+t)/4))
        l0 = mp.log(xx/(1+xx))
        l0p = -1/(4*(1+xx)**2)
        l0pp = -xx/(8*(1+xx)**4)
        ll = chi*l0
        lp = cp*l0+chi*l0p
        lpp = cpp*l0+2*cp*l0p+chi*l0pp
        derivative = mp.exp(ll)
        assert 0 <= chi <= 1 and 0 < derivative <= 1
        return derivative, lp*lp, lp*lp-2*lpp, -ll

    def simpson(n, index):
        result = row(Q(0))[index]+row(Q(1))[index]
        for k in range(1, n):
            result += (4 if k % 2 else 2)*row(Q(k, n))[index]
        return result/(3*n)

    xx0 = mp.lambertw(mp.exp(-512))
    old_energy = (mp.log((1+xx0)/xx0)-1/(1+xx0)-1/(2*(1+xx0)**2))/4
    grids = []
    raw = []
    for n in [96, 192]:
        p1 = -4*xx0+simpson(n, 0)
        energy = old_energy+simpson(n, 1)
        samples = [(row(Q(k, n))[2], Q(k, n)) for k in range(n+1)]
        low, where = min(samples)
        assert -mp.mpf(1)/250 < p1 < 1
        assert energy < 2**23 and low < 0
        raw.append((p1, energy))
        grids.append({
            "panels": n,
            "P1_minus_pH_over_M": mp.nstr(p1, 20),
            "vacuum_energy_times_48piM_over_c_hbar": mp.nstr(energy, 20),
            "sampled_min_flux_times_48piM2_over_c_hbar": mp.nstr(low, 20),
            "sampled_min_transition_fraction": str(where),
            "diary_out_left_minus_pH_over_M": mp.nstr(2049+5-p1, 20),
        })
    assert abs(raw[1][0]-raw[0][0]) < mp.mpf(".001")
    assert abs(raw[1][1]-raw[0][1]) < mp.mpf(".001")*raw[1][1]
    return {
        "status": "numerical illustration; NOT rigorous interval quadrature",
        "normalized_units": "M=1,pH=0; original U0=2048,U1=2049",
        "decimal_precision": 70,
        "cutoff": "fixed normalized exp[-1/(1-z^2)] bump from the source proof",
        "grids": grids,
        "analytic_energy_and_negative_flux_proof": "FiniteLifetimeSourceReturn.md, independent of these samples",
        "entropy_scope": "vacuum conformal excess only; no original finite-host Renyi/Page clock",
    }


def joint_receiver_timing():
    # All times below are divided by M. These are the actual independently
    # derived A T, B v and central proper clocks; they are not equated.
    r_outer, mu, vh_lower = Q(1, 1000), Q(1, 10000), Q(28)
    a_passes = [(4*r_outer, 5*r_outer),
                (8*r_outer, 9*r_outer), (12*r_outer, 13*r_outer)]
    assert all(end-start < 4*r_outer for start, end in a_passes)
    assert Q(7, 2)*r_outer > 3*r_outer
    assert Q(7, 2)*r_outer < 4*r_outer
    # A two-reflection source-label translation and complete stored slice.
    aa, rr = sp.symbols("a R", positive=True)
    stored_label = aa+4*rr
    assert sp.simplify(stored_label-4*rr-aa) == 0
    stored_X = sp.Rational(7, 2)*rr-stored_label
    assert stored_X.subs(aa, rr) == -sp.Rational(3, 2)*rr
    assert stored_X.subs(aa, 0) == -rr/2
    b_last = 12*mu+16*r_outer/vh_lower
    assert b_last < 2*r_outer
    b_width = 4*r_outer/(vh_lower+3*r_outer)
    b_roundtrip_lower = 4*mu/(1+mu)
    assert b_width < r_outer/7 < b_roundtrip_lower
    # The exact specified conditional local-control programme (22)--(24).
    controls = Q(2000, 10**8)+Q(1000, 10**8)+Q(100, 10**8)+Q(10, 10**8)+Q(1, 10000)
    assert controls == Q(1311, 10**7) < Q(132, 10**6) < Q(1, 5000)
    rotation = Q(1, 100000)
    a_end = 14*r_outer+rotation+controls
    b_end = 2*r_outer+rotation+controls
    assert a_end < Q(1421, 100000) < Q(1, 40)
    assert b_end < Q(221, 100000) < Q(1, 400)
    assert Q(1, 40)*8 == Q(1, 5)
    assert Q(1, 400)*Q(13, 6) == Q(13, 2400) < Q(1, 5)
    assert Q(1, 5)+Q(1, 100) == Q(21, 100) < Q(1, 3)
    # New field/control resolutions have an actual retarded buffer.
    epsilon_over_r, rho_over_r = Q(1, 2**164), Q(1, 2**172)
    assert epsilon_over_r+18*rho_over_r < Q(1, 200)
    # sqrt(eps/r)=d0/4 and sqrt(128rho/r)=d0/sqrt32.
    assert Q(1, 4)+Q(1, 4) < 1  # 1/sqrt32<1/4, strict.
    assert Q(1, 32) < Q(1, 16)
    access = Q(12*17**12, 2**80)
    assert access < Q(1, 250)
    assert Q(22, 7000) < Q(1, 250)  # pi/1000<22/7000.
    source = Q(1199, 1620)
    assert source-Q(3, 250) > Q(7, 10)
    assert source-Q(10, 250) == Q(7, 10)+Q(1, 8100)
    return {
        "A_complete_T_window_outer_enclosures_over_M": [[str(a), str(b)] for a, b in a_passes],
        "B_last_access_advanced_offset_over_M_upper": str(b_last),
        "local_control_time_over_M": str(controls),
        "A_records_T_over_M_upper": str(a_end),
        "B_records_advanced_offset_over_M_upper": str(b_end),
        "central_final_proper_tau_over_M_upper": "21/100<1/3",
        "A_lapse": "1<=N_A<3/2", "B_lapse": "sqrt(F_B)",
        "new_six_SUM_full_reference_bound": str(access),
        "new_ideal_declared_model_error_allowance_used": "<3/250",
        "additional_physical_error_allowance_available": "7/250 within total1/25",
        "accepted_fine_quantum_instrument": "carried; not rerun or replaced by binary NO branch",
        "scope": "derived signed-core ideal-field chronology plus explicitly conditional coordinate-control resources; finitewall/preparation/calibration/message errors not proved",
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = {
        "schema": "bh-outgoing-finite-lifetime-v1", "milestone": "P9.SMOOTHNESS",
        "milestone_accepted": False,
        "exact_calculus": exact_calculus(), "rational_bills": rational_bills(),
        "numerical_source_illustration": numerical_source(),
        "joint_receiver_timing": joint_receiver_timing(),
        "source_hashes": {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in [
            "scripts/check_outgoing_finite_lifetime.py",
            "review/work/P9_SMOOTHNESS/FiniteLifetimeSourceReturn.md",
            "review/work/P9_SMOOTHNESS/OutgoingCaptureFieldBudget.md",
            "review/work/P9_SMOOTHNESS/JointOutgoingInfallingReceiverReturn.md",
        ]},
        "not_proved": ["actual moving-wall prepared covariance", "coupled gravitational source",
                       "global event-horizon ownership", "finite native host and its Page time"],
    }
    result = json.dumps(data, indent=2, sort_keys=True)+"\n"
    if args.write:
        CERT.write_text(result)
    else:
        assert CERT.read_text() == result
    print(json.dumps({"result": "pass", "certificate": str(CERT.relative_to(ROOT)),
                      "scope": "new exact calculus/budgets plus labeled numerical source illustration",
                      "certificate_sha256": hashlib.sha256(result.encode()).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
