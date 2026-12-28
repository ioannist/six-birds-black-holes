#!/usr/bin/env python3
"""Exact finite parameters of the prescribed two-station comparison.

The field current estimates are external. This checks the actual packet
and the entire scalar calculation from those estimates to StoppedPacket,
StoppedClock and StoppedNormalComparison. No large mesh is enumerated.
"""
from fractions import Fraction as Q

import sympy as sp

from check_matched_source_rows import spline
from check_smoothness_pulse import log_bounds, pi_bounds


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def envelope():
    # The canonical spline on [−1,1] is symmetric. On each positive
    # piece certify polynomial range by the endpoints and all critical
    # points. Scale to y by y/128 after finding the three suprema.
    x = sp.Symbol("x")
    pieces = ((0, sp.S.Half, sp.Rational(2, 3) - 4*x**2 + 4*x**3),
              (sp.S.Half, 1, 4*(1-x)**3/3))
    sup = []
    for j in range(3):
        values = []
        for a, b, p in pieces:
            f = p.diff(x, j)
            roots = sp.polys.polytools.Poly(f.diff(x), x).all_roots()
            points = [a, b] + [u for u in roots if u.is_real and a < u < b]
            values.extend(abs(f.subs(x, u)) for u in points)
        sup.append(Q(str(max(values))))
    require(sup == [Q(2, 3), Q(4, 3), 8], "derivative maxima")
    mass, derivative, _ = spline()
    require(Q(derivative)/Q(mass) == Q(840, 151), "StoppedPacket variance")
    return Q(mass), sup


def fixed(n=2**386 + 1, q=1000, mesh_power=16):
    mass, (b0, b1, b2) = envelope()
    pi0, pi1 = pi_bounds()
    lo, hi = log_bounds(3)
    w0, w1 = lo/pi1, hi/pi0
    require(3 < pi0 < pi1 and Q(1, 4) < w0 < w1 < Q(2, 5), "frequency")
    length = 128
    norm2 = 4/(w0*length*mass)
    second = b2/length**2 + (1+2*w1)*b1/length + (w1**2+w1)*b0
    require(norm2 < Q(5, 8) and second < Q(2, 5), "physical profile derivative")
    # r/R = exp(−256). Use the positive atanh series lower bound on log 2.
    log2lo = 2*sum((Q(1, (2*k+1)*3**(2*k+1)) for k in range(3)), Q(0))
    require(log2lo*370 > 256 and n % 2 == 1 and n > 2**(mesh_power+370), "mesh")
    # (4) of StoredModeTailBound, divided by (h/r)^3, using η_s R r < 10^-6.
    ratio = Q(1, 2**mesh_power)
    budget = norm2*second**2/3*(1/(4*pi0**3) + ratio/(10**6*pi0**4))
    d = Q(1, 10**8)
    require(budget < Q(1, 3000) and budget*ratio**3 < d*d, "grid RMS")
    # The uncertainty bound gives |s_h−1|≤η. Hence the division by
    # the actual oriented bracket is legal in both patches.
    mismatch = 8*d+2*d*d
    require(mismatch < 1 and (d+2*mismatch)/(1-mismatch) < 18*d, "CCR correction")
    require(4*18*d+(18*d)**2 == Q(72, 10**8)+Q(324, 10**16), "all entry error")
    # epsilon/r and rho/r on each real visit. Check both the error
    # and physical carrier on those same radii.
    d0 = Q(1, 2**80)
    eps, rho = d0**2/16, d0**2/4096
    require(eps == (d0/4)**2 and 128*rho < (3*d0/4)**2, "sensor error")
    require(rho/(1000*2**370) > Q(1, 2**552), "sensor aperture")
    require(2**1140*10**8*pi0 > 2**(20+2*552), "coordinate carrier")
    require(6**2*Q(3, 2) < 12**2 and 12*17**12*d0 < Q(1, 250), "six gates")
    chi = 10**8  # in units of π/M
    site = Q(2*q+1000+100+10, chi) + Q(1, 10000)
    require(q % 4 == 0 and site == Q(1311, 10**7) and pi1/q < Q(1, 250),
            "period, price and ready time together")
    return {"odd mesh": n, "frequency ratio": "log(3)/pi", "period": q,
            "site time/M": str(site), "access tolerance": str(d0)}


if __name__ == "__main__":
    passed = fixed()
    for change in (dict(n=2**386), dict(mesh_power=10), dict(q=2000)):
        try:
            fixed(**change)
        except AssertionError:
            continue
        raise AssertionError(f"accepted altered source {change}")
    print(passed)
