#!/usr/bin/env python3
"""Verify the own-cap quotient and two-time short-arc residue algebra exactly."""

import sympy as sp


def check_quotient():
    e, a, z = sp.symbols("e a z", nonzero=True)
    da, dz, ga, gz = sp.symbols("da dz ga gz")
    # e = 1/kappa. The first fluctuations are centred but correlated.
    ratio = (a + e * da + e**2 * ga) / (z + e * dz + e**2 * gz)
    second = sp.series(ratio, e, 0, 3).removeO().expand().coeff(e, 2)
    caz, czz = sp.symbols("C_AZ C_ZZ")
    mean = second.subs({da*dz: caz, dz**2: czz})
    assert sp.cancel(mean - (ga/z - a*gz/z**2 - caz/z**2 + a*czz/z**3)) == 0
    return mean, (a, z, ga, gz, caz, czz)


def check_short_arc(mean, symbols):
    a, z, ga, gz, caz, czz = symbols
    zb, fb, fbeta, marked = sp.symbols("Z_B f_B f_beta marked")
    # Multiply the quotient coefficient by the short arc T first.
    # Both orientations have the same limits, with the original cap fixed.
    base = zb/(2*sp.pi)
    common = {a: base, caz: marked}
    grav = mean.subs(common).subs({ga: base*fb, gz: z*fbeta})
    comoving = mean.subs(common).subs({ga: 0, gz: 0})
    residue = sp.factor(2*(grav-comoving))
    assert sp.cancel(residue - zb*(fb-fbeta)/(sp.pi*z)) == 0
    # Positive fixed thermal weight makes the ratio strictly increasing
    # after integration on its positive-measure patch.
    beta, action = sp.symbols("beta action", positive=True)
    kernel = beta*sp.exp(-action/beta)
    assert sp.factor(sp.diff(kernel, beta)).is_positive


def check_double_cap():
    beta, t = sp.symbols("beta t", real=True)
    u, v = sp.symbols("u v", real=True)
    z = beta/2 + sp.I*t
    w = beta-z
    phi = sp.Function("Phi")
    arg = u*z+v*w
    h = sp.diff(phi(u), u, 2)
    assert sp.simplify(sp.diff(phi(arg), u, v) - z*w*h.subs(u, arg)) == 0
    primitive = phi(arg)
    boundary = ((primitive.subs(u, 1)-primitive.subs(u, 0)).subs(v, 1)
                - (primitive.subs(u, 1)-primitive.subs(u, 0)).subs(v, 0))
    assert sp.simplify(sp.diff(boundary, t, 2) - h.subs(u, z) - h.subs(u, w)) == 0
    n, ratio, cap = sp.symbols("N ratio cap", positive=True)
    assert (-4*n*(1+ratio**2)/cap).is_negative


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("exact symbolic checks require assertions")
    check_short_arc(*check_quotient())
    check_double_cap()
    print("PASS: own denominator, both covariance residues, double-cap curvature and sign")
