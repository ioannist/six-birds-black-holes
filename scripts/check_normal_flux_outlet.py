#!/usr/bin/env python3
"""Symbolic checks for the four-species outlet and the last receiver (Appendix J.2).

The uniform estimates, completions and limiting arguments are analytic;
this script checks their identities and a substantive incoming-wave ablation.
"""
import json

import sympy as s

u, r = s.symbols("u r", real=True)
q = s.Function("q")(u, r)
p = s.Function("p")(u, r)
a = s.Function("a")(u, r)
w = s.Function("W")(u, r)


def operator(f):
    return -2*s.diff(f, u, r)+s.diff(a*s.diff(f, r), r)-w*f


energy = (a*s.diff(q, r)**2+w*q**2)/2
flux = s.diff(q, u)**2-a*s.diff(q, r)*s.diff(q, u)
work = (s.diff(a, u)*s.diff(q, r)**2+s.diff(w, u)*q**2)/2
assert s.simplify(s.diff(energy, u)+s.diff(flux, r)-work
                  +s.diff(q, u)*operator(q)) == 0
sigma = q*s.diff(p, r)-p*s.diff(q, r)
j = q*s.diff(p, u)-p*s.diff(q, u)-a*sigma
assert s.simplify(q*operator(p)-p*operator(q)
                  +s.diff(sigma, u)+s.diff(j, r)) == 0

qu, qr, qr_slice, aa, ss = s.symbols("qu qr qr_slice a s", real=True)
lhs = (aa*qr**2)/2+ss*(qu**2-aa*qr*qu)
rhs = (aa*qr_slice**2+(2*ss-aa*ss**2)*qu**2)/2
assert s.simplify(lhs.subs(qr, qr_slice+ss*qu)-rhs) == 0
b0, a0, fp = s.symbols("b0 a0 Fprime", positive=True)
x = aa/(b0*a0)
p_tau, d_tau = (2-x)/a0, 1-x
pi_app = p_tau*fp/b0-d_tau*fp/(b0*a0)
assert s.simplify(pi_app-fp/(b0*a0)) == 0

omega = s.symbols("omega", positive=True)
incoming = s.exp(-s.I*omega*(u+2*r))
outgoing = s.exp(-s.I*omega*u)
assert s.simplify(2*s.diff(incoming, u)-s.diff(incoming, r)) == 0
assert s.simplify(2*s.diff(outgoing, u)-s.diff(outgoing, r)
                  +2*s.I*omega*outgoing) == 0
assert s.diff(incoming, u) != 0

power_l2 = -3+2/s.Integer(2)
power_l65 = -3+2/s.Rational(6, 5)
assert power_l2 == -2
assert power_l65 == -s.Rational(4, 3)
assert (power_l2+1+power_l65+1)/2 == -s.Rational(2, 3)
# The two rails use independent centered controls. In signed phase-space
# coordinates the active pair is shifted by (sqrt(c) Q2, -sqrt(c) Q1).
c, q1, q2, h, k, nu, v = s.symbols("c q1 q2 h k nu v", positive=True)
rotation = s.sqrt(c) * s.Matrix([[0, 1], [-1, 0]])
covariance = s.simplify(rotation * s.diag(q1, q2) * rotation.T)
assert covariance == c * s.diag(q2, q1)
# Both orderings, including equality, of the unequal Q variances.
for small, big in ((q1, q2), (q2, q1)):
    isotropic = c * small * s.eye(2)
    remainder = s.simplify(covariance - isotropic)
    gap = s.Symbol("gap", nonnegative=True)
    assert remainder.subs(big, small + gap).is_positive_semidefinite is True
    assert s.simplify(isotropic + remainder - covariance) == s.zeros(2)

# Area error t multiplies Q by h = exp(2t) at the variance level.
# h >= 1/2 for |t| <= log(2)/2. The P scaling is reciprocal.
qvar, pvar = v**2 * h / nu, nu / h
assert s.cancel(qvar * pvar - v**2) == 0
assert qvar.subs({v: s.Rational(1, 2), h: s.Rational(1, 2)}) == 1 / (8*nu)
assert pvar.subs(h, s.Rational(1, 2)) == 2*nu
assert (c / (8*nu)).subs(c, s.Rational(1, 2)) == 1 / (16*nu)
d = s.Symbol("d", integer=True, positive=True)
assert s.cancel((1/(16*nu)).subs(nu, 1/(16*(d+16))) - d) == 16

# Fourier damping for heterodyne readout followed by coherent preparation
# and an independent Gaussian of variance N-1. The input characteristic
# may be tested on any bounded complementary observable.
N = 1 + k
t2 = s.Symbol("wave_norm_squared", nonnegative=True)
assert s.simplify(s.exp(-t2/4)**2 * s.exp(-k*t2/2) - s.exp(-N*t2/2)) == 0
# Radial number probabilities for arbitrary occupation, using the Gamma
# integral checked in Lean. Adjacent weights have ratio k/(k+1) < 1.
n = s.Symbol("n", integer=True, nonnegative=True)
rate = (k + 1)/k
coefficient = s.gamma(n+1)/(k*s.factorial(n)*rate**(n+1))
weight = (k/N)**n/N
assert s.simplify(coefficient - weight) == 0
assert s.simplify(weight.subs(n, n+1) / weight - k/N) == 0
assert s.cancel(weight.subs(n, 0) / (1 - k/N)) == 1
assert s.simplify(weight.subs(n, 0) - 1/N) == 0

print(json.dumps({
    "checks": ["energy current", "symplectic current", "clock charge",
               "shell momentum", "Sommerfeld filter", "plain derivative ablation",
               "signed displacement", "anisotropic residual", "joint squeeze",
               "heterodyne exponent", "all thermal weights", "spectral ceiling"],
    "source_exponents": [str(power_l2), str(power_l65)],
    "Cook_exponent": str((power_l2+1+power_l65+1)/2),
    "terminal_dimension_slack": 16,
}, sort_keys=True))
