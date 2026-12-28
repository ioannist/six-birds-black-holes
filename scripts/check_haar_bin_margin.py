#!/usr/bin/env python3
"""Certify a fixed positive margin for the original nearest-up entropy bins.

At d=2^h and normalized purity x=d*p the readout is
floor(j*(h-log2(x))+1/2). Its only boundaries have x^(2j)=2^odd.
The interval test below is exact and independent of h. In particular it
works inside the Page window, where the candidate integer h can be wrong.
"""
import argparse
from fractions import Fraction as Q
import sympy as sp


def floor_log2(q):
    """Integer floor of log2(q), using its numerator and denominator only."""
    e = q.numerator.bit_length() - q.denominator.bit_length()
    return e if Q(2)**e <= q else e-1


def same_open_bin(left, right, j):
    assert 0 < left <= right
    lo, hi = left**(2*j), right**(2*j)
    exponent = floor_log2(lo)
    first = exponent if exponent % 2 else exponent + 1
    if Q(2)**first < lo:
        first += 2
    return hi < Q(2)**first


def certified_radius(j):
    """For any integer j>0, cover all centers c_g=1+2^-g, g>=0."""
    if j <= 0:
        raise ValueError("precision must be positive")
    # Choose G with [1,c_G] strictly inside the bin of 1. This loop
    # terminates since (1+2^-G)^(2j) decreases to 1.
    g = 0
    while (1+Q(1,2**g))**(2*j) >= 2:
        g += 1
    intervals = [(Q(1), 1+Q(1,2**g))]
    for m in range(g):
        c = 1+Q(1,2**m)
        # At m=0, c^(2j)=2^(2j) has even exponent. For m>0 the
        # reduced numerator is an odd integer >1, so it is no power of 2.
        assert (m == 0 and c == 2) or (c.numerator > 1 and c.numerator % 2)
        intervals.append((c,c))
    # Every closed interval above strictly misses every odd threshold.
    # Only finitely many thresholds intersect [1/2,3], hence their finite
    # minimum separation is positive. Halving finds a verifiable radius.
    radius = Q(1,4)
    while not all(same_open_bin(lo-2*radius, hi+2*radius, j) for lo,hi in intervals):
        radius /= 2
    return radius


def check_mean_correction():
    a,b,r,d = sp.symbols("a b r d", positive=True)
    D = a*b
    mu = (a*(b*b-1) + b*(a*a-1)/r)/(D**2-1)
    c = d/a+d/(b*r)
    # d=min(a,br) gives exactly c=1+min(a,br)/max(a,br)=1+2^-g.
    gap = d*((a*a-1)/a+(b*b-1)/(b*r))
    assert sp.cancel((c-d*mu)*(D**2-1)-gap) == 0
    assert sp.cancel((d*mu-1).subs(d,a)-(a*a-1)*(D/r-1)/(D**2-1)) == 0
    assert sp.cancel((d*mu-1).subs(d,b*r)-(b*b-1)*(D*r-1)/(D**2-1)) == 0
    # a,b>=1 give gap>=0. Since d<=br and d<=a, d*a<=D*r
    # and d*b/r<=D/r. D>=2 gives D^2-1 >= D^2/2.
    assert sp.cancel(d*(a+b/r) - c - gap) == 0
    u = sp.symbols("u", nonnegative=True)
    assert sp.Poly(((u+2)**2/2-1).expand(),u).all_coeffs() == [Q(1,2),2,1]


def verify(j):
    q = certified_radius(j)
    # D >= 2(r+1/r)/q ensures |d*mu - c_g| <= q. Then
    # |d*p - d*mu| <= q puts both values in the *same* open bin
    # around c_g, by the checked 2q enlargement. Thus a mismatch
    # implies |p-mu| > q/d. The original boundary ties remain upward.
    assert same_open_bin(Q(1),Q(1),j)
    assert same_open_bin(Q(2),Q(2),j)
    assert not same_open_bin(Q(1),Q(2),j)
    return q


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("precision", nargs="*", type=int, default=[1,2,3,7,16,31])
    args = parser.parse_args()
    check_mean_correction()
    for precision in args.precision:
        print(f"j={precision}, uniform normalized-purity radius {verify(precision)}")
