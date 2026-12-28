#!/usr/bin/env python3
"""Exact local coefficients for MatchedSourceReserve and MatchedSourceSpline.

The annular calculation works over Q[b,c,d,h,k,l]/(l²-c²-1).
Here u=(-1,0,0,0), n=(c,l,0,0) are covectors in the orthonormal
frame. The replay check uses the literal affine slots, before the
smooth inverse clock. There are no sampled abscissae.
"""
import sympy as sp


def check(equal, why):
    if not equal:
        raise ValueError(why)


def shell():
    b, c, d, h, k, l = sp.symbols("b c d h k l")
    metric = sp.diag(-1, 1, 1, 1)
    n, u = sp.Matrix([c, l, 0, 0]), sp.Matrix([-1, 0, 0, 0])
    ric = (b+h)*metric + 2*h*n*n.T + d*u*u.T
    scalar = sp.trace(metric*ric)
    square = ric*metric*ric
    # Fixed zero-box-R anomaly H_ab, then full 4D trace reversal.
    H = -square + 2*scalar*ric/3 + (sp.trace(metric*square)/2-scalar**2/4)*metric
    Q = ric-k*(H-sp.trace(metric*H)*metric/2)
    A = 2*h*(1-2*k*(b-d)/3)
    B = d*(1-k*(2*b/3+2*h+d/3))
    j = 2*k*h*d
    s = b+h-k*(b**2/3+2*b*h/3-d**2/12+d*h/3)
    off = A*c*l-j*c*l
    # The matrix MatchedSource.leading, with k still free.
    leading = sp.Matrix([[A*c**2+B-2*j*c**2-s, off, 0, 0],
                         [off, A*l**2+s, 0, 0], [0, 0, s, 0], [0, 0, 0, s]])

    def reduce(x):
        return sp.rem(sp.expand(x), l**2-c**2-1, l).expand()

    check(reduce(scalar-(4*b+6*h-d)) == 0, "wrong scalar")
    check(all(reduce(x) == 0 for x in Q-leading), "wrong trace reverse")
    check(reduce(Q[0, 1]-A*c*l) != 0, "lost mixed anomaly control")
    check(reduce(ric[2, 2]-k*H[2, 2]-s) != 0, "unreversed anomaly control")
    return len(Q)


def spline():
    x = sp.Symbol("x")
    edges = [-1, -sp.S.Half, 0, sp.S.Half, 1]
    weights = (1, -4, 6, -4, 1)
    # On a cell exactly the truncated powers with left knot no larger
    # than its lower boundary are active. Both zero extensions included.
    polynomials = [sp.S.Zero]
    for e, w in zip(edges, weights):
        polynomials.append((polynomials[-1]+4*w*(x-e)**3/3).expand())
    check(polynomials == [0, (4*(1+x)**3/3).expand(), 2*sp.S.One/3-4*x**2-4*x**3,
                          2*sp.S.One/3-4*x**2+4*x**3, (4*(1-x)**3/3).expand(), 0],
          "wrong literal spline")
    for j, e in enumerate(edges):
        step = polynomials[j+1]-polynomials[j]
        for k in range(3):
            check(step.diff(x, k).subs(x, e) == 0, "jump through order two")
        check(step.diff(x, 3) != 0, "false smoothness")
    value = deriv = bracket = 0
    for p, a, b in zip(polynomials[1:], edges, edges[1:]):
        q = x*p
        check((p*q.diff(x)-q*p.diff(x)-p**2).expand() == 0, "skew bracket")
        value += sp.integrate(p**2, (x, a, b))
        deriv += sp.integrate(p.diff(x)**2, (x, a, b))
        bracket += sp.integrate(p*q.diff(x), (x, a, b))
    check(value == sp.Rational(151, 630) and deriv == sp.Rational(4, 3), "scale")
    check(4*bracket/value == 2, "wrong current calibration")
    return str(value), str(deriv), str(4*bracket/value)


if __name__ == "__main__":
    print({"shell entries": shell(), "profile, derivative, bracket": spline()})
