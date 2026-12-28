#!/usr/bin/env python3
"""All-cut variance of the partial-trace purity of a Haar-conjugated P/r.

Here P is any orthogonal projection of rank r, D=a*b. On k copies the
Haar average M commutes with U tensor ... tensor U by left invariance.
Changing the phase of a single basis label by a primitive (k+1)-st root
forces an entry of M to vanish unless its two tuples have the same counts.
Simultaneous relabeling fixes the remaining entries on equality patterns.
Every surviving pattern uses at most k labels, for all D >= k.

We impose further *necessary* equations on the first k basis labels by
commuting with a Hadamard on labels 0,1. This block never accesses an
outside label. A nonzero minor after reduction modulo 17 is nonzero
over C, since sqrt(2) -> 6 defines a homomorphism on Z[1/2,sqrt(2)].
The computed corank is k!. Each copy permutation commutes by permuting
equal tensor factors; their actions on the all-distinct basis tuple give
k! distinct unit vectors. This proves completeness for the actual Haar
moment uniformly in D, without a sampled unitary or an assumed twirl.

Trace against a copy permutation is invariant under the twirl. Each
input cycle of length j contributes Tr((P/r)^j)=r^(1-j).
A swap on the a factors contracts two partial traces into their purity;
two disjoint swaps contract its square. An output cycle permits one
free a or b label. These contractions give the Gram normal equations
and readouts checked symbolically below.
"""
from functools import lru_cache
from itertools import permutations, product
from math import factorial

import sympy as sp


def canonical(indices):
    names = {}
    return tuple(names.setdefault(label, len(names)) for label in indices)


def commutant_dimension(k):
    tuples = list(product(range(k), repeat=k))
    patterns = {}
    cells = {}
    for left in tuples:
        for right in set(permutations(left)):
            pattern = canonical(left + right)
            cells[left, right] = patterns.setdefault(pattern, len(patterns))
    modulus = 17
    inverse_sqrt_two = pow(6, -1, modulus)
    assert 6**2 % modulus == 2

    def hadamard_support(row):
        factors = [[(i, 1)] if i >= 2 else
                   [(0, inverse_sqrt_two), (1, (-1)**i * inverse_sqrt_two)]
                   for i in row]
        for entries in product(*factors):
            coefficient = 1
            for _, value in entries:
                coefficient = coefficient * value % modulus
            yield tuple(i for i, _ in entries), coefficient

    support = {row: list(hadamard_support(row)) for row in tuples}
    basis = {}
    target_rank = len(patterns) - factorial(k)
    for left, right in product(tuples, repeat=2):
        # Real symmetric Hadamard, so the very same list supplies a column.
        row = {}
        for tuples_and_sign in (
                ((i, right, v) for i, v in support[left]),
                ((left, j, -v) for j, v in support[right])):
            for i, j, v in tuples_and_sign:
                c = cells.get((i, j))
                if c is not None:
                    row[c] = (row.get(c, 0) + v) % modulus
        row = {i: v for i, v in row.items() if v}
        while row:
            pivot = min(row)
            leading = row[pivot]
            if pivot not in basis:
                inv = pow(leading, -1, modulus)
                basis[pivot] = {i: v * inv % modulus for i, v in row.items()}
                break
            for i, v in basis[pivot].items():
                coefficient = (row.get(i, 0) - leading * v) % modulus
                if coefficient:
                    row[i] = coefficient
                else:
                    row.pop(i, None)
        if len(basis) == target_rank:
            print(f"{k} copies: {len(patterns)} patterns, rank >= {target_rank}")
            return
    raise AssertionError(f"Only {len(basis)} independent equations for k={k}")


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


@lru_cache(maxsize=None)
def cycle_type(p):
    seen = set()
    sizes = []
    for i in range(len(p)):
        if i not in seen:
            size = 0
            while i not in seen:
                seen.add(i)
                size += 1
                i = p[i]
            sizes.append(size)
    return tuple(sorted(sizes, reverse=True))


def contracted_moment(k, a, b, r, D):
    commutant_dimension(k)
    group = list(permutations(range(k)))
    tau = tuple(i ^ 1 for i in range(k))
    # Central inverse of <P_sigma,P_pi> = D^cycles(sigma^-1 pi).
    # Construct the inverse; verify its convolution for every group element.
    if k == 4:
        denominator = D**2 * (D**2-1) * (D**2-4) * (D**2-9)
        numerator = {(1, 1, 1, 1): D**4-8*D**2+6, (2,1,1): -D**3+4*D,
                     (2,2): D**2+6, (3,1): 2*D**2-3, (4,): -5*D}
    else:
        denominator = D * (D**2-1)
        numerator = {(1,1): D, (2,): -1}
    contraction = 0
    for sigma in group:
        row = [(pi, numerator[cycle_type(compose(inverse(sigma), pi))]) for pi in group]
        gram = sum(v * D**len(cycle_type(pi)) for pi, v in row)
        assert sp.expand(gram - (denominator if sigma == group[0] else 0)) == 0
        traces = sum(v * r**len(cycle_type(pi)) for pi, v in row)
        contraction += a**len(cycle_type(compose(sigma, tau))) * b**len(cycle_type(sigma)) * traces
    return contraction / (denominator * r**k)


def run():
    a, b, r, D = sp.symbols("a b r D", positive=True)
    mean = contracted_moment(2, a, b, r, D)
    second = contracted_moment(4, a, b, r, D)
    expected_mean = (a*(b*b-1) + b*(a*a-1)/r)/(D**2-1)
    actual_variance = (second - expected_mean**2).subs(D, a*b)
    variance = (2*(a*a-1)*(b*b-1)*(D-r)*(r*(D-r)*(D**2+11)-5*(D**2-1))
                / (r**3*(D**2-9)*(D**2-4)*(D**2-1)**2))
    assert sp.cancel((mean - expected_mean).subs(D, a*b)) == 0
    assert sp.cancel(actual_variance - variance.subs(D, a*b)) == 0

    # Uniform inequalities used to bound the expression after discarding
    # the negative summand in the numerator. The variables in each shifted
    # polynomial are nonnegative on a,b>=1, 1<=r<=D, D>=4.
    def nonnegative(expr, substitutions):
        poly = sp.Poly(expr.subs(substitutions, simultaneous=True).expand(), a, b, r, D)
        assert all(coef >= 0 for coef in poly.coeffs())
    nonnegative((a*b)**2-(a*a-1)*(b*b-1), {a: a+1, b: b+1})
    nonnegative(D**2-(D-r)**2, {D: D+r})
    nonnegative(27*D**2-16*(D**2+11), {D: D+4})
    for j in (1, 4, 9):
        nonnegative(16*(D**2-j)-(16-j)*D**2, {D: D+4})
    constant = 2*sp.Rational(27,16)/(sp.Rational(7,16)*sp.Rational(3,4)*sp.Rational(15,16)**2)
    assert constant == sp.Rational(2048,175) < 12
    # d=min(a,br) implies d*d<=a*b*r by multiplying the two bounds.
    # D<4 has a=1 or b=1: empty marginal or whole P/r, both deterministic.
    assert all(a0 == 1 or b0 == 1 for a0,b0 in product(range(1,4), repeat=2) if a0*b0 < 4)
    for boundary in ({a: 1}, {b: 1}, {r: D}):
        assert variance.subs(boundary) == 0
    print("Both Haar contractions, all 576 fourth-moment terms and the uniform 12/(r^2 D^2) bound passed.")


if __name__ == "__main__":
    run()
