"""Finite-precision Gram-current exposure for the original formed samples.

Inputs are the retained finite bins of R, A_B and S_B. The program performs
only rational matrix arithmetic on them. Native word entries lie in
Q(i,sqrt(2)). The least rounded score selects the executed native word.
"""
from fractions import Fraction as Q
from math import ceil, floor, isqrt

import sympy as sp


def binomial_weights(order):
    weights = [Q(1)]
    for k in range(order):
        weights.append(weights[-1] * Q(2*k+1, 2*k+2))
    return weights


def certify_root_polynomial(order):
    """For P=sum b_k x^k, (1-x)P^2 decreases from one on [0,1].

    Differentiating gives -(2K+1)b_K*x^K*P via this coefficient
    recurrence. Thus 1-(1-x)P^2 is a positive-coefficient polynomial,
    supported in degrees >= K+1, with coefficient sum 1 (evaluate at 1).
    In particular the residual is <= x^(K+1) including at both endpoints.
    """
    w = binomial_weights(order)
    assert w[0] == 1 and all(0 < b <= 1 for b in w)
    assert all(2*(k+1)*w[k+1] == (2*k+1)*w[k] for k in range(order))
    # Coefficients obtained by integration of the displayed derivative.
    residual = [(2*order+1)*w[-1]*b/(order+j+1) for j,b in enumerate(w)]
    assert sum(residual) == 1
    return w


def root_plan(g, trace_cap, accuracy, dimension):
    """Construct one rational plan before any observation of a source sample."""
    g, trace_cap, accuracy = map(Q, (g, trace_cap, accuracy))
    if not (dimension >= 2 and 0 < accuracy <= 1 and g > 0
            and trace_cap > 2*g*(dimension+2)):
        raise ValueError("invalid formed-source budget")
    m = min(g, Q(1,2))/2
    root_c = isqrt(ceil(max(trace_cap+1, Q(5,2))))+1
    c = root_c**2
    q = 1-m/c
    # True and reconstructed positive matrices have spectrum in [m,c].
    # Both inverse-root and polynomial norms are <= B.
    B = max(Q(1), 1/m)
    S = trace_cap+2  # sqrt(3*Tcut/2) <= Tcut+2
    tol = accuracy/(8*B*(S+1))
    # At normalized X=I-A/c, ||X||<=q. Telescoping the kth powers
    # costs <= k*q^(k-1)*||A-Ahat||/c, also for noncommuting matrices.
    lip = Q(root_c,1)/m**2  # sum k*q^(k-1)/(c*sqrt(c))
    eps_g = min(m, Q(1), accuracy/(4*B**2), tol/(2*lip))
    delta = eps_g/(2*dimension)
    # Choose the least degree passing an integer power comparison.
    # B*q^(K+1) bounds the discrepancy on the actual spectrum.
    high = 1
    while B*q**high > tol/2:
        high *= 2
    low = 0
    while high-low > 1:
        mid = (low+high)//2
        if B*q**mid <= tol/2:
            high = mid
        else:
            low = mid
    K = high-1
    assert 0 < q < 1 and 2*dimension*delta <= eps_g
    err = B*q**(K+1) + lip*eps_g
    assert err <= tol
    # Compare P_Ahat Shat P_Rhat with A^-1/2 S R^-1/2, by changing
    # the three factors successively. These are operator-norm estimates.
    assert err*(S+1)*B + B**2*eps_g + B*S*err <= accuracy
    return root_c, K, delta


def current_centers(n, digits, delta, coordinate_cap):
    """Decode the sole finite readout: R diagonal, Hermitian A, then complex S.

    A real coordinate x has bin index floor(x/delta), including its left
    endpoint. Its center is at distance <=delta/2. Upper triangular storage
    restores Hermiticity. There are exactly 3*n*n+n scalar bins.
    """
    if n < 2 or delta <= 0 or coordinate_cap <= 0:
        raise ValueError("invalid current bin grid")
    if len(digits) != 3*n*n+n:
        raise ValueError("incorrect number of current coordinates")
    limit = ceil(Q(coordinate_cap)/delta)
    if any(not isinstance(d,int) or abs(d)>limit for d in digits):
        raise ValueError("current outcome outside the finite grid")
    values = iter(sp.Rational(delta)*(sp.Integer(d)+sp.Rational(1,2)) for d in digits)
    r = sp.diag(*(next(values) for _ in range(n)))
    a = sp.zeros(n)
    for i in range(n):
        a[i,i] = next(values)
        for j in range(i+1,n):
            a[i,j] = next(values)+sp.I*next(values)
            a[j,i] = sp.conjugate(a[i,j])
    s = sp.Matrix(n,n,[next(values)+sp.I*next(values) for _ in range(n*n)])
    return r,a,s


def _to_qi_matrix(m):
    """Parse a Q(i) SymPy matrix into exact (Fraction, Fraction) pairs."""
    n = m.rows
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            v = sp.expand_complex(sp.expand(m[i, j]))
            re, im = v.as_real_imag()
            if not (re.is_Rational and im.is_Rational):
                raise ValueError("outside Q(i)")
            row.append((Q(int(re.p), int(re.q)), Q(int(im.p), int(im.q))))
        out.append(row)
    return out


def _qi_mul(a, b):
    n = len(a)
    out = [[(Q(0), Q(0)) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sr = Q(0)
            si = Q(0)
            for k in range(n):
                ar, ai = a[i][k]
                br, bi = b[k][j]
                sr += ar * br - ai * bi
                si += ar * bi + ai * br
            out[i][j] = (sr, si)
    return out


def _from_qi_matrix(m):
    n = len(m)
    return sp.Matrix(
        n,
        n,
        [
            sp.Rational(m[i][j][0].numerator, m[i][j][0].denominator)
            + sp.I * sp.Rational(m[i][j][1].numerator, m[i][j][1].denominator)
            for i in range(n)
            for j in range(n)
        ],
    )


def root_polynomial(a, root_c, weights):
    """Horner evaluation using exact rational complex bin centers."""
    n = a.rows
    qa = _to_qi_matrix(a)
    inv_c = Q(1, root_c**2)
    normalized = [
        [
            ((Q(1) if i == j else Q(0)) - qa[i][j][0] * inv_c, -qa[i][j][1] * inv_c)
            for j in range(n)
        ]
        for i in range(n)
    ]
    p = [[(Q(0), Q(0)) for _ in range(n)] for _ in range(n)]
    for b in reversed(weights):
        p = _qi_mul(p, normalized)
        for i in range(n):
            p[i][i] = (p[i][i][0] + b, p[i][i][1])
    inv_rc = Q(1, root_c)
    p = [[(r * inv_rc, im * inv_rc) for (r, im) in row] for row in p]
    return _from_qi_matrix(p)


def reconstruct(r, a, s, root_c, order):
    if not (r.is_square and r.shape == a.shape == s.shape and r == r.H and a == a.H):
        raise ValueError("incompatible Gram current bins")
    w = certify_root_polynomial(order)
    pr = _to_qi_matrix(root_polynomial(r, root_c, w))
    pa = _to_qi_matrix(root_polynomial(a, root_c, w))
    qs = _to_qi_matrix(s)
    return _from_qi_matrix(_qi_mul(_qi_mul(pa, qs), pr))


def _qsqrt2_nonneg(u, v):
    if v == 0:
        return bool(u >= 0)
    if u >= 0 and v >= 0:
        return True
    if u <= 0 and v <= 0:
        return False
    return bool(u * u >= 2 * v * v if v < 0 else 2 * v * v >= u * u)


def nonnegative_real_quadratic(x):
    """Decide the sign on the real subfield of the native word entries."""
    x = sp.expand_complex(sp.expand(x)).expand()
    v = x.coeff(sp.sqrt(2))
    u = x - v*sp.sqrt(2)
    if not (u.is_Rational and v.is_Rational):
        raise ValueError("outside the real field Q(sqrt(2))")
    return _qsqrt2_nonneg(Q(int(u.p), int(u.q)), Q(int(v.p), int(v.q)))


def _parse_qisqrt2(val):
    """Parse an exact SymPy element of Q(i, sqrt(2)) as (ru, rv, iu, iv) Fractions."""
    val = sp.expand_complex(sp.expand(val)).expand()
    re, im = val.as_real_imag()
    re = sp.expand(re)
    im = sp.expand(im)
    rv = re.coeff(sp.sqrt(2))
    ru = re - rv * sp.sqrt(2)
    iv = im.coeff(sp.sqrt(2))
    iu = im - iv * sp.sqrt(2)
    if not (ru.is_Rational and rv.is_Rational and iu.is_Rational and iv.is_Rational):
        raise ValueError("outside Q(i, sqrt(2))")
    return (
        Q(int(ru.p), int(ru.q)),
        Q(int(rv.p), int(rv.q)),
        Q(int(iu.p), int(iu.q)),
        Q(int(iv.p), int(iv.q)),
    )


def _qisqrt2_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def _qisqrt2_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def _qisqrt2_conj(a):
    return (a[0], a[1], -a[2], -a[3])


def _qisqrt2_mul(a, b):
    ru1, rv1, iu1, iv1 = a
    ru2, rv2, iu2, iv2 = b
    # (ru1 + rv1*s2)(ru2 + rv2*s2) - (iu1 + iv1*s2)(iu2 + iv2*s2)
    ru = (ru1 * ru2 + 2 * rv1 * rv2) - (iu1 * iu2 + 2 * iv1 * iv2)
    rv = (ru1 * rv2 + rv1 * ru2) - (iu1 * iv2 + iv1 * iu2)
    iu = (ru1 * iu2 + 2 * rv1 * iv2) + (iu1 * ru2 + 2 * iv1 * rv2)
    iv = (ru1 * iv2 + rv1 * iu2) + (iu1 * rv2 + iv1 * ru2)
    return (ru, rv, iu, iv)


def _qisqrt2_mat_mul(a, b):
    n = len(a)
    zero = (Q(0), Q(0), Q(0), Q(0))
    out = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = zero
            for k in range(n):
                acc = _qisqrt2_add(acc, _qisqrt2_mul(a[i][k], b[k][j]))
            out[i][j] = acc
    return out


def _qisqrt2_charpoly_coeffs(a):
    """Exact monic charpoly det(t*I - a) coefficients over Q(i, sqrt(2))."""
    n = len(a)
    zero = (Q(0), Q(0), Q(0), Q(0))
    one = (Q(1), Q(0), Q(0), Q(0))
    if n == 2:
        # det(t*I - a) = t^2 - (a00 + a11)*t + (a00*a11 - a01*a10)
        tr = _qisqrt2_add(a[0][0], a[1][1])
        c1 = (-tr[0], -tr[1], -tr[2], -tr[3])
        c2 = _qisqrt2_sub(_qisqrt2_mul(a[0][0], a[1][1]), _qisqrt2_mul(a[0][1], a[1][0]))
        return [one, c1, c2]
    coeffs = [one]
    m = [[zero for _ in range(n)] for _ in range(n)]
    for k in range(1, n + 1):
        am = _qisqrt2_mat_mul(a, m)
        c_prev = coeffs[-1]
        m = [
            [_qisqrt2_add(am[i][j], c_prev) if i == j else am[i][j] for j in range(n)]
            for i in range(n)
        ]
        am_next = _qisqrt2_mat_mul(a, m)
        tr = zero
        for i in range(n):
            tr = _qisqrt2_add(tr, am_next[i][i])
        inv_k = Q(-1, k)
        coeffs.append((tr[0] * inv_k, tr[1] * inv_k, tr[2] * inv_k, tr[3] * inv_k))
    return coeffs


def _qisqrt2_xhx(qx):
    n = len(qx)
    qxh = [[_qisqrt2_conj(qx[j][i]) for j in range(n)] for i in range(n)]
    return _qisqrt2_mat_mul(qxh, qx)


def _norm_at_most_xhx(xhx, bound_q):
    if bound_q < 0:
        return False
    n = len(xhx)
    b2 = (bound_q * bound_q, Q(0), Q(0), Q(0))
    # neg_h = -H = X^H X - b^2 I, so det(tI - neg_h) = det(tI + H)
    neg_h = [
        [_qisqrt2_sub(xhx[i][j], b2) if i == j else xhx[i][j] for j in range(n)]
        for i in range(n)
    ]
    coeffs = _qisqrt2_charpoly_coeffs(neg_h)
    return all(c[2] == 0 and c[3] == 0 and _qsqrt2_nonneg(c[0], c[1]) for c in coeffs)


def norm_at_most(x, bound):
    """A Hermitian H is PSD iff det(tI+H) has nonnegative coefficients.

    Its roots are real. A negative eigenvalue gives a positive root, which a
    monic positive-coefficient polynomial cannot have. The reverse direction
    follows by multiplying its linear factors.
    """
    bound_q = Q(bound)
    if bound_q < 0:
        return False
    n = x.cols
    qx = [[_parse_qisqrt2(x[i, j]) for j in range(n)] for i in range(n)]
    return _norm_at_most_xhx(_qisqrt2_xhx(qx), bound_q)


def _upper_norm_qisqrt2(qx, width):
    xhx = _qisqrt2_xhx(qx)
    low, high = Q(0), Q(1)
    while not _norm_at_most_xhx(xhx, high):
        high *= 2
    while high - low > width:
        mid = (low + high) / 2
        if _norm_at_most_xhx(xhx, mid):
            high = mid
        else:
            low = mid
    return high


def upper_norm(x, width):
    n = x.cols
    qx = [[_parse_qisqrt2(x[i, j]) for j in range(n)] for i in range(n)]
    return _upper_norm_qisqrt2(qx, Q(width))


def phase_grid(steps):
    # The two signed images of [-1,1] cover the unit circle.
    # |z(t)-z(u)|^2=4(t-u)^2/((1+t^2)(1+u^2)). Nearest grid
    # point is <=1/(2*steps) away in parameter.
    for j in range(-steps, steps+1):
        t = sp.Rational(j,steps)
        z = (1-t*t+2*sp.I*t)/(1+t*t)
        yield z
        yield -z


def _phase_grid_qisqrt2(steps):
    for j in range(-steps, steps + 1):
        t = Q(j, steps)
        den = 1 + t * t
        re = (1 - t * t) / den
        im = (2 * t) / den
        yield (re, Q(0), im, Q(0))
        yield (-re, Q(0), -im, Q(0))


def rounded_scores(words, approx, tau):
    tau = Q(tau)
    if tau <= 0 or not words:
        raise ValueError("positive tolerance and nonempty pool required")
    # ||approx||<=2 follows on formed samples from accuracy<=1. Thus
    # the error in using a phase grid is <=2/steps for every word.
    steps = ceil(4/tau)
    n = approx.cols
    qa = [[_parse_qisqrt2(approx[i, j]) for j in range(n)] for i in range(n)]
    qwords = [[[_parse_qisqrt2(w[i, j]) for j in range(n)] for i in range(n)] for w in words]
    phases = list(_phase_grid_qisqrt2(steps))
    out = []
    for qw in qwords:
        best = None
        for z in phases:
            diff = [
                [_qisqrt2_sub(qw[i][j], _qisqrt2_mul(z, qa[i][j])) for j in range(n)]
                for i in range(n)
            ]
            val = _upper_norm_qisqrt2(diff, tau / 2)
            if best is None or val < best:
                best = val
        out.append(best)
    return out


def select_word(words, r, a, s, root_c, order, tau):
    scores = rounded_scores(words, reconstruct(r,a,s,root_c,order), tau)
    return min(range(len(scores)), key=scores.__getitem__)


def encode_current_digits(r, a, s, delta):
    """Encode exact rational-complex Gram currents into 3*n*n+n left-closed bins."""
    n = r.rows
    delta_q = Q(delta)
    if not (n >= 2 and delta_q > 0 and r.shape == (n, n)
            and a.shape == (n, n) and s.shape == (n, n)):
        raise ValueError("incompatible Gram currents for encoding")

    def to_bin(val):
        val_r = sp.nsimplify(sp.re(val), rational=True)
        if not val_r.is_Rational:
            raise ValueError("non-rational real coordinate")
        return floor(Q(int(val_r.p), int(val_r.q)) / delta_q)

    digits = []
    for i in range(n):
        digits.append(to_bin(r[i, i]))
    for i in range(n):
        digits.append(to_bin(a[i, i]))
        for j in range(i + 1, n):
            digits.append(to_bin(sp.re(a[i, j])))
            digits.append(to_bin(sp.im(a[i, j])))
    for i in range(n):
        for j in range(n):
            digits.append(to_bin(sp.re(s[i, j])))
            digits.append(to_bin(sp.im(s[i, j])))
    return digits


def current_word(words, digits, dimension, g, trace_cap, slack):
    """One deterministic current-bin to native-pool-index map on formed draws."""
    eps = Q(slack)/16
    root_c, order, delta = root_plan(g,trace_cap,eps,dimension)
    # Every current entry is bounded by the appropriate operator norm.
    r,a,s = current_centers(dimension,digits,delta,Q(trace_cap)+2)
    return select_word(words,r,a,s,root_c,order,eps)


def _assert_raises_value_error(fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError(f"expected ValueError from {fn.__name__}")


def verify():
    x,y = sp.symbols("x y",real=True)
    z = lambda t: (1-t*t+2*sp.I*t)/(1+t*t)
    assert sp.cancel(z(x)*sp.conjugate(z(x))) == 1
    assert sp.cancel((z(x)-z(y))*sp.conjugate(z(x)-z(y))
                     -4*(x-y)**2/((1+x*x)*(1+y*y))) == 0
    # General coefficient identity for weights and the noncommuting
    # one-factor telescope; the implementation checks every requested K.
    for n in (0,1,6,17):
        w = certify_root_polynomial(n)
        p = sum(b*x**j for j,b in enumerate(w))
        assert sp.expand(sp.diff((1-x)*p*p,x)+(2*n+1)*w[-1]*x**n*p)==0
    root_c, order, delta = root_plan(1,9,Q(1,2048),2)
    assert root_c**2 >= 10 and order > 0 and delta > 0
    r,a,s = current_centers(2,list(range(14)),Q(1,100),2)
    assert r.is_diagonal() and a == a.H and s[1,1] == (25+27*sp.I)/200
    h = sp.Matrix([[1,1],[1,-1]])/sp.sqrt(2)
    assert norm_at_most(h,1) and not norm_at_most(h,Q(999,1000))
    assert nonnegative_real_quadratic(3-2*sp.sqrt(2))
    assert not nonnegative_real_quadratic(7-5*sp.sqrt(2))
    # Finite nonunitary control, exact phase-equivalent tie, original order.
    eye = sp.eye(2)
    a = sp.diag(1,sp.Rational(3,2))
    approx = reconstruct(eye,eye,a,1,0)
    assert approx.H*approx != eye
    assert select_word([sp.diag(1,-1),eye,-eye],eye,eye,a,1,0,Q(1,2)) == 1

    # End-to-end current_word control 1: literal small formed fixture
    # N=2, R=A_B=S_B=I (both blocks I, g=1/2, T=5 > 2*g*(N+2)=4).
    # Explicit looser control tolerance slack=16 (eps=1) keeps SymPy exact
    # polynomial evaluation fast; universal operational tolerance is certified in Lean.
    g_fix, T_fix, slack_ctrl = Q(1, 2), Q(5), Q(16)
    eps_ctrl = slack_ctrl / 16
    rc1, K1, delta1 = root_plan(g_fix, T_fix, eps_ctrl, 2)
    d1 = encode_current_digits(eye, eye, eye, delta1)
    assert len(d1) == 3 * 2 * 2 + 2
    r1, a1, s1 = current_centers(2, d1, delta1, T_fix + 2)
    assert r1.is_diagonal() and a1 == a1.H
    uhat1 = reconstruct(r1, a1, s1, rc1, K1)
    assert uhat1.H * uhat1 != eye  # genuinely nonunitary reconstructed matrix
    # Independent bracket check on ||uhat1 - I|| <= eps_ctrl = 1
    assert norm_at_most(uhat1 - eye, eps_ctrl)
    pool1 = [sp.diag(1, -1), h, eye, -eye]  # indices 2 and 3 are phase-equivalent targets
    scores1 = rounded_scores(pool1, uhat1, eps_ctrl)
    assert scores1[2] == scores1[3] and scores1[2] < scores1[0] and scores1[2] < scores1[1]
    assert current_word(pool1, d1, 2, g_fix, T_fix, slack_ctrl) == 2

    # End-to-end current_word control 2: nontrivial complex-current formed fixture
    # with negative coordinates and exact left-closed bin boundaries.
    # R = I, B = (1/2) [[1+i, 1-i], [1-i, 1+i]] (unitary: A_B = I, S_B = B^H), C = I:
    # A_B >= (1/2)I, Tr(A_B) + Tr(C^H R C) = 4 <= 5 = T_fix.
    # Also perturb B slightly to B2 = [[1, -i/4], [i/4, 1]] so A_B2 = B2^H B2 has
    # nontrivial complex off-diagonal entries (-i/2, +i/2) and negative imaginary parts!
    B2 = sp.Matrix([[1, -sp.I / 4], [sp.I / 4, 1]])
    R2 = eye
    A2 = B2.H * R2 * B2  # [[17/16, -i/2], [i/2, 17/16]], eigenvalues 9/16 >= 1/2 and 25/16
    S2 = B2.H * R2       # [[1, -i/4], [i/4, 1]], exact negative imaginary entry -1/4
    assert A2 == A2.H and (A2 - sp.Rational(1, 2) * eye).eigenvals() == {
        sp.Rational(1, 16): 1, sp.Rational(17, 16): 1
    }
    assert sp.trace(A2) + sp.trace(eye) == sp.Rational(33, 8) <= T_fix
    # Verify exact negative & left-closed bin boundary convention on -2*delta and -2*delta - delta/4
    d_neg_exact = floor(Q(-2) * delta1 / delta1)
    d_neg_below = floor((Q(-2) * delta1 - delta1 / 4) / delta1)
    assert d_neg_exact == -2 and d_neg_below == -3
    d2 = encode_current_digits(R2, A2, S2, delta1)
    assert any(x < 0 for x in d2)  # genuinely exercises negative bin indices
    r2, a2, s2 = current_centers(2, d2, delta1, T_fix + 2)
    assert r2.is_diagonal() and a2 == a2.H and a2[0, 1] != 0
    uhat2 = reconstruct(r2, a2, s2, rc1, K1)
    assert uhat2.H * uhat2 != eye
    # Since B2 = [[1, -i/4], [i/4, 1]] is Hermitian positive definite (eigs 3/4, 5/4),
    # left-multiplying by unitary U_rot = [[0, -i], [1, 0]] yields B3 = U_rot * B2 with
    # A3 = B2^H B2 = A2 and exact canonical Gram exposure U_0 = A3^{-1/2} S3 = U_rot^H.
    U_rot = sp.Matrix([[0, -sp.I], [1, 0]])
    B3 = U_rot * B2
    A3 = B3.H * R2 * B3  # = A2 (non-diagonal complex Hermitian)
    S3 = B3.H * R2       # = B2^H * U_rot^H (nontrivial complex current with negative entries)
    U0_exact = U_rot.H   # [[0, 1], [i, 0]], unitary with ||U0_exact - I|| > 1
    assert A3 == A2 and U0_exact.H * U0_exact == eye
    d3 = encode_current_digits(R2, A3, S3, delta1)
    assert any(x < 0 for x in d3)
    r3, a3, s3 = current_centers(2, d3, delta1, T_fix + 2)
    assert r3.is_diagonal() and a3 == a3.H
    uhat3 = reconstruct(r3, a3, s3, rc1, K1)
    assert uhat3.H * uhat3 != eye
    assert norm_at_most(uhat3 - U0_exact, eps_ctrl)
    # Pool places phase-equivalent targets U0_exact and -U0_exact after wrong words;
    # independent bracket confirms U0_exact (index 1) strictly beats wrong words and ties -U0_exact (index 2).
    pool3 = [eye, U0_exact, -U0_exact, sp.diag(1, -1)]
    scores3 = rounded_scores(pool3, uhat3, eps_ctrl)
    assert scores3[1] == scores3[2] and scores3[1] < scores3[0] and scores3[1] < scores3[3]
    assert current_word(pool3, d3, 2, g_fix, T_fix, slack_ctrl) == 1

    # Invalid-coordinate and invalid-budget rejection controls
    _assert_raises_value_error(current_centers, 2, d3[:-1], delta1, T_fix + 2)
    _assert_raises_value_error(current_centers, 2, [10**9] + d3[1:], delta1, T_fix + 2)
    _assert_raises_value_error(current_centers, 2, [1.5] + d3[1:], delta1, T_fix + 2)
    _assert_raises_value_error(root_plan, Q(1, 2), Q(4), Q(1, 2), 2)
    _assert_raises_value_error(current_word, pool3, d3[:-1], 2, g_fix, T_fix, slack_ctrl)
    print("Gram bin polynomials, nearest phase scores, end-to-end current_word and first-index selection verified")


if __name__ == "__main__":
    verify()
