"""Rational enclosures for the collapse-source two-pulse Ramsey return.

This checks the derived point-worldline bound in the declared 1+1 conformal
model. It does not numerically solve the field, replace a worldtube by a
worldline without an error, or supply an evaporation/finite-host adapter.
"""
from fractions import Fraction as Q
from math import comb, factorial


class Interval:
    """Outward rounding after every operation; no floating arithmetic."""
    denominator = 10**24

    def __init__(self, low, high=None):
        low, high = Q(low), Q(low if high is None else high)
        assert low <= high
        d = self.denominator
        self.low = Q((low*d).__floor__(), d)
        self.high = Q((high*d).__ceil__(), d)

    @staticmethod
    def of(x):
        return x if isinstance(x, Interval) else Interval(x)

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.low+other.low, self.high+other.high)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self+-self.of(other)

    def __rsub__(self, other):
        return self.of(other)+-self

    def __mul__(self, other):
        other = self.of(other)
        corners = [a*b for a in (self.low, self.high)
                   for b in (other.low, other.high)]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.low*self.high > 0
        return Interval(1/self.high, 1/self.low)

    def __truediv__(self, other):
        return self*self.of(other).reciprocal()

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        answer = Interval(1)
        for _ in range(n):
            answer = answer*self
        return answer

    def encode(self):
        return [str(self.low), str(self.high)]


def logarithm(n, terms=192):
    """log n = 2 atanh((n-1)/(n+1)), with positive geometric tail."""
    assert n >= 1
    y = Q(n-1, n+1)
    value = 2*sum((y**(2*k+1)/Q(2*k+1) for k in range(terms)), Q(0))
    tail = 2*y**(2*terms+1)/(Q(2*terms+1)*(1-y*y))
    return Interval(value, value+tail)


def arctan_reciprocal(n, terms=40):
    value = sum((Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(terms)), Q(0))
    step = Q((-1)**terms, (2*terms+1)*n**(2*terms+1))
    return Interval(min(value, value+step), max(value, value+step))


def pi_interval():
    # Machin's identity; both arctangent arguments are in the principal range.
    return 16*arctan_reciprocal(5)-4*arctan_reciprocal(239)


def exponential(value):
    value = Interval.of(value)

    def positive(x):
        assert 0 <= x <= 4
        n = 80
        total = sum((x**k/Q(factorial(k)) for k in range(n+1)), Q(0))
        tail = x**(n+1)/Q(factorial(n+1))/(1-x/Q(n+2))
        return Interval(total, total+tail)

    def point(x):
        return positive(x) if x >= 0 else positive(-x).reciprocal()

    return Interval(point(value.low).low, point(value.high).high)


def flat_covariance(separation, chiral, pi):
    # Fourth derivative of the cubic B-spline has these five delta weights.
    # H6''''''''=-1/x²; all polynomial H6 terms cancel in this finite difference.
    total = Interval(0)
    for i in range(5):
        for j in range(5):
            d = abs(separation+i-j)
            if d:
                total += ((-1)**(i+j)*comb(4, i)*comb(4, j)*d**6)*logarithm(d)
    return total/(Q(2880 if chiral else 1440)*pi)


def build_certificate():
    pi = pi_interval()
    epsilon, ell, a = Q(1, 1000), Q(1, 200), Q(1, 4)
    # Source-window and conservative constants derived in CollapseFieldSource.md.
    assert 6*ell/4 <= a/exponential(a).high
    assert ell <= Q(1, 4) and 8 >= 4+ell
    c1_upper, c2_upper = Q(4, 3), Q(2)
    h, j = Q(47, 4), Q(119)
    assert exponential(a).high <= Q(4, 3)
    assert exponential(2*a).high <= Q(5, 3)
    assert exponential(4*h*ell).high <= Q(4, 3)
    assert exponential(16*ell).high <= Q(10, 9)
    outgoing_budget = Q(4, 3)*(5*h*h/12+j/6)/(4*Q(3))
    image_budget = 3*Q(4, 3)/(3*(1-a)*(8-ell+4*(1-a))**2)
    full_budget = outgoing_budget+20*Q(10, 9)/(4*Q(3))+image_budget
    assert outgoing_budget < 9 and full_budget < 11
    cases = []
    for name, chiral, budget in [('outgoing_gradient', True, Q(9)),
                                  ('full_derivative_radial', False, Q(11))]:
        v = flat_covariance(0, chiral, pi)
        c = flat_covariance(6, chiral, pi)
        error = budget*epsilon**2
        source_c = c+Interval(-error, error)
        assert source_c.high < Q(-1, 1000)
        variances, visibilities, probabilities = {}, {}, {}
        for sign, scalar in [('plus', 1), ('minus', -1)]:
            actual_v = 2*v+2*scalar*c+Interval(-4*error, 4*error)
            assert actual_v.low > 0
            z = exponential(-actual_v/Q(2))  # fixed coupling g=1
            variances[sign] = actual_v.encode()
            visibilities[sign] = z.encode()
            probabilities[sign] = ((1-z)/2).encode()
        # Hidden independent sign on the second pulse: both settings have this
        # SAME pointer visibility. This changes the apparatus, not the field.
        mixed = (Interval(*visibilities['plus'])+Interval(*visibilities['minus']))/2
        cases.append(dict(readout=name, flat_variance=v.encode(), flat_covariance=c.encode(),
                          eta_M2_upper=str(budget), covariance_error=str(error),
                          source_covariance=source_c.encode(), threshold='-1/1000',
                          threshold_margin_lower=str(Q(-1, 1000)-source_c.high),
                          source_signed_variances=variances, pointer_visibilities=visibilities,
                          minus_probabilities=probabilities,
                          hidden_sign_control=dict(same_one_pulse_laws=True,
                              setting_visibilities=dict(plus=mixed.encode(), minus=mixed.encode()),
                              observed_correlation='0', threshold_passes=False)))
    return dict(schema='bh-smoothness-local-pulse-bound-v1',
                model='1+1 conformal radial null-shell collapse, past Minkowski in-vacuum',
                clock='earned E=1 timelike proper time; horizon tau=0',
                geometry=dict(a=str(a), epsilon_over_M=str(epsilon),
                              ell_over_M=str(ell), shell_gap_over_M='8'),
                pulses=dict(generator='cubic B-spline: convolution of four unit boxes',
                            delta_nodes=[-2, -1, 0, 1, 2], delta_weights=[1, -4, 6, -4, 1],
                            outside_support_epsilon=[-5, -1], inside_support_epsilon=[1, 5],
                            l1_over_epsilon='1', coupling_g='1', hamiltonian_factor='g/2',
                            initial_pointer='+X', measured_pointer='X'),
                constants=dict(c1_upper=str(c1_upper), c2_upper=str(c2_upper),
                               h_upper=str(h), j_upper=str(j)), cases=cases,
                scope='Derived point-worldline covariance and exact Gaussian Ramsey probability '
                      'enclosures; not a numerical field solve or a finite-radius, 4D, '
                      'evaporation/pre-Page, Bell-fidelity or finite-host identification.')
