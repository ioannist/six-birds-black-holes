"""Exact spectral witness for a spherical prepared scalar vacuum.

The producer propagates an exterior decaying solution through two shells.
The independent checker uses the finite-rank free-resolvent formula and
Cartesian point splitting.  Analytic all-frequency/all-angular arguments
remain in SphericalPreparedVacuumReturn.md; this is not a gravity solver.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


def rounded(lo, hi):
    exponents = [abs(x.numerator).bit_length()-x.denominator.bit_length()
                 for x in (lo,hi) if x]
    grid = 2**max(160,160-min(exponents,default=0))
    return (Q(lo.numerator * grid // lo.denominator, grid),
            Q(-((-hi.numerator * grid) // hi.denominator), grid))


def add(a, b):
    return rounded(a[0] + b[0], a[1] + b[1])


def neg(a):
    return -a[1], -a[0]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    v = [x * y for x in a for y in b]
    return rounded(min(v), max(v))


def div(a, b):
    assert b[0] > 0
    return mul(a, rounded(1 / b[1], 1 / b[0]))


def const(x):
    x = Q(x)
    return x, x


@lru_cache(None)
def exp_negative(x):
    # Positive Taylor series for exp(x), with a geometric remainder.
    n = 96
    s = sum((x**j / Q(factorial(j)) for j in range(n + 1)), Q(0))
    upper = s + x**(n + 1) / Q(factorial(n + 1)) / (1 - x / (n + 2))
    return rounded(1 / upper, 1 / s)


def radial_basis(ell, x):
    e = exp_negative(x)
    ie = div(const(1), e)
    sinh = mul(const(Q(1, 2)), sub(ie, e))
    if ell == 0:
        return sinh, e
    assert ell == 1
    cosh = mul(const(Q(1, 2)), add(ie, e))
    u = sub(cosh, div(sinh, const(x)))
    w = mul(e, const(1 + 1 / x))
    assert u[0] > 0 and w[0] > 0
    return u, w


def transfer_coefficient(ell, x, inner, outer, radius_ratio):
    u1, w1 = radial_basis(ell, x)
    u2, w2 = radial_basis(ell, x * radius_ratio)
    # Outside the outer shell y=w.  Across a positive shell y'_in=y'_out-lambda*y.
    a = neg(mul(const(outer / x), mul(w2, w2)))
    b = add(const(1), mul(const(outer / x), mul(u2, w2)))
    y1 = add(mul(a, u1), mul(b, w1))
    c = sub(a, mul(const(inner / x), mul(w1, y1)))
    d = add(b, mul(const(inner / x), mul(u1, y1)))
    assert d[0] > 0
    return div(neg(c), d), div(w1, u1)


def display(a):
    scale = 2**120
    return [str(Q(a[0].numerator * scale // a[0].denominator, scale)),
            str(Q(-((-a[1].numerator * scale) // a[1].denominator), scale))]


def cases():
    for name, inner, outer, ratio, xs in [
        ('single_finite', Q(16), Q(0), Q(51, 50), [Q(1, 4), Q(1), Q(2)]),
        ('two_positive', Q(4096), Q(8192), Q(51, 50), [Q(1, 4), Q(1), Q(2)]),
        ('canonical_exterior', Q(199, 50) * 2**4096,
         Q(199, 50) * 2**4096, Q(201, 199), [Q(1, 2), Q(2)]),
        ('no_barriers', Q(0), Q(0), Q(51, 50), [Q(1)])]:
        for ell in (0, 1):
            for x in xs:
                yield name, ell, x, inner, outer, ratio


def build_certificate():
    rows = []
    for name, ell, x, inner, outer, ratio in cases():
        b, limit = transfer_coefficient(ell, x, inner, outer, ratio)
        rows.append(dict(name=name, ell=ell, kappaR=str(x),
            inner_lambdaR=str(inner), outer_lambdaR=str(outer),
            radius_ratio=str(ratio), twice_a_over_pi=display(b),
            dirichlet_twice_a_over_pi=display(limit)))
    return dict(schema='bh-spherical-prepared-source-v1', cases=rows,
        center=dict(temporal=['1', '0'], spatial_diagonal=['0', '-1/3'],
            minimal_density=['1/2', '-1/2'], minimal_pressure=['1/2', '1/6'],
            conformal_density=['5/6', '-1/6'], conformal_pressure=['5/18', '-1/18'],
            coincidence_radial_quadratic=['-1/3', '-1/3'],
            higher_angular_center_terms='zero for ell>=2; interior Green difference analytic'),
        source_jets=dict(minimal_density_r2=['1/9','0','-1/9'],
            minimal_radial_pressure_r2=['1/9','2/15','1/45'],
            minimal_tangential_pressure_r2=['2/9','4/15','2/45'],
            coincidence_r4=['-2/45','-1/15','-1/45']),
        integral_bound=dict(J0_dirichlet='pi^5/240', zeta3_strict_lower='9/8',
            pi_squared_strict_upper='10',
            J1_minus_5J0_dirichlet_strict_lower_over_pi='1/96',
            finite_J1_loss_strict_upper_numerator='60', minimum_lambdaR='4096',
            J1_minus_5J0_finite_strict_lower_over_pi='1/192',
            minimal_density_strict_upper_times_pi_squared_R4_over_hbar='-1/768',
            conformal_density_strict_upper_times_pi_squared_R4_over_hbar='-1/2304'),
        finite_width_sign=dict(minimum_radial_mass_times_R='65536',
            maximum_radial_mass_times_width='1',
            low_frequency_deficit_numerator='480', tail_prefactor_over_pi='3/2',
            minimum_tail_start='4096', exponential_lower_power='4',
            finite_gap_strict_lower_over_pi='1/192'),
        first_order_gravity=dict(mass_r3_over_pi=['2/3', '-2/3'],
            lapse_r2_over_Gpi=['4/3', '0'],
            optical_r3_over_Gpi=['-2/9', '-2/9'],
            ricci_center_over_Gpi=['-8', '-8'],
            physical_radial_potential_center_over_Gpi=['4/3', '4/3']),
        actual_source_envelope=dict(stress_times_d5_over_hbar_V1='3/(64*pi^3)',
            domain='inner ball |x|<=a<R1; d=R1-a; V1=integral_R3 V'),
        canonical_inner_response=dict(ball_radius_over_M='1',
            shell_radius_strict_lower_over_M='2',shell_radius_strict_upper_over_M='5',
            total_potential_measure_strict_upper_over_pi_lambda_M2='400',
            stress_strict_upper_hbar_over_M4_power_two='4098',
            metric_response_strict_upper_Ghbar_over_M2_power_two='4102',
            response_strict_upper_a2_power_two='4107',
            existing_mass_condition_response_strict_upper_power_two='-1000',
            order='first gravitational variation only'),
        scope=dict(actual_four_dimensional_point_splitting=True,
            all_angular_center_terms_retained=True, all_frequency_proof='written analytic',
            actual_first_order_inner_gravity=True, coupled_nonlinear_preparation=False,
            shell_self_energy_renormalized=False, collapse_receiver_return=False,
            old_bare_conformal_result_retracted=False), old_model_runs=0)
