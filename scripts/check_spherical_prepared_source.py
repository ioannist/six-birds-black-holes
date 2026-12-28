#!/usr/bin/env python3
"""Independent finite-rank resolvent and physical center-tensor checks."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sys

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates/spherical_prepared_source_v1.json'
def enclosure(lo, hi):
    exponents = [abs(x.numerator).bit_length()-x.denominator.bit_length()
                 for x in (lo,hi) if x]
    scale = 2**max(192,192-min(exponents,default=0))
    return (Q(lo.numerator * scale // lo.denominator, scale),
            Q(-((-hi.numerator * scale) // hi.denominator), scale))


def op(a, b, kind):
    if kind == '+':
        return enclosure(a[0] + b[0], a[1] + b[1])
    if kind == '-':
        return enclosure(a[0] - b[1], a[1] - b[0])
    if kind == '*':
        vs = [x*y for x in a for y in b]
        return enclosure(min(vs), max(vs))
    assert kind == '/' and b[0] > 0
    return op(a, enclosure(1/b[1], 1/b[0]), '*')


def c(x):
    x = Q(x)
    return x, x


def exp_minus(x):
    # An alternating expansion; independent of the producer's exp(+x) tail.
    even = sum(((-x)**j/Q(factorial(j)) for j in range(129)), Q(0))
    odd = even + (-x)**129/Q(factorial(129))
    return enclosure(odd, even)


def basis(ell, x):
    e = exp_minus(x)
    ie = op(c(1), e, '/')
    sh = op(op(ie, e, '-'), c(2), '/')
    if ell == 0:
        return sh, e
    ch = op(op(ie, e, '+'), c(2), '/')
    return op(ch, op(sh, c(x), '/'), '-'), op(e, c(1+1/x), '*')


def resolvent_coefficient(ell, x, l1, l2, ratio):
    u, w = basis(ell, x)
    v, z = basis(ell, x*ratio)
    # Krein rank-two inverse, multiplied through to allow zero strengths.
    t = op(op(v, w, '*'), op(u, z, '*'), '-')
    assert t[0] > 0
    uw = op(u, w, '*')
    vz = op(v, z, '*')
    denominator = op(op(c(x*x), op(c(x*l1), uw, '*'), '+'),
                     op(c(x*l2), vz, '*'), '+')
    denominator = op(denominator, op(c(l1*l2), op(op(u, z, '*'), t, '*'), '*'), '+')
    numerator = op(op(c(l1*x), op(w, w, '*'), '*'),
                   op(c(l2*x), op(z, z, '*'), '*'), '+')
    numerator = op(numerator, op(c(l1*l2), op(op(w, z, '*'), t, '*'), '*'), '+')
    return op(numerator, denominator, '/'), op(w, u, '/')


def contained(stored, expected):
    lo, hi = map(Q, stored)
    assert lo <= expected[0] <= expected[1] <= hi
    assert hi-lo <= Q(1, 2**110)


def symbolic_checks():
    k, r = sp.symbols('k r', positive=True)
    for ell in (0, 1):
        u = sp.sinh(k*r)
        w = sp.exp(-k*r)
        if ell:
            u = sp.cosh(k*r) - sp.sinh(k*r)/(k*r)
            w *= 1+1/(k*r)
        assert sp.simplify(sp.expand((u*sp.diff(w,r)-sp.diff(u,r)*w).rewrite(sp.exp))+k) == 0
    x, l1, l2, u, w, v, z = sp.symbols('x l1 l2 u w v z', positive=True)
    t = v*w-u*z
    d = x*x+x*l1*u*w+x*l2*v*z+l1*l2*u*z*t
    n = x*l1*w*w+x*l2*z*z+l1*l2*w*z*t
    a = -l2*z*z/x
    b = 1+l2*v*z/x
    y = a*u+b*w
    transfer = -(a-l1*w*y/x)/(b+l1*u*y/x)
    assert sp.factor(transfer-n/d) == 0
    assert sp.factor(n*(x+l1*u*w)-l1*w*w*d-l2*x*x*z*z) == 0
    assert sp.factor(w*d-u*n-x*(x*w+l2*z*t)) == 0
    z = sp.symbols('z', positive=True)
    f = (z*z+3)*sp.sinh(z)-3*z*sp.cosh(z)
    assert sp.simplify(sp.diff(f,z)-z*(z*sp.cosh(z)-sp.sinh(z))) == 0


def center_and_gravity(data):
    # Cartesian Taylor coefficients of ALL angular Green terms surviving at center.
    a0, a1, k, pi = sp.symbols('a0 a1 k pi', positive=True)
    xs = sp.symbols('x:3'); ys = sp.symbols('y:3')
    rr = sum(t*t for t in xs); ss = sum(t*t for t in ys)
    xy = sum(t*s for t,s in zip(xs,ys,strict=True))
    green = -a0*k/(2*pi**2)*(1+k*k*(rr+ss)/6)-a1*k**3*xy/(6*pi**2)
    origin = {t:0 for t in (*xs,*ys)}
    normalization = k**3/(2*pi**2)
    temporal = sp.expand((-k*k*green).subs(origin)/normalization)
    spatial = [sp.expand(sp.diff(green,xs[j],ys[j]).subs(origin)/normalization) for j in range(3)]
    assert temporal == a0 and all(t == -a1/3 for t in spatial)
    density = (temporal+sum(spatial))/2
    pressure = spatial[0]+(temporal-sum(spatial))/2
    xi = sp.symbols('xi')
    density_xi = sp.expand(density+2*xi*(a0+a1))
    pressure_xi = sp.expand(pressure-sp.Rational(4,3)*xi*(a0+a1))
    expressions = dict(temporal=temporal, spatial_diagonal=spatial[0],
        minimal_density=density, minimal_pressure=pressure,
        conformal_density=density_xi.subs(xi,sp.Rational(1,6)),
        conformal_pressure=pressure_xi.subs(xi,sp.Rational(1,6)),
        coincidence_radial_quadratic=-(a0+a1)/3)
    for key, expression in expressions.items():
        assert [str(expression.coeff(a)) for a in (a0,a1)] == data['center'][key]
    gravity = dict(mass_r3_over_pi=4*density/3,
        lapse_r2_over_Gpi=2*(density/3+pressure),
        optical_r3_over_Gpi=sp.expand((4*density/3-2*(density/3+pressure))/3),
        ricci_center_over_Gpi=8*(density-3*pressure),
        physical_radial_potential_center_over_Gpi=4*(pressure-density/3))
    for key, expression in gravity.items():
        expression = sp.expand(expression)
        assert [str(expression.coeff(a)) for a in (a0,a1)] == data['first_order_gravity'][key]
    assert sp.expand(-density_xi+3*pressure_xi) == sp.expand((1-6*xi)*(a0+a1))
    # At order r^2, l=2 contributes.  Derive the jet from independent
    # regular spherical-mode Taylor series, retaining angular gradients.
    r = sp.symbols('r')
    ks = sp.symbols('K0:3')
    radial = [1+r*r/6+r**4/120,
              r/3+r**3/30+r**5/840,
              r*r/15+r**4/210]
    time = sum((2*l+1)*ks[l]*radial[l]**2 for l in range(3))
    br = -sum((2*l+1)*ks[l]*sp.diff(radial[l],r)**2 for l in range(3))
    bt = -sum((2*l+1)*l*(l+1)*ks[l]*radial[l]**2/r**2 for l in (1,2))
    rho2 = sp.expand((time+br+bt)/2).coeff(r,2)
    pr2 = sp.expand((time+br-bt)/2).coeff(r,2)
    pt2 = sp.expand((time-br)/2).coeff(r,2)
    jets = dict(minimal_density_r2=rho2,minimal_radial_pressure_r2=pr2,
        minimal_tangential_pressure_r2=pt2,coincidence_r4=-sp.expand(time).coeff(r,4))
    for key, expression in jets.items():
        assert [str(expression.coeff(a)) for a in ks] == data['source_jets'][key]
    assert sp.expand(2*pr2+2*(pr2-pt2)) == 0


def check(data):
    assert data['schema'] == 'bh-spherical-prepared-source-v1'
    expected = []
    for name,l1,l2,ratio,xs in [
        ('single_finite',Q(16),Q(0),Q(51,50),[Q(1,4),Q(1),Q(2)]),
        ('two_positive',Q(4096),Q(8192),Q(51,50),[Q(1,4),Q(1),Q(2)]),
        ('canonical_exterior',Q(199,50)*2**4096,Q(199,50)*2**4096,
         Q(201,199),[Q(1,2),Q(2)]),
        ('no_barriers',Q(0),Q(0),Q(51,50),[Q(1)])]:
        for ell in (0,1):
            for x in xs:
                expected.append((name,ell,x,l1,l2,ratio))
    assert len(data['cases']) == len(expected) == 18
    for row,(name,ell,x,l1,l2,ratio) in zip(data['cases'],expected,strict=True):
        assert row['name'] == name and row['ell'] == ell
        assert list(map(Q,[row['kappaR'],row['inner_lambdaR'],row['outer_lambdaR'],row['radius_ratio']])) == [x,l1,l2,ratio]
        actual, limit = resolvent_coefficient(ell,x,l1,l2,ratio)
        contained(row['twice_a_over_pi'],actual)
        contained(row['dirichlet_twice_a_over_pi'],limit)
        if l1:
            assert 0 < actual[0] <= actual[1]
            if l1 < 2**100:
                assert actual[1] < limit[0]
            else:
                # At lambdaR~2^4096 the strict gap is below the interval grid.
                # Strictness follows from the independently checked positive
                # polynomial w*D-u*N=x*(x*w+lambda2*z*(v*w-u*z)).
                assert actual[0] <= limit[1] and limit[0] <= actual[1]
        else:
            assert actual == (Q(0),Q(0))
    center_and_gravity(data)
    bounds = data['integral_bound']
    assert bounds == dict(J0_dirichlet='pi^5/240', zeta3_strict_lower='9/8',
        pi_squared_strict_upper='10', J1_minus_5J0_dirichlet_strict_lower_over_pi='1/96',
        finite_J1_loss_strict_upper_numerator='60', minimum_lambdaR='4096',
        J1_minus_5J0_finite_strict_lower_over_pi='1/192',
        minimal_density_strict_upper_times_pi_squared_R4_over_hbar='-1/768',
        conformal_density_strict_upper_times_pi_squared_R4_over_hbar='-1/2304')
    assert sum((Q(1,n**3) for n in range(1,4)),Q(0)) > Q(9,8)
    assert Q(3,4)*Q(9,8)+Q(10,8)-Q(100,48) == Q(1,96)
    assert Q(60,4096) < Q(3,192)
    assert Q(1,96)-Q(1,192) == Q(1,192)
    assert Q(1,192)/4 == Q(1,768) and Q(1,192)/12 == Q(1,2304)
    assert data['finite_width_sign'] == dict(minimum_radial_mass_times_R='65536',
        maximum_radial_mass_times_width='1',low_frequency_deficit_numerator='480',
        tail_prefactor_over_pi='3/2',minimum_tail_start='4096',
        exponential_lower_power='4',finite_gap_strict_lower_over_pi='1/192')
    # The compact-layer proof bounds exp(-z) by 24/z^4.  Use pi<4
    # in the tail and pi>3 for the retained strict gap.
    width_deficit = Q(480,65536)+Q(3,2)*4*(4096+2)*Q(24,4096**4)
    assert width_deficit < Q(3,192)
    assert 2**4096 > 4096 and Q(199,50)>1
    assert data['actual_source_envelope'] == dict(stress_times_d5_over_hbar_V1='3/(64*pi^3)',
        domain='inner ball |x|<=a<R1; d=R1-a; V1=integral_R3 V')
    # Free-resolvent derivative envelopes: integrate exp(-2k*d) k^2
    # and exp(-2k*d)(k*d+1)^2, including the factor 1/(16*pi^3).
    time_coefficient = Q(factorial(2),2**3)/16
    spatial_coefficient = (Q(factorial(2),2**3)+Q(2*factorial(1),2**2)+Q(1,2))/16
    assert time_coefficient == Q(1,64) and spatial_coefficient == Q(5,64)
    assert (time_coefficient+spatial_coefficient)/2 == Q(3,64)
    assert data['canonical_inner_response'] == dict(ball_radius_over_M='1',
        shell_radius_strict_lower_over_M='2',shell_radius_strict_upper_over_M='5',
        total_potential_measure_strict_upper_over_pi_lambda_M2='400',
        stress_strict_upper_hbar_over_M4_power_two='4098',
        metric_response_strict_upper_Ghbar_over_M2_power_two='4102',
        response_strict_upper_a2_power_two='4107',
        existing_mass_condition_response_strict_upper_power_two='-1000',
        order='first gravitational variation only')
    assert Q(833,800)>1 and Q(857,800)**2<Q(5,2)**3
    assert Q(2)<Q(199,50)<Q(201,50)<Q(5)
    assert 4*4*5**2 == 400
    assert Q(3*400,64*9)<4  # pi^2>9 gives B<2^4098*hbar/M^4.
    assert Q(8*4,3)<16 and 6*4<32
    assert 4107-3000-2**170 < -1000
    assert data['center']['higher_angular_center_terms'] == 'zero for ell>=2; interior Green difference analytic'
    assert data['scope'] == dict(actual_four_dimensional_point_splitting=True,
        all_angular_center_terms_retained=True, all_frequency_proof='written analytic',
        actual_first_order_inner_gravity=True, coupled_nonlinear_preparation=False,
        shell_self_energy_renormalized=False, collapse_receiver_return=False,
        old_bare_conformal_result_retracted=False)
    assert data['old_model_runs'] == 0
    return dict(spectral_cases=18, physical_center_tensor_components=7,
        first_order_gravity_returns=5, independent_resolvent_identity=1,
        radial_source_jet_components=4, finite_width_sign_arithmetic=1,
        actual_inner_metric_scale=1,all_frequency_sign_arithmetic=1, old_model_runs=0)


def corruption_checks(data):
    mutations = [
        lambda d:d['cases'][0].update(ell=1),
        lambda d:d['cases'][4].update(twice_a_over_pi=['0','0']),
        lambda d:d['cases'][10].update(inner_lambdaR='1'),
        lambda d:d['center'].update(spatial_diagonal=['0','1/3']),
        lambda d:d['center'].update(minimal_density=['1/2','0']),
        lambda d:d['center'].update(conformal_density=['1/6','-1/6']),
        lambda d:d['integral_bound'].update(minimum_lambdaR='16'),
        lambda d:d['first_order_gravity'].update(ricci_center_over_Gpi=['0','0']),
        lambda d:d['scope'].update(coupled_nonlinear_preparation=True),
        lambda d:d['scope'].update(shell_self_energy_renormalized=True),
        lambda d:d['scope'].update(collapse_receiver_return=True),
        lambda d:d['scope'].update(all_angular_center_terms_retained=False),
        lambda d:d['source_jets'].update(minimal_density_r2=['1/9','0','0']),
        lambda d:d['finite_width_sign'].update(minimum_radial_mass_times_R='16'),
        lambda d:d['canonical_inner_response'].update(order='full nonlinear existence')]
    for mutate in mutations:
        bad = deepcopy(data)
        mutate(bad)
        try:
            check(bad)
        except (AssertionError,KeyError,ValueError):
            continue
        raise AssertionError('corrupted physical-source certificate accepted')
    return len(mutations)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write:
        sys.path.insert(0, str(ROOT/'src'))
        from six_birds_bh.spherical_prepared_source import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    symbolic_checks()
    data = json.loads(CERT.read_text())
    result = check(data)
    result['corruptions_rejected'] = corruption_checks(data)
    result['certificate_sha256'] = hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
