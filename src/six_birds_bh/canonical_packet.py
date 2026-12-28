"""Exact finite-window canonical-source bound, not a prescribed TMS state.

The Fourier/current source law is derived in CanonicalCaptureSource.md.
This producer evaluates its spline, CCR, physical-domain and error inputs
using rational arithmetic and enclosure primitives; no covariance is fitted.
"""
from fractions import Fraction as Q

from .smoothness_pulse import Interval, exponential


def square_integral(polynomial, low, high):
    squared = [Q(0)]*(2*len(polynomial)-1)
    for i, a in enumerate(polynomial):
        for j, b in enumerate(polynomial):
            squared[i+j] += a*b
    return sum((a*(high**(i+1)-low**(i+1))/Q(i+1)
                for i, a in enumerate(squared)), Q(0))


def derivative(polynomial):
    return [i*a for i, a in enumerate(polynomial)][1:]


def build_certificate():
    inner = [Q(2,3), Q(0), Q(-4), Q(4)]
    outer = [Q(4,3), Q(-4), Q(4), Q(-4,3)]
    i0 = 2*(square_integral(inner,Q(0),Q(1,2))+square_integral(outer,Q(1,2),Q(1)))
    j0 = 2*(square_integral(derivative(inner),Q(0),Q(1,2))+
            square_integral(derivative(outer),Q(1,2),Q(1)))
    omega, length, radius = Q(3,10), Q(32), Q(1,1000)
    normalization = 4/(omega*length*i0)
    c0_squared = j0/i0
    assert c0_squared < Q(12,5)**2
    assert 4*Q(12,5)/(omega*length) == 1
    # Actual past-ray derivative bounds, normalized by powers of M.
    m, m1, m2, m3 = Q(3,5), Q(16,9), Q(20,9), Q(45568,6561)
    eta_upper = (m1*m3/6+m2*m2/4)/(12*m*m)  # pi>3
    assert eta_upper < 1
    entry_error = normalization*radius**2
    duan_error = 8*entry_error
    assert duan_error < Q(1,35)
    flat_upper, actual_upper = Q(68,35), Q(68,35)+duan_error
    assert actual_upper < Q(69,35) < 2
    visibility_product = exponential(-Interval(actual_upper)/2)
    boundary = exponential(Q(-1))
    assert visibility_product.low > boundary.high
    # A positive support gap is retained even though it is very small.
    # Using 2<e<3 avoids rounding exp(-64) down to zero.
    gap_bounds = [radius/Q(3**64), radius/Q(2**64)]
    proper_rate = 2/exponential(Q(163,80)).high
    assert proper_rate > Q(1,9)
    assert Q(1,100)*Q(1,9) > radius
    controls=[]
    for n in [Q(0),Q(1,8),Q(1,2)]:
        w=2+4*n
        controls.append(dict(mean_occupation_per_mode=str(n),duan=str(w),
                             visibility_product=exponential(-w/2).encode(),
                             strictly_entangled=False))
    return dict(schema='bh-canonical-collapse-packet-bound-v1',
        source='past Minkowski in-vacuum, reflected 1+1 conformal null-shell field',
        comparison='signed-s vacuum used only for a proved covariance comparison',
        spline=dict(inner_coefficients=[str(x) for x in inner],
                    outer_coefficients=[str(x) for x in outer],
                    breakpoints=['0','1/2','1'],regularity='C2 compact',
                    squared_norm=str(i0),derivative_squared_norm=str(j0)),
        modes=dict(omega=str(omega),log_halfwidth=str(length),radius_over_M=str(radius),
                   normalization_squared=str(normalization),
                   c0_squared=str(c0_squared),c0_upper='12/5',
                   inner_gap_over_M=[str(x) for x in gap_bounds],
                   signs=dict(outgoing_X='cos',outgoing_P='-sin',interior_X='cos',interior_P='sin'),
                   ccr='[X_out,P_out]=[X_in,P_in]=i; cross commutators zero',
                   out_of_central_frequency_band_weight_upper=str(c0_squared/(omega*length)**2),
                   entire_frequency_spectrum_retained=True),
        physical_domain=dict(a='1/4',shell_gap_over_M='8',proper_halfwindow_over_M='1/100',
                             proper_s_rate_lower='1/9',
                             p_jacobian_lower=str(m),p_jacobian_upper=str(m1),
                             p_second_M_upper=str(m2),p_third_M2_upper=str(m3),
                             eta_M2_upper='1'),
        covariance=dict(order=['X_out','P_out','X_in','P_in'],
                        source_formula='Re integral f_i(s) f_j(sprime) W_p(s,sprime) ds dsprime',
                        comparison_formula='[[A,0,-C,0],[0,B,0,D],[-C,0,A,0],[0,D,0,B]]; A,B,C,D are derived full-spectrum Fourier integrals',
                        all_entry_error=str(entry_error),entries_covered=16,
                        duan_error=str(duan_error)),
        witness=dict(flat_duan_upper=str(flat_upper),source_duan_upper=str(actual_upper),
                     separable_lower='2',strict_margin_lower=str(2-actual_upper),
                     fixed_coupling_g='1',hamiltonian_factor='g/2',
                     separate_contexts=['X_out+X_in','P_out-P_in'],
                     source_visibility_product_lower=visibility_product.encode(),
                     separable_visibility_product_upper=boundary.encode(),
                     gaussian_law='z_X*z_P=exp(-g^2*Duan/2)'),
        separable_controls=controls,
        scope='Source-derived canonical field entanglement and point Ramsey-law witness. '
              'No numerical Fourier quadrature, zero negative-frequency tail, captured Bell pair, '
              'finite-radius bill, original finite-host/evaporation-clock or 4D identification.')
