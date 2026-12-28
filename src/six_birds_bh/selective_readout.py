"""Exact enclosures for the actual period-matched two-pulse selector.

These are two-dimensional Hamiltonian blocks, not an installed ideal
number projector or a simulation of the entire field apparatus.
"""
from fractions import Fraction as Q
from math import isqrt

from .smoothness_pulse import Interval as I, pi_interval


def sqrt_interval(x):
    x = Q(x)
    d = 10**40
    k = isqrt((x.numerator*d*d)//x.denominator)
    assert Q(k*k, d*d) <= x <= Q((k+1)**2, d*d)
    return I(Q(k, d), Q(k+1, d))


def complex_add(z, w):
    return z[0]+w[0], z[1]+w[1]


def complex_mul(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def matrix_mul(a, b):
    return [[complex_add(complex_mul(a[j][0], b[0][k]),
                         complex_mul(a[j][1], b[1][k]))
             for k in range(2)] for j in range(2)]


def pulse(m, q=1000):
    assert q % 4 == 0
    if m == 0:
        return [[(I(0), I(0)), (I(0), I(-1))],
                [(I(0), I(-1)), (I(0), I(0))]]
    r = sqrt_interval(Q(m*m)+Q(1, q*q))
    angle = pi_interval()/(2*q*(r+abs(m)))
    assert 0 < angle.low <= angle.high < Q(1, 1000)
    sine = I(angle.low-angle.low**3/6,
             angle.high-angle.high**3/6+angle.high**5/120)
    cosine = I(1-angle.high**2/2,
               1-angle.low**2/2+angle.high**4/24)
    z = (m*sine)/r
    off = -sine/(q*r)
    return [[(cosine, z), (I(0), off)],
            [(I(0), off), (cosine, -z)]]


def encode_matrix(a):
    return [[[re.encode(), im.encode()] for re, im in row] for row in a]


def build_certificate():
    rows = []
    for n in (0, 1, 2, 3, 16, 255, 65535, 65536, 2**32):
        a = matrix_mul(pulse(n-1), pulse(n))
        rows.append(dict(occupation=n, matrix=encode_matrix(a),
                         ideal='-iX' if n < 2 else 'I'))
    return dict(schema='bh-selective-readout-v1', q=1000,
        hamiltonian='chi*(N-j)*P_e+(chi/(2*q))*X',
        pulse_duration='pi*q/chi', settings=[0, 1], blocks=rows,
        uniform_bound=dict(per_off_resonant_pulse='pi/(4*q)',
                           four_pulses_less_than='1/250',
                           negative_detuning_included=True),
        low_level_coherence='common success and failure amplitudes for n=0,1',
        native_calls=dict(H=7, S=10, CX=1, measurements=4, fresh_qubits=4),
        analog_calls=dict(selective=4, conditional_exchange=2),
        source_compression_error='1/250', total_control_error='4/250',
        field_access_error='1/250', used_error_upper='6/250',
        remaining_total_allowance='4/250',
        microscopic=dict(K=65536, d=2**27, detuning_over_chi=str(2**55),
            carrier_over_chi_lower=str(2**128), four_driven_errors_upper='1/512',
            further_calibration_upper='1/500'),
        receiver_join=dict(sensor_norm_squared_upper='1400/429',
            sensor_derivative_squared_upper='2240/11',
            delta='1/1208925819614629174706176', rho_over_r='2^-160/60',
            rho_over_M_lower='2^-546', carrier_power=1110,
            gaussian_access_bound=str(Q(12*17**12,2**80)),
            station_access_time_over_M='21/100', readout_time_over_M='3/50',
            central_message_time_over_M='1/45', central_record_time_over_M='263/900',
            final_clock_over_M='1/3', central_threshold_margin_lower='653/40500'),
        controls=dict(only_j0_comparison_bell='4/9',
            missing_both_S_comparison_bell='16/81',
            fail_flags_ignored_on_2_0_bell='1/2',
            fail_flags_retained_on_2_0_bell='0'),
        scope='Finite actual spin-Hamiltonian block enclosures and bound arithmetic. '
              'No full field/Rabi simulation, physical mirror, native analog compilation, '
              'source-clock recognition or milestone acceptance.')
