#!/usr/bin/env python3
"""Independent rational matrix enclosures for the new two-pulse readout."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from math import factorial, isqrt
from pathlib import Path
import sys

from check_smoothness_pulse import pi_bounds

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/selective_readout_v1.json'


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    v = [x*y for x in a for y in b]
    return min(v), max(v)


def reciprocal(a):
    assert a[0] > 0
    return 1/a[1], 1/a[0]


def scale(a, x):
    return mul(a, (Q(x), Q(x)))


def cadd(z, w):
    return add(z[0], w[0]), add(z[1], w[1])


def cmul(z, w):
    return add(mul(z[0], w[0]), neg(mul(z[1], w[1]))), add(mul(z[0], w[1]), mul(z[1], w[0]))


def power_series(x, sine):
    # Alternating terms decrease on the only range used, 0<x<1/1000.
    value = sum(((-1)**k*x**(2*k+int(sine))/factorial(2*k+int(sine))
                 for k in range(6)), Q(0))
    term = x**(12+int(sine))/factorial(12+int(sine))
    return value, value+term


def actual_block(m):
    zero = (Q(0), Q(0)); one = (Q(1), Q(1)); minus = (Q(-1), Q(-1))
    if m == 0:
        return [[(zero, zero), (zero, minus)], [(zero, minus), (zero, zero)]]
    v = Q(m*m)+Q(1, 1000**2)
    d = 10**38
    k = isqrt(v.numerator*d*d//v.denominator)
    r = Q(k, d), Q(k+1, d)
    angle = scale(mul(pi_bounds(), reciprocal(add(r, (Q(abs(m)), Q(abs(m)))))), Q(1, 2000))
    assert 0 < angle[0] <= angle[1] < Q(1, 1000)
    s = power_series(angle[0], True)[0], power_series(angle[1], True)[1]
    c = power_series(angle[1], False)[0], power_series(angle[0], False)[1]
    z = scale(mul(s, reciprocal(r)), m)
    off = scale(mul(s, reciprocal(r)), Q(-1, 1000))
    return [[(c, z), (zero, off)], [(zero, off), (c, neg(z))]]


def check(data):
    assert data['schema'] == 'bh-selective-readout-v1' and data['q'] == 1000
    assert data['hamiltonian'] == 'chi*(N-j)*P_e+(chi/(2*q))*X'
    assert data['pulse_duration'] == 'pi*q/chi' and data['settings'] == [0, 1]
    assert [row['occupation'] for row in data['blocks']] == [0, 1, 2, 3, 16, 255, 65535, 65536, 2**32]
    entries = 0
    for row in data['blocks']:
        n = row['occupation']
        a, b = actual_block(n-1), actual_block(n)
        expected = [[cadd(cmul(a[j][0], b[0][k]), cmul(a[j][1], b[1][k]))
                     for k in range(2)] for j in range(2)]
        assert row['ideal'] == ('-iX' if n < 2 else 'I')
        errors = [[Q(0)]*2 for _ in range(2)]
        for j in range(2):
            for k in range(2):
                for axis in range(2):
                    low, high = map(Q, row['matrix'][j][k][axis])
                    lo, hi = expected[j][k][axis]
                    assert low <= lo <= hi <= high
                    assert high-low < Q(1, 10**12)
                    target = Q(-int(j != k)) if n < 2 and axis == 1 else Q(int(j == k)) if n >= 2 and axis == 0 else Q(0)
                    errors[j][k] += max(abs(low-target), abs(high-target))
                entries += 1
        # Max row/column l1 bounds dominate the spectral norm.
        assert max([sum(r) for r in errors]+[errors[0][k]+errors[1][k] for k in range(2)]) < Q(1, 250)
    assert pi_bounds()[1]/1000 < Q(1, 250)
    assert data['uniform_bound'] == dict(per_off_resonant_pulse='pi/(4*q)',four_pulses_less_than='1/250',negative_detuning_included=True)
    assert data['low_level_coherence'] == 'common success and failure amplitudes for n=0,1'
    assert data['native_calls'] == dict(H=7, S=10, CX=1, measurements=4, fresh_qubits=4)
    assert data['analog_calls'] == dict(selective=4, conditional_exchange=2)
    assert [data[x] for x in ('source_compression_error','total_control_error','field_access_error','used_error_upper','remaining_total_allowance')] == ['1/250','4/250','1/250','6/250','4/250']
    assert data['microscopic'] == dict(K=65536,d=2**27,detuning_over_chi=str(2**55),carrier_over_chi_lower=str(2**128),four_driven_errors_upper='1/512',further_calibration_upper='1/500')
    assert Q(1,512)+Q(1,500) < Q(1,250)
    assert Q(1,512)+Q(1,2**21)+Q(1,500) < Q(1,250)
    assert Q(6,250)+Q(4,250) == Q(1,25)
    assert Q(1199,1620)-Q(6,250) > Q(7,10)
    assert data['receiver_join'] == dict(sensor_norm_squared_upper='1400/429',
        sensor_derivative_squared_upper='2240/11',
        delta='1/1208925819614629174706176',rho_over_r='2^-160/60',
        rho_over_M_lower='2^-546',carrier_power=1110,
        gaussian_access_bound=str(Q(12*17**12,2**80)),
        station_access_time_over_M='21/100',readout_time_over_M='3/50',
        central_message_time_over_M='1/45',central_record_time_over_M='263/900',
        final_clock_over_M='1/3',central_threshold_margin_lower='653/40500')
    assert Q(1400,429)<4 and Q(2240,11)<400
    assert 60000<2**16 and 370+160+16==546
    assert Q(12*17**12,2**80)<Q(1,2**16)<Q(1,250)
    assert Q(21,100)+Q(3,50)+Q(1,45)==Q(263,900)<Q(293,1000)<Q(1,3)
    assert Q(1199,1620)-Q(6,250)-Q(7,10)==Q(653,40500)
    # Exact comparison controls from the implemented zero/one transfer phases.
    assert data['controls'] == dict(only_j0_comparison_bell='4/9',missing_both_S_comparison_bell='16/81',fail_flags_ignored_on_2_0_bell='1/2',fail_flags_retained_on_2_0_bell='0')
    assert Q(1,2)*(1-Q(1,9)) == Q(4,9)
    assert Q(1,2)*(1-Q(1,9))*(1-Q(1,3))**2 == Q(16,81)
    return dict(actual_blocks=len(data['blocks']), complex_entries=entries,
                source_controls=4, old_model_runs=0)


def corruptions(data):
    changes=[lambda x:x.update(q=2000),lambda x:x.update(settings=[0]),
             lambda x:x['blocks'][0]['matrix'][0][1].__setitem__(1,['0','0']),
             lambda x:x['blocks'][0].update(ideal='I'),
             lambda x:x['uniform_bound'].update(negative_detuning_included=False),
             lambda x:x['native_calls'].update(S=0),
             lambda x:x.update(total_control_error='0'),
             lambda x:x['microscopic'].update(d=1),
             lambda x:x['receiver_join'].update(carrier_power=128),
             lambda x:x['receiver_join'].update(central_message_time_over_M='0'),
             lambda x:x['controls'].update(fail_flags_retained_on_2_0_bell='1/2')]
    for change in changes:
        damaged=deepcopy(data); change(damaged)
        try: check(damaged)
        except (AssertionError,KeyError,ValueError): continue
        raise AssertionError('corrupted selector accepted')
    return len(changes)


def main():
    p=argparse.ArgumentParser(); p.add_argument('--write',action='store_true'); args=p.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.selective_readout import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    data=json.loads(CERT.read_text()); result=check(data)
    result['corruptions_rejected']=corruptions(data)
    result['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__': main()
