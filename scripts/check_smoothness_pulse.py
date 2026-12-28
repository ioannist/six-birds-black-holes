#!/usr/bin/env python3
"""Check the new source-bound witness; no accepted model is rerun.

Independent baseline check uses the collapsed eighth finite difference,
rational atanh series with a different truncation, and coarse source bounds.
"""
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/smoothness_pulse_v1.json'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


@lru_cache(None)
def log_bounds(n):
    t, N = Q(n-1, n+1), 224
    low = sum((2*t**(2*k+1)/Q(2*k+1) for k in range(N)), Q(0))
    return low, low+2*t**(2*N+1)/Q(2*N+1)/(1-t*t)


def linear_bounds(coefficients):
    low = high = Q(0)
    for n, coefficient in coefficients.items():
        a, b = log_bounds(n)
        low += coefficient*(a if coefficient >= 0 else b)
        high += coefficient*(b if coefficient >= 0 else a)
    return low, high


def inside(encoded, bounds, label):
    low, high = map(Q, encoded)
    require(low <= bounds[0] <= bounds[1] <= high, label)
    require(high-low < Q(1, 10**14), label+' enclosure width')


def pi_bounds():
    # Independent alternating-series Machin enclosure, N=48.
    intervals = []
    for n in (5, 239):
        s = sum((Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(48)), Q(0))
        intervals.append((s, s+Q(1, 97*n**97)))
    a, b = intervals
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]


def exp_bounds(x):
    if x < 0:
        low, high = exp_bounds(-x)
        return 1/high, 1/low
    n = 96
    value = sum((x**k/Q(factorial(k)) for k in range(n+1)), Q(0))
    return value, value+x**(n+1)/Q(factorial(n+1))/(1-x/Q(n+2))


def check(data):
    require(data['schema'] == 'bh-smoothness-local-pulse-bound-v1', 'schema')
    require(data['model'] == '1+1 conformal radial null-shell collapse, past Minkowski in-vacuum', 'source')
    require(data['clock'] == 'earned E=1 timelike proper time; horizon tau=0', 'physical clock')
    require(data['geometry'] == dict(a='1/4', epsilon_over_M='1/1000',
                                    ell_over_M='1/200', shell_gap_over_M='8'), 'source window')
    pulse = data['pulses']
    require(pulse == dict(generator='cubic B-spline: convolution of four unit boxes',
                         delta_nodes=[-2,-1,0,1,2], delta_weights=[1,-4,6,-4,1],
                         outside_support_epsilon=[-5,-1], inside_support_epsilon=[1,5],
                         l1_over_epsilon='1', coupling_g='1', hamiltonian_factor='g/2',
                         initial_pointer='+X', measured_pointer='X'), 'actual pulse apparatus')
    require(data['constants'] == dict(c1_upper='4/3',c2_upper='2',h_upper='47/4',j_upper='119'), 'source constants')
    # Verify the conservative analytic budgets, independent of producer arithmetic.
    require(exp_bounds(Q(1,4))[1] < Q(4,3), 'exp a')
    require(exp_bounds(Q(1,2))[1] < Q(5,3), 'exp 2a')
    require(exp_bounds(Q(47,200))[1] < Q(4,3), 'q kernel exponential')
    require(exp_bounds(Q(2,25))[1] < Q(10,9), 'v kernel exponential')
    a, ell = Q(1,4), Q(1,200)
    require(6*ell/4 < a/Q(4,3) and ell < Q(1,4) and 8 > 4+ell, 'actual source-window inequalities')
    require(Q(4,3)*(2+a)/(4*(1-a)**2) == Q(4,3), 'first log-Jacobian bound')
    require(Q(5,3)*(a*a+4*a+5)/(16*(1-a)**4) < 2, 'second log-Jacobian bound')
    require(Q(15,4)+6*Q(4,3) == Q(47,4), 'q first derivative constant')
    require(17+36*2+Q(45,2)*Q(4,3) == 119, 'q second derivative constant')
    require(Q(4,3)*(5*Q(47,4)**2/12+Q(119,6))/12 == Q(14853,1728), 'kernel cancellation consumer')
    require(3*Q(4,3)/(3*(1-a)*(8-ell+4*(1-a))**2) < Q(1,60), 'actual reflected-source image bound')
    require(Q(14853,1728) < 9, 'outgoing kernel budget')
    require(Q(14853,1728)+Q(50,27)+Q(1,60) < 11, 'radial kernel budget')
    pi = pi_bounds()
    require(pi[0] > 3, 'pi positivity')
    require(len(data['cases']) == 2, 'readout count')
    for case, name, divisor, budget in zip(data['cases'],
            ('outgoing_gradient','full_derivative_radial'), (2880,1440), (9,11)):
        require(case['readout'] == name and case['eta_M2_upper'] == str(budget), 'readout budget')
        # Self covariance collapses to two logs; cross covariance is one eighth difference.
        va, vb = linear_bounds({2:19968,3:-11664})
        ca, cb = linear_bounds({n:(-1)**(n-2)*comb(8,n-2)*n**6 for n in range(2,11)})
        v = (va/(divisor*pi[1]), vb/(divisor*pi[0]))
        c = (ca/(divisor*pi[0]), cb/(divisor*pi[1]))
        inside(case['flat_variance'], v, 'vacuum variance')
        inside(case['flat_covariance'], c, 'cross-horizon covariance')
        error = Q(budget, 10**6)
        require(Q(case['covariance_error']) == error, 'earned source error')
        clow, chigh = map(Q, case['source_covariance'])
        require(clow <= c[0]-error and chigh >= c[1]+error, 'physical correlation return')
        require(case['threshold'] == '-1/1000' and chigh < Q(-1,1000), 'fixed threshold')
        require(Q(case['threshold_margin_lower']) == Q(-1,1000)-chigh, 'actual margin')
        for sign, scale in [('plus',1),('minus',-1)]:
            low, high = map(Q, case['source_signed_variances'][sign])
            expected_low = 2*v[0]+2*scale*(c[0] if scale > 0 else c[1])-4*error
            expected_high = 2*v[1]+2*scale*(c[1] if scale > 0 else c[0])+4*error
            require(0 < low <= expected_low <= expected_high <= high, 'signed source variance')
            zl, zh = map(Q,case['pointer_visibilities'][sign])
            require(zl <= exp_bounds(-high/2)[0] and zh >= exp_bounds(-low/2)[1], 'exact Gaussian visibility')
            pl, ph = map(Q,case['minus_probabilities'][sign])
            require(pl <= (1-zh)/2 and ph >= (1-zl)/2, 'actual Born probability')
        control = case['hidden_sign_control']
        require(control['same_one_pulse_laws'] and control['observed_correlation']=='0'
                and control['threshold_passes'] is False, 'apparatus ablation')
        require(control['setting_visibilities']['plus']==control['setting_visibilities']['minus'], 'erased contrast')
        ml,mh=map(Q,control['setting_visibilities']['plus'])
        ap,am=case['pointer_visibilities']['plus'],case['pointer_visibilities']['minus']
        require(ml <= (Q(ap[0])+Q(am[0]))/2 and mh >= (Q(ap[1])+Q(am[1]))/2, 'actual sign mixture')
    return dict(physical_readouts=2,signed_pulse_returns=4,nonzero_coupling=1,
                cross_horizon_thresholds=2,apparatus_ablations=2,old_model_runs=0)


def corruptions(data):
    mutations = [lambda x:x['geometry'].update(epsilon_over_M='1/10'),
                 lambda x:x['geometry'].update(shell_gap_over_M='0'),
                 lambda x:x['pulses'].update(coupling_g='0'),
                 lambda x:x['pulses'].update(hamiltonian_factor='g'),
                 lambda x:x['pulses']['inside_support_epsilon'].__setitem__(0,-1),
                 lambda x:x['cases'][0].update(eta_M2_upper='0'),
                 lambda x:x['cases'][0].update(covariance_error='0'),
                 lambda x:x['cases'][0].update(flat_covariance=['0','0']),
                 lambda x:x['cases'][1].update(source_covariance=['0','0']),
                 lambda x:x['cases'][0].update(threshold='0'),
                 lambda x:x['cases'][0]['pointer_visibilities'].update(plus=['1','1']),
                 lambda x:x['cases'][1]['minus_probabilities'].update(minus=['0','0']),
                 lambda x:x['cases'][0]['hidden_sign_control'].update(threshold_passes=True)]
    for mutate in mutations:
        altered=deepcopy(data)
        mutate(altered)
        try:
            check(altered)
        except (AssertionError,KeyError,ValueError):
            continue
        raise AssertionError('corrupted pulse certificate accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.smoothness_pulse import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    data=json.loads(CERT.read_text())
    counts=check(data)
    counts['corruptions_rejected']=corruptions(data)
    counts['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(counts,sort_keys=True))


if __name__=='__main__':
    main()
