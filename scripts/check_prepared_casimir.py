#!/usr/bin/env python3
"""Independent scattering/point-split check of the prepared bulk source."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sys

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/prepared_casimir_source_v1.json'


def alternating_exp(a):
    # Independent Taylor remainder: odd sum is below exp(-a), even above.
    s=sum(((-a)**j/Q(factorial(j)) for j in range(67)),Q(0))
    return s+(-a)**67/Q(factorial(67)),s


def reflection(x,l1,l2,e):
    r1=l1/(l1+2*x);r2=l2/(l2+2*x)
    return r1+(1-r1)**2*r2*e/(1-r1*r2*e)


def algebra_checks():
    x,l1,l2,e=sp.symbols('x l1 l2 e',positive=True)
    t=(1-e)/(1+e);z2=x+l2
    zr=x*(z2+x*t)/(x+z2*t);z=l1+zr
    r1=l1/(l1+2*x);r2=l2/(l2+2*x)
    assert sp.factor((z-x)/(z+x)-r1-(1-r1)**2*r2*e/(1-r1*r2*e))==0
    k,r,s,c=sp.symbols('k r s c',positive=True)
    green=-c*sp.sinh(k*r)*sp.sinh(k*s)/k**2
    result=(sp.diff(green,r,s)-k**2*green).subs(s,r)
    assert sp.simplify(result+c)==0


def check(data):
    assert data['schema']=='bh-prepared-casimir-source-v1'
    expected=[]
    for name,l1,l2,d,xs in [
        ('finite_minimum',Q(2),Q(3),Q(1,50),[Q(1,4),Q(3,8),Q(1,2),Q(1),Q(2)]),
        ('finite_moderate',Q(16),Q(16),Q(1,25),[Q(1,4),Q(1,2),Q(1),Q(2)]),
        ('canonical_exterior_strength',Q(199,50)*2**4096,Q(199,50)*2**4096,
         Q(2,199),[Q(1,4),Q(1,2)])]:
        expected += [(name,l1,l2,d,x) for x in xs]
    assert len(data['cases'])==len(expected)==11
    for row,(name,l1,l2,d,x) in zip(data['cases'],expected,strict=True):
        assert row['name']==name
        assert list(map(Q,[row['lambda1R'],row['lambda2R'],row['gap_over_R'],row['kR']]))==[l1,l2,d,x]
        ec,eg=[tuple(map(Q,row[k])) for k in ('exp_center','exp_gap')]
        for stored,a in ((ec,2*x),(eg,2*x*d)):
            lo,hi=alternating_exp(a)
            assert 0<stored[0]<=lo<hi<=stored[1]<1
        rf=tuple(reflection(x,l1,l2,a) for a in eg)
        assert tuple(map(Q,row['effective_reflection']))==rf
        assert l1/(l1+2*x)<rf[0]<=rf[1]<1
        q=tuple(a*b for a,b in zip(ec,rf,strict=True))
        assert tuple(map(Q,row['round_trip']))==q
        force=tuple(x*a/(1-a) for a in q)
        assert tuple(map(Q,row['positive_stress_integrand']))==force
        assert 0<force[0]<=force[1]
        if x<=Q(1,2):
            assert rf[0]>=Q(2,3) and ec[0]>Q(1,3) and q[0]>Q(2,9)
            assert force[0]>Q(1,18)
    assert data['point_split_coefficient']=='-C'
    assert data['stress']=='Ttt=Trr=-(hbar/pi)*integral_0_infinity k*q/(1-q) dk; Ttr=0'
    w=data['universal_window']
    names=['kR_min','kR_max','lambdaR_min','reflection_min',
           'exp_minus_one_strict_lower','q_strict_lower','integral_kR_lower',
           'R_over_M_strict_upper','per_field_abs_stress_lower',
           'two_fields_abs_stress_lower','flat_Einstein_tt_residual_lower']
    assert [Q(w[k]) for k in names]==[Q(1,4),Q(1,2),Q(2),Q(2,3),Q(1,3),Q(2,9),
        Q(1,72),Q(4),Q(1,8192),Q(1,4096),Q(1,2048)]
    assert alternating_exp(Q(1))[0]>Q(1,3)
    assert Q(2)/(Q(2)+2*Q(1,2))==Q(2,3)
    assert Q(1,4)*(Q(1,2)-Q(1,4))*Q(2,9)==Q(1,72)
    assert Q(1,72)/4/4**2>Q(1,8192)
    assert 2*Q(1,8192)==Q(1,4096) and 2*Q(1,4096)==Q(1,2048)
    # Actual inner A radius bound is checked without rounding a cube root.
    assert Q(833,800)**2<Q(3,2)**3 and Q(199,50)<4
    assert reflection(Q(1),Q(0),Q(0),Q(1,2))==0
    assert reflection(Q(1),Q(2),Q(0),Q(1,2))==Q(1,2)
    assert data['controls']==dict(no_barriers_reflection='0',no_center_bulk_stress='0',
        outer_removed_reflection='lambda1/(lambda1+2k)')
    assert data['scope']==dict(flat_past_auxiliary_state_only=True,bulk_point_split=True,
        fully_inserted_flat_past_satisfies_constraint=False,corrected_past_constructed=False,
        wall_self_energy_earned=False,bare_test_field_results_invalidated=False)
    assert data['old_model_runs']==0
    return dict(spectral_cases=11,independent_impedance_identity=1,
        symbolic_point_split_identities=1,finite_strength_integral_bound=1,
        physical_controls=3,old_model_runs=0)


def corruptions(data):
    mutations=[
        lambda d:d.update(point_split_coefficient='C'),
        lambda d:d['cases'][0].update(effective_reflection=['0','0']),
        lambda d:d['cases'][1].update(exp_center=['0','1']),
        lambda d:d['cases'][2].update(positive_stress_integrand=['0','0']),
        lambda d:d['universal_window'].update(integral_kR_lower='1/7'),
        lambda d:d['universal_window'].update(two_fields_abs_stress_lower='0'),
        lambda d:d['scope'].update(fully_inserted_flat_past_satisfies_constraint=True),
        lambda d:d['scope'].update(wall_self_energy_earned=True),
        lambda d:d['scope'].update(bare_test_field_results_invalidated=True)]
    for mutate in mutations:
        bad=deepcopy(data);mutate(bad)
        try:check(bad)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupted source certificate accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.prepared_casimir import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    algebra_checks()
    data=json.loads(CERT.read_text());result=check(data)
    result['corruptions_rejected']=corruptions(data)
    result['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':main()
