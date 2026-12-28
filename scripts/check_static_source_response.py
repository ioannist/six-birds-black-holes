#!/usr/bin/env python3
"""Focused exact checks of the new static preparation response equations.

Finite positive-operator controls, physical logarithmic channel signs and
actual smooth-wall energy/force budgets.  Continuum renormalization and
nonlinear metric existence are written/open obligations, not simulated here.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/static_source_response_v1.json'


def pair(lo, hi, bits=120):
    scale = 2**bits
    return [str(Q(lo.numerator*scale//lo.denominator,scale)),
            str(Q(-((-hi.numerator*scale)//hi.denominator),scale))]


def log_basic(x, n=96):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    lo = 2*sum((y**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
    hi = lo+2*y**(2*n+1)/Q(2*n+1)/(1-y*y)
    return lo,hi


def log_positive(x):
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a,b = log_basic(x);c,d = log_basic(Q(2))
    return a+k*c,b+k*d


def pi_interval():
    def atan(x,n):
        s = sum(((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
        t = (-1)**n*x**(2*n+1)/Q(2*n+1)
        return min(s,s+t),max(s,s+t)
    a,b=atan(Q(1,5),80);c,d=atan(Q(1,239),24)
    return 16*a-4*d,16*b-4*c


def fraction(x):
    return Q(int(sp.numer(x)),int(sp.denom(x)))


def finite_positive_controls():
    f=sp.Matrix([[sp.Rational(1,4),sp.Rational(1,8),0],
                 [0,sp.Rational(1,3),sp.Rational(1,12)],
                 [0,0,sp.Rational(1,2)]])
    v=sp.diag(2,3,5);w=sp.diag(1,-1,2)
    c=f.T*w*f;ca=f.T*sp.diag(1,1,2)*f
    e=f.T*sp.diag(2,1,-1)*f
    eye=sp.eye(3);t,s=sp.symbols('t s');rows=[]
    for scale in [sp.Rational(1,16),sp.Rational(1,4),sp.Integer(1),sp.Integer(4),sp.Integer(16)]:
        b=scale*f.T*v*f
        assert all(b[:j,:j].det()>0 for j in range(1,4))
        assert b*c != c*b
        det=(eye+b+t*c).det()
        jacobi=sp.diff(det,t).subs(t,0)/det.subs(t,0)-sp.trace(c)+sp.trace(b*c)
        derivative=sp.trace(b*b*(eye+b).inv()*c)
        assert sp.simplify(jacobi-derivative)==0
        envelope=sp.trace(b*b*ca)
        assert -envelope<=derivative<=envelope
        assert envelope<=sp.trace(b)*sp.trace(b*ca)
        lo,hi=log_positive(fraction((eye+b).det()))
        local=fraction(-sp.trace(b)+sp.trace(b*b)/2)
        upper=fraction(sp.trace(b**3)/3)
        assert 0<lo+local<=hi+local<upper
        # Dropping the restored second insertion changes the remainder sign.
        assert hi-fraction(sp.trace(b))<0
        diagonal_guess=sum(b[j,j]**2/(1+b[j,j])*c[j,j] for j in range(3))
        assert sp.simplify(diagonal_guess-derivative)!=0
        det_mixed=(eye+b+t*c+s*e).det()
        log_mixed=(sp.diff(det_mixed,t,s)*det_mixed-
                   sp.diff(det_mixed,t)*sp.diff(det_mixed,s))/det_mixed**2
        mixed=sp.simplify(log_mixed.subs({t:0,s:0})+sp.trace(c*e))
        inv=(eye+b).inv()
        assert sp.simplify(mixed-sp.trace(c*e-inv*c*inv*e))==0
        assert mixed**2<=4*sp.trace(b)**2*sp.trace(c*c)*sp.trace(e*e)
        rows.append(dict(scale=str(scale),determinant=str((eye+b).det()),
            remainder_enclosure=pair(lo+local,hi+local),
            trace_cubic_upper=str(upper),noncommutative_derivative=str(derivative),
            derivative_envelope=str(envelope),noncommutative_hessian=str(mixed)))
    return rows


def analytic_arithmetic():
    b=sp.symbols('b',nonnegative=True)
    r=sp.log(1+b)-b+b*b/2
    assert sp.simplify(sp.diff(r,b)-b*b/(1+b))==0
    # Low/high spectral bounds integrate min(D^3,k^-3).
    assert Q(1,6)*(Q(1,8)+Q(1,16))==Q(1,32)
    assert Q(1,2)*(Q(1,8)+Q(1,16))==Q(3,32)
    assert Q(1,2)*(Q(1,4)+Q(1,8))==Q(3,16)
    x=sp.symbols('x',positive=True)
    assert sp.integrate(-2*x*x*sp.log(x),(x,0,1))==sp.Rational(2,9)
    assert sp.integrate(2*x*x,(x,0,1))==sp.Rational(2,3)
    h1=2*(sp.Rational(2,3)-4*x*x+4*x**3)
    h2=sp.Rational(8,3)*(1-x)**3
    norms=[]
    for n in [1,2]:
        norms.append(2*(sp.integrate(sp.diff(h1,x,n)**2,(x,0,sp.Rational(1,2)))+
                        sp.integrate(sp.diff(h2,x,n)**2,(x,sp.Rational(1,2),1))))
    assert norms==[sp.Rational(16,3),sp.Rational(256,3)]
    assert 2*(sp.integrate(h1,(x,0,sp.Rational(1,2)))+sp.integrate(h2,(x,sp.Rational(1,2),1)))==1
    assert norms[0]<9 and norms[1]<256
    # Conservative pi<4/pi>3 budgets from the evaluated source norms.
    vinf=Q(2)**24099;v1=Q(2)**4107;v2=Q(2)**28206
    gradv2=Q(2)**68208;d=Q(10);lmu=Q(2)**201
    e3=vinf**2*v1*d*d/Q(32*9)
    e2=(v1*v1/Q(9*d**3)*(Q(1,9)+lmu/3)+d*d*gradv2+2*lmu*v2)/Q(64*9)
    assert e2+e3<Q(2)**68230
    winf=Q(2)**44100;w1=Q(2)**24109;w2=Q(2)**68209;gradw2=Q(2)**108213
    force3=Q(3)*vinf*d*d*min(vinf*w1,winf*v1)/Q(32*9)
    # 2sqrt(ab)<=a+b after an explicit power rescaling bounds the two products.
    grad_product=Q(2)**88211
    l2_product=Q(2)**48208
    assert grad_product**2>=gradv2*gradw2 and l2_product**2>=v2*w2
    force2=(v1*w1/Q(9*d**3)*(Q(1,9)+lmu/3)+d*d*grad_product+2*lmu*l2_product)/Q(32*9)
    assert force2+force3<Q(2)**88240
    # Actual total-vacuum linear symbol; a2=a0=0, Ghbar=mu=1.
    pilo,pihi=pi_interval();lnlo,lnhi=log_basic(Q(2))
    assert 3<pilo<pihi<4 and 0<lnlo<lnhi<1
    high=Q(16);highlog=(8*lnlo,8*lnhi)
    scalar_high=(1-high*high*highlog[1]/(24*pilo),1-high*high*highlog[0]/(24*pihi))
    assert scalar_high[1]<0
    low=Q(1,64);lowlog=(-12*lnhi,-12*lnlo)
    scalar_low=(1-low*low*lowlog[1]/(24*pihi),1-low*low*lowlog[0]/(24*pilo))
    assert scalar_low[0]>1
    l=sp.symbols('l')
    assert sp.expand((1+l)*(1-l)-1)==-l*l
    return dict(remainder_energy_coefficient_over_hbar_Vinf2_V1_D2='1/(32*pi^2)',
        profile_derivative_coefficient='3/(32*pi^2)',spline_derivative_L2_squared=list(map(str,norms)),
        material_energy_strict_upper_hbar_over_M_power_two=68230,
        material_force_strict_upper_hbar_over_M2_power_two=88240,
        minimal_scalar_D0_at_q16=pair(*scalar_high),minimal_scalar_D0_at_q_1_over_64=pair(*scalar_low),
        branch_residual='(1+L)(1-L)-1=-L^2')


def conformal_branch():
    z=sp.symbols('z',positive=True)
    assert sp.simplify(sp.diff(z*sp.log(z),z,2)-1/z)==0
    assert (z*sp.log(z)).subs(z,sp.exp(-1))==-sp.exp(-1)
    n,g,h,p=sp.symbols('N G hbar pi',positive=True)
    assert sp.simplify(16*p*g*n*h/(1920*p*p)/(n*g*h)-1/(120*p))==0
    assert (1+Q(1,360))/(1-Q(1,720))==Q(722,719)<2
    i,j=sp.symbols('I0 I1')
    rho=(5*i-j)/6;pr=rho/3
    mass=sp.expand(4*rho/3);lapse=sp.expand(2*(rho/3+pr))
    assert mass==lapse and sp.expand(8*(rho-3*pr))==0
    assert sp.expand((mass-lapse)/3)==0
    assert sp.expand(4*(pr-rho/3))==0
    assert Q(60)*Q(-1,6)+Q(180)*Q(1,36)+5==0
    assert Q(60)*Q(-1,6)+12==2
    assert Q(2,360)/16==Q(1,2880)
    pilo,pihi=pi_interval()
    rows=[]
    for x in [Q(1,64),Q(1,4),Q(1),Q(4),Q(64)]:
        if x>=1:
            loglo,loghi=log_positive(x)
        else:
            a,b=log_positive(1/x);loglo,loghi=-b,-a
        vals=[x*l/(120*p) for l in (loglo,loghi) for p in (pilo,pihi)]
        dlo,dhi=1+min(vals),1+max(vals)
        a,b=log_positive(1+x)
        wlo,whi=1+x*a/(120*pihi),1+x*b/(120*pilo)
        assert dlo>Q(719,720)
        assert whi<=Q(722,719)*dlo
        # log(1+z)>log(z) gives a strict weight gap on these finite cases.
        assert dhi<wlo
        rows.append(dict(z=str(x),D2=pair(dlo,dhi),weight=pair(wlo,whi)))
    return dict(all_species_count='N>=4; mu_N=(N*G*hbar)^(-1/2)',
        fixed_local_curvature_coefficients=['0','0'],scalar_multiplier='1',
        spin_two_lower_strict='719/720',weight_over_inverse_upper_strict='722/719',
        conformal_center_R4='0 at first order',conformal_center_optical_r3='0 at first order',
        conformal_trace_quadratic_coefficient_over_Nhbar='1/(2880*pi^2)',
        spectral_weight_controls=rows,nonlinear_traceless_response_complete=False)


def build():
    return dict(schema='bh-static-source-response-v1',positive_operator_controls=finite_positive_controls(),
        arithmetic=analytic_arithmetic(),conformal_global_linear_branch=conformal_branch(),
        scope=dict(continuum_proofs='written analytic',
            actual_nonlinear_preparation=False,unprepared_curved_vacuum_discarded=False,
            material_local_tensor_complete=False,physical_nonlinear_static_inverse_certified=False,
            accepted_milestones=77,total_milestones=85),old_model_runs=0)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    result=build()
    if args.write:
        CERT.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(CERT.read_text())==result
    print(json.dumps(dict(positive_operator_controls=len(result['positive_operator_controls']),
        actual_energy_and_force_budgets=2,source_norm_and_log_integrals=True,
        physical_scalar_pole_sign_controls=2,order_reduced_exact_residual=True,
        conformal_global_inverse_controls=5,conformal_center_controls=4,
        certificate_sha256=hashlib.sha256(CERT.read_bytes()).hexdigest(),old_model_runs=0),sort_keys=True))


if __name__=='__main__':
    main()
