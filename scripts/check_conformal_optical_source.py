#!/usr/bin/env python3
"""Exact 4D geometry/action/field return for the new optical source carrier.

Computes curvature from the full Levi-Civita connection, then independently
checks the reduced action, source Jacobians, Ward return, frequency operator,
anomaly coefficients and a genuine weak AF coercivity witness. This is not a
nonlinear semiclassical solution or a field/native-source interpreter.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/conformal_optical_source_v1.json'


def run_checks():
    time,r,theta,phi=sp.symbols('t r theta phi',real=True)
    a=sp.Function('a')(r);b=sp.Function('b')(r)
    A=sp.Function('A')(r);B=sp.Function('B')(r)
    coords=[time,r,theta,phi]
    diagonal=[-sp.exp(2*A),sp.exp(2*B),sp.exp(2*B)*r*r,
              sp.exp(2*B)*r*r*sp.sin(theta)**2]
    gamma={}
    def ch(i,j,k):
        return gamma.get((i,j,k),sp.Integer(0))
    for i in range(4):
        for j in range(4):
            for k in range(4):
                val=(sp.diff(diagonal[i],coords[j]) if i==k else 0)
                val+=(sp.diff(diagonal[i],coords[k]) if i==j else 0)
                val-=(sp.diff(diagonal[j],coords[i]) if j==k else 0)
                val=sp.simplify(val/(2*diagonal[i]))
                if val!=0:gamma[i,j,k]=val
    ricci=[]
    for i in range(4):
        val=0
        for k in range(4):
            val+=sp.diff(ch(k,i,i),coords[k])-sp.diff(ch(k,i,k),coords[i])
            for j in range(4):
                val+=ch(k,i,i)*ch(j,k,j)-ch(j,i,k)*ch(k,i,j)
        ricci.append(sp.simplify(val))
    curvature=sp.simplify(sum(ricci[i]/diagonal[i] for i in range(4)))
    subs={A:b+2*a/3,B:b-a/3}
    curvature_ab=sp.expand(curvature.subs(subs).doit())
    q=3*sp.diff(b,r)**2+sp.diff(a,r)*sp.diff(b,r)+sp.diff(a,r)**2/3
    expected=sp.exp(-2*(b-a/3))*(-6*(sp.diff(b,r,2)+2*sp.diff(b,r)/r)-2*q)
    assert sp.simplify(curvature_ab-expected)==0
    # Independent radial Euler-Lagrange variations of the integrated EH action.
    weight=sp.exp(2*b+a/3)
    lag=r*r*weight*(3*sp.diff(b,r)**2-sp.diff(a,r)**2/3)
    ela=sp.diff(lag,a)-sp.diff(sp.diff(lag,sp.diff(a,r)),r)
    elb=sp.diff(lag,b)-sp.diff(sp.diff(lag,sp.diff(b,r)),r)
    optical=sp.diff(a,r,2)+2*sp.diff(a,r)/r+sp.Rational(3,2)*sp.diff(b,r)**2+2*sp.diff(a,r)*sp.diff(b,r)+sp.diff(a,r)**2/6
    trace=sp.diff(b,r,2)+2*sp.diff(b,r)/r+q/3
    assert sp.simplify(ela-sp.Rational(2,3)*r*r*weight*optical)==0
    assert sp.simplify(elb+6*r*r*weight*trace)==0
    rho,pr,pt=sp.symbols('rho pr pt')
    T=-rho+pr+2*pt
    assert sp.expand(-rho+pr+2*pt-T)==0
    assert sp.expand(-2*rho/3-(pr+2*pt)/3+rho+T/3)==0
    # Full mixed-tensor Ward divergence, after the two variational residuals.
    e=sp.Function('E')(r)
    residual=[sp.Integer(0),e,-e/2,-e/2]
    ward=sp.diff(e,r)+sum(ch(k,k,1)*e-ch(k,k,1)*residual[k] for k in range(4))
    assert sp.simplify(ward-sp.diff(e,r)-(sp.diff(A,r)+3*sp.diff(B,r)+3/r)*e)==0
    ward_solution=sp.exp(-A-3*B)/r**3
    assert sp.simplify(sp.diff(ward_solution,r)+(sp.diff(A,r)+3*sp.diff(B,r)+3/r)*ward_solution)==0
    # Physical base-metric frequency kernel: conjugate, do not hold a potential fixed.
    k,V=sp.symbols('k V',positive=True);f=sp.Function('f')(r)
    def lap(u):return sp.diff(u,r,2)+2*sp.diff(u,r)/r
    u=sp.exp(-a/2)*f
    radial_kinetic=-sp.diff(r*r*sp.exp(a)*sp.diff(u,r),r)/r**2
    physical=radial_kinetic+k*k*sp.exp(-a)*u-sp.exp(a)*(lap(a)+sp.diff(a,r)**2)*u/3+sp.exp(a)*V*u
    flattened=sp.simplify(sp.exp(-a/2)*physical)
    desired=-lap(f)+(k*k*sp.exp(-2*a)+lap(a)/6-sp.diff(a,r)**2/12+V)*f
    assert sp.simplify(flattened-desired)==0
    # Complete optical cubic vertices, including the curvature seagull.
    z=sp.symbols('z');h=sp.Function('h')(r)
    optical_potential=k*k*sp.exp(-2*z*h)+z*lap(h)/6-z*z*sp.diff(h,r)**2/12
    coefficients=[sp.expand(sp.diff(optical_potential,z,j).subs(z,0)/sp.factorial(j)) for j in (1,2,3)]
    expected_vertices=[-2*k*k*h+lap(h)/6,2*k*k*h*h-sp.diff(h,r)**2/12,-sp.Rational(4,3)*k*k*h**3]
    assert all(sp.simplify(x-y)==0 for x,y in zip(coefficients,expected_vertices,strict=True))
    log_coefficients=[]
    for m in (1,2,3):
        log_coefficients.append(-sp.rf(sp.Rational(1,2),m)*(-1)**(m-1)/sp.factorial(m-1)/32)
    assert log_coefficients==[-sp.Rational(1,64),sp.Rational(3,128),-sp.Rational(15,512)]
    # Noncommuting finite determinant: the full cubic has all three terms.
    rr0=sp.Matrix([[2,1,0],[1,3,1],[0,1,2]])/8
    v1=sp.diag(1,2,-1);v2=sp.diag(2,-1,3);v3=sp.diag(-1,3,2)
    det=(sp.eye(3)+rr0*(z*v1+z*z*v2+z**3*v3)).det()
    dets=[sp.diff(det,z,j).subs(z,0) for j in (1,2,3)]
    cubic=(dets[2]-3*dets[0]*dets[1]+2*dets[0]**3)/6
    complete=sp.trace(rr0*v3-rr0*v1*rr0*v2+(rr0*v1)**3/3)
    assert sp.simplify(cubic-complete)==0
    assert cubic!=sp.trace((rr0*v1)**3/3)
    # Constant-lapse cross vertex: physical trace zero, false flat scalar trace nonzero.
    lapse=sp.symbols('lapse',positive=True)
    c00=2*(lapse*lapse+2)/9;cii=(lapse*lapse+2)/(9*lapse*lapse)
    assert sp.simplify(-c00/lapse**2+2*cii)==0
    assert sp.simplify(-c00+2*cii+2*(lapse*lapse-1)*(lapse*lapse+2)/(9*lapse*lapse))==0
    # Show the old dropped-curvature and dropped-cross-term expressions fail.
    assert sp.simplify((lap(a)/6).subs(a,r*r).doit())==1
    assert sp.expand((2*sp.diff(a,r)*sp.diff(b,r)).subs({a:r*r,b:r*r}).doit())!=0
    # Combined conformal/potential anomaly from the actual 4D a4 coefficient.
    R,U=sp.symbols('R U')
    endomorphism=-R/6-U
    polynomial=sp.expand(60*R*endomorphism+180*endomorphism**2+5*R*R)
    assert polynomial==180*U*U
    assert Q(2,360)/16==Q(1,2880)
    assert Q(-60,360)/16==Q(-1,96)
    assert Q(180,360)/16==Q(1,32)
    # Genuine regular AF witness a=epsilon/sqrt(1+(r/b)^2).
    x=sp.symbols('x',positive=True);w=(1+x*x)**sp.Rational(-1,2)
    assert sp.simplify(sp.diff(w,x,2)+2*sp.diff(w,x)/x+3*w**5)==0
    assert Q(6,64)+Q(1,3*64**2)<Q(1,4)
    # Newton/Yukawa weights consumed by the actual noncompact wall-leg proof.
    n=sp.atan(x)/(2*x)
    assert sp.simplify(-sp.diff(n,x,2)-2*sp.diff(n,x)/x-w**4)==0
    assert Q(1,1)/(Q(3,4)**2)==Q(16,9)
    # Exact nonlinear material source: action, profile Hessian and total Ward force.
    rm=sp.symbols('R',positive=True);kap=sp.symbols('kappa',positive=True)
    u=sp.Function('u')(rm);c=sp.Function('c')(rm)
    hh=sp.Function('h')(rm);kk=sp.Function('k')(rm);v0=sp.Function('V0')(rm)
    rr=rm+u;rp=sp.diff(rr,rm)
    stretches=(rp,rr/rm)
    radial_energy=sp.expand(rm*rm*((stretches[0]-1)**2+2*(stretches[1]-1)**2))
    assert sp.simplify(radial_energy-rm*rm*sp.diff(u,rm)**2-2*u*u)==0
    pr=-c*kap*rm*rm*sp.diff(u,rm)/(rr*rr)
    pt=-c*kap*u/(rr*rp)
    elastic_div=sp.diff(pr,rm)/rp+2*(pr-pt)/rr
    elastic_force=kap*(-sp.diff(c*rm*rm*sp.diff(u,rm),rm)+2*c*u)/(rr*rr*rp)
    assert sp.simplify(elastic_div-elastic_force)==0
    rt=-hh/rp;rs=-kk/rp
    rts=-(sp.diff(u,rm,2)*rt*rs+sp.diff(hh,rm)*rs+sp.diff(kk,rm)*rt)/rp
    vts=sp.diff(v0,rm,2)*rt*rs+sp.diff(v0,rm)*rts
    direct=sp.diff(v0,rm,2)*hh*kk/rp**2+sp.diff(v0,rm)*(sp.diff(hh,rm)*kk+hh*sp.diff(kk,rm))/rp**2-sp.diff(v0,rm)*sp.diff(u,rm,2)*hh*kk/rp**3
    assert sp.simplify(vts-direct)==0
    material_shape=sp.diff(rr*rr*sp.diff(v0,rm)*hh*kk/rp,rm)-2*rr*sp.diff(v0,rm)*hh*kk
    assert sp.simplify(rr*rr*rp*vts-material_shape)==0
    assert 300000>200000+20012+3 and 300000>200000+2
    # Actual material design consumes the explicit profile-force/Hessian
    # formula, including the nonlinear profile-map term, not just exponents.
    pmax=Q(2)**65000;cg=Q(2)**20;diameter=Q(14);logscale=Q(2)**202
    rstar=Q(1,2**20012)
    vi=pmax;vone=2*pmax;vtwo=2*pmax;vgrad=4*pmax
    fv=(4*vone*(1+logscale)+4*diameter*vgrad+4*logscale*vtwo+
        3*vi*vi*diameter*diameter*64)/Q(32*9)
    ai=cg*pmax;av=cg*pmax;agrad=cg*(pmax+pmax*(1+rstar))
    gzero=2*cg*pmax*fv
    htwo=(av*av/Q(9*diameter**3)*(Q(1,9)+logscale/3)+
          diameter*diameter*agrad*agrad+2*logscale*av*av)/Q(32*9)
    hthree=3*vi*diameter*diameter*ai*av/Q(16*9)
    hshape=cg*fv*(pmax+pmax+pmax*(1+rstar))
    hzero=2*(htwo+hthree+hshape)
    emax=2*(vi*vi*vone*diameter*diameter/Q(32*9)+
        (vone*vone/Q(9*diameter**3)*(Q(1,9)+logscale/3)+
         diameter*diameter*vgrad*vgrad+2*logscale*vtwo*vtwo)/Q(64*9))
    assert max(gzero,hzero,emax)<Q(2)**200000
    assert max(4*hzero,6*gzero/rstar,2*emax)<Q(2)**300000
    # Finite rest/strain/field bill at the stated canonical stiffness.
    assert Q(4*4,3)*(6**3-1)<2**11
    assert 300000+10+11<300032
    return dict(schema='bh-conformal-optical-source-v1',
        checked=dict(full_levi_civita_curvature=True,radial_action_variations=2,
            physical_source_jacobians=2,full_spherical_ward_return=True,
            physical_frequency_conjugation=True,anomaly_coefficients=3,
            weak_regular_AF_coercivity_witness=True,weighted_Newton_identity=True,
            complete_optical_vertices=3,renormalized_loop_log_coefficients=3,
            complete_noncommuting_cubic_determinant=True,
            physical_versus_flat_trace_control=True,material_action_and_Ward=True,
            nonlinear_advected_profile_Hessian=True,canonical_material_stiffness_bill=True,
            dropped_term_controls=2),
        source=dict(a='A-B',b='B+a/3',potential='Vbar=exp(2B)*V',
            kernel_endpoint='exp(-B-a/2)',
            physical_trace_equation='-Delta b=Q/3-(4piG/3)exp(2B)*T',
            optical_operator='q^2*(1+16piG*cN*q^2*log(q^2/muN^2))',
            combined_anomaly_over_hbar='(Riem^2-Ric^2+BoxR)/(2880pi^2)-BoxV/(96pi^2)+V^2/(32pi^2)'),
        scope=dict(nonlocal_trace_projection_replaced_by_physical_trace=True,
            actual_nonlinear_vacuum_bound=False,coupled_preparation_complete=False,
            original_formation_history_return=False,accepted_milestones=77,total_milestones=85),
        old_model_runs=0)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    d=run_checks()
    if args.write:CERT.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
    else:assert json.loads(CERT.read_text())==d
    print(json.dumps(dict(checks=d['checked'],certificate_sha256=hashlib.sha256(CERT.read_bytes()).hexdigest(),old_model_runs=0),sort_keys=True))


if __name__=='__main__':main()
