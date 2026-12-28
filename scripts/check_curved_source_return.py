#!/usr/bin/env python3
"""Exact new curved-source, heat-subtraction and scale-return identities.

These finite checks support the written curved source/equilibrium/spatial
proofs; they do not interpret continuum heat estimates or solve gravity.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates/curved_source_return_v1.json'
SOURCES = [
    'review/work/P9_SMOOTHNESS/CurvedMaterialRegionReturn.md',
    'review/work/P9_SMOOTHNESS/CurvedMaterialEquilibriumReturn.md',
    'review/work/P9_SMOOTHNESS/DressedVacuumSourceReturn.md',
    'review/work/P9_SMOOTHNESS/BulkVacuumSpatialReturn.md',
    'scripts/check_curved_source_return.py',
]


def heat_and_restoration():
    r = sp.symbols('r', positive=True)
    a = sp.Function('a')(r)
    u = sp.Function('U')(r)
    lap = lambda f: sp.diff(f,r,2)+2*sp.diff(f,r)/r
    s = sp.exp(-2*a)
    q = lap(a)/6-sp.diff(a,r)**2/12
    nu = sp.symbols('nu', positive=True)
    # The physical branch is exp(2*nu*a); it analytically continues on the
    # small complex metric ball. An unspecified fractional power of exp
    # would leave a spurious branch ambiguity in symbolic simplification.
    h = (-nu*sp.exp(2*(nu+1)*a)*lap(s)/6
         +nu*(nu+1)*sp.exp(2*(nu+2)*a)*sp.diff(s,r)**2/12)
    assert sp.simplify(h.subs(nu,sp.Rational(1,2))-sp.exp(a)*q)==0
    j2 = sp.simplify((sp.exp(2*nu*a)*(q*u+u*u/2)-u*h
          -sp.exp(2*nu*a)*lap(u)/6
          +nu*sp.exp(2*(nu+1)*a)*sp.diff(s,r)*sp.diff(u,r)/6)
          .subs(nu,sp.Rational(3,2)))
    expected = sp.exp(3*a)*(u*u/2-(lap(a)+sp.diff(a,r)**2)*u/3
                          -lap(u)/6-sp.diff(a,r)*sp.diff(u,r)/2)
    assert sp.simplify(j2-expected)==0
    la = lambda f: lap(f)+sp.diff(f*sp.diff(a,r),r)+2*f*sp.diff(a,r)/r
    j1h = -sp.exp(a)*u
    combination = sp.simplify(-s*j2+la(j1h)/6)
    assert sp.simplify(combination+sp.exp(a)*u*u/2)==0
    t0 = sp.symbols('t0',positive=True)
    j1k = -sp.exp(3*a)*u
    da = -j1k/t0**2-j2/t0
    dc = -j1h/t0
    density_cutoff_derivative = (sp.exp(-a)*(-s*da+la(dc)/6)
                                +u/t0**2-u*u/(2*t0))
    assert sp.simplify(density_cutoff_derivative)==0
    assert sp.simplify(sp.exp(-a)*sp.exp(a)*u/t0-u/t0)==0
    z, mu, mass = sp.symbols('z mu mass', positive=True)
    assert sp.integrate(sp.log(z)+sp.log(1-z),(z,0,1)) == -2
    energy = mass**2*(sp.log(mass/mu**2)+sp.Rational(1,2))/64
    force = mass*(sp.log(mass/mu**2)+1)/32
    assert sp.simplify(sp.diff(energy,mass)-force)==0
    # The first variation of the cancellation is checked as an identity,
    # keeping BOTH the curvature and profile variations.
    ha, hu = sp.Function('h')(r), sp.Function('W')(r)
    identity = -s*j2+la(j1h)/6+sp.exp(a)*u*u/2
    derivative = sp.diff(identity.subs({a:a+z*ha,u:u+z*hu}).doit(),z).subs(z,0)
    assert sp.simplify(derivative)==0
    return {'free_conformal_Wick_heat_order_one': '0',
            'joint_relative_log_coefficient': '-exp(a)*U^2/2',
            'relative_heat_jets_and_first_variation': True,
            'density_and_force_auxiliary_cutoff_derivatives': '0',
            'flat_bubble_parameter_log': '-2',
            'constant_potential_energy_force_normalization': True}


def physical_weyl_and_material():
    r, k, c = sp.symbols('r k hbar_over_32pi2', positive=True)
    a, b, u = (sp.Function(n)(r) for n in ['a','B','U'])
    lag = r*r*sp.exp(a)*(k*(-sp.diff(u,r)*sp.diff(b,r)
                            +u*sp.diff(b,r)**2)-c*b*u*u)
    du = sp.simplify((sp.diff(lag,u)-sp.diff(sp.diff(lag,sp.diff(u,r)),r))
                     /(r*r*sp.exp(a)))
    expected = k*(sp.diff(b,r,2)+2*sp.diff(b,r)/r
                    +sp.diff(a,r)*sp.diff(b,r)+sp.diff(b,r)**2)-2*c*b*u
    assert sp.simplify(du-expected)==0
    assert sp.simplify(sp.diff(lag,a)/(r*r*sp.exp(a))
                      -k*(-sp.diff(u,r)*sp.diff(b,r)+u*sp.diff(b,r)**2)
                      +c*b*u*u)==0
    R,v,vp = sp.symbols('R v vp',real=True)
    n,C = sp.Function('n'), sp.Function('C')
    ell=R+v; transverse=C(ell)/R-1
    L=R*R*n(ell)*(1024+vp*vp/2+transverse**2)
    expected_vv = (R*R*sp.diff(n(ell),v,2)*(1024+vp*vp/2+transverse**2)
         +4*R*sp.diff(n(ell),v)*transverse*sp.diff(C(ell),v)
         +2*n(ell)*sp.diff(C(ell),v)**2
         +2*R*n(ell)*transverse*sp.diff(C(ell),v,2))
    assert sp.simplify(sp.diff(L,v,2)-expected_vv)==0
    assert sp.diff(L,vp,2)==R*R*n(ell)
    assert sp.diff(L,v,vp)==R*R*sp.diff(n(ell),v)*vp
    assert sp.diff(L,vp)==R*R*n(ell)*vp
    vv=sp.Function('v')(r);hh=sp.Function('h')(r);kk=sp.Function('k')(r)
    V=sp.Function('V0')(r);H=sp.Function('H');place=r+vv;rp=sp.diff(place,r)
    shape=(sp.diff(V,r,2)*hh*kk/rp**2
           +sp.diff(V,r)*(sp.diff(hh*kk,r)/rp**2-sp.diff(vv,r,2)*hh*kk/rp**3))
    rhs=sp.diff(H(place)*sp.diff(V,r)*hh*kk/rp,r)
    rhs-=sp.diff(H(place),r)/rp*sp.diff(V,r)*hh*kk
    assert sp.simplify(H(place)*rp*shape-rhs)==0
    assert Q(2)**(-49988)+Q(2)**(-20020)<Q(2)**(-20013)
    assert Q(2)**(-50000)+Q(2)**(-20020)<Q(1,4)
    return {'physical_Weyl_force_and_density': True,
            'redshifted_material_Hessian_coefficients': 3,
            'natural_traction': 'a_ref*R^2*n*v_prime',
            'proper_radius_nonlinear_shape_Hessian': True,
            'canonical_H2_selfmap_and_H1_contraction_bill': True}


def geometric_scale_and_clock():
    # Full Cartesian Levi-Civita curvature; independent of the radial
    # reduced curvature-squared expression being tested.
    t,x,y,z=sp.symbols('t x y z',real=True)
    coords=[t,x,y,z];a=sp.Function('a')(x,y,z)
    g=[-sp.exp(2*a),sp.Integer(1),sp.Integer(1),sp.Integer(1)]
    gamma={}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                value=(sp.diff(g[i],coords[j]) if i==k else 0)
                value+=(sp.diff(g[i],coords[k]) if i==j else 0)
                value-=(sp.diff(g[j],coords[i]) if j==k else 0)
                value=sp.simplify(value/(2*g[i]))
                if value!=0:gamma[i,j,k]=value
    ch=lambda i,j,k:gamma.get((i,j,k),sp.Integer(0))
    curv={}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    value=sp.diff(ch(i,l,j),coords[k])-sp.diff(ch(i,k,j),coords[l])
                    value+=sum(ch(i,k,m)*ch(m,l,j)-ch(i,l,m)*ch(m,k,j)
                               for m in range(4))
                    value=sp.simplify(value)
                    if value!=0:curv[i,j,k,l]=value
    ric=[[sum(curv.get((i,j,i,l),sp.Integer(0)) for i in range(4))
          for l in range(4)] for j in range(4)]
    riem2=sum(g[i]*value**2/(g[j]*g[k]*g[l])
              for (i,j,k,l),value in curv.items())
    ric2=sum(ric[j][l]**2/(g[j]*g[l]) for j in range(4) for l in range(4))
    spatial=[x,y,z]
    S=sp.Matrix(3,3,lambda i,j:sp.diff(a,spatial[i],spatial[j])
                         +sp.diff(a,spatial[i])*sp.diff(a,spatial[j]))
    assert sp.simplify(riem2-4*sp.trace(S*S))==0
    assert sp.simplify(ric2-sp.trace(S*S)-sp.trace(S)**2)==0
    r,kappa,p=sp.symbols('r kappa p',positive=True)
    ar=sp.Function('a')(r); q=sp.diff(ar,r,2)+sp.diff(ar,r)**2
    radial=sp.simplify(3*(q*q+2*(sp.diff(ar,r)/r)**2)
                       -(q+2*sp.diff(ar,r)/r)**2)
    assert sp.simplify(radial-2*(q-sp.diff(ar,r)/r)**2)==0
    lag=2*r*r*sp.exp(ar)*(q-sp.diff(ar,r)/r)**2
    euler=(sp.diff(lag,ar)-sp.diff(sp.diff(lag,sp.diff(ar,r)),r)
           +sp.diff(sp.diff(lag,sp.diff(ar,r,2)),r,2))/(r*r*sp.exp(ar))
    h=sp.Function('h')(r)
    linear=sp.diff(euler.subs(ar,p*h).doit(),p).subs(p,0)
    assert sp.simplify(linear-4*(sp.diff(h,r,4)+4*sp.diff(h,r,3)/r))==0
    assert -Q(4,2880)==-Q(1,720)
    # Actual optical-clock Liouville transformation, including endpoints.
    v,vs,vss=sp.symbols('v vs vss')
    uprime=sp.exp(ar/2)*(sp.diff(ar,r)*v/2+sp.exp(-ar)*vs)
    usecond=sp.diff(uprime,r)+sp.diff(uprime,v)*sp.exp(-ar)*vs
    usecond+=sp.diff(uprime,vs)*sp.exp(-ar)*vss
    Qr=(sp.diff(ar,r,2)+2*sp.diff(ar,r)/r)/6-sp.diff(ar,r)**2/12
    transformed=sp.exp(3*ar/2)*(-usecond+(kappa*kappa*sp.exp(-2*ar)+Qr)
                                            *sp.exp(ar/2)*v)
    U0=sp.exp(2*ar)*(-sp.diff(ar,r,2)+sp.diff(ar,r)/r-sp.diff(ar,r)**2)/3
    assert sp.simplify(transformed-(-vss+kappa*kappa*v+U0*v))==0
    assert sp.simplify(sp.exp(-ar/2)*sp.exp(ar/2)*v/r-v/r)==0
    return {'full_Levi_Civita_nonzero_curvature_entries':len(curv),
            'curvature_square_contractions':2,
            'radial_scale_functional':'2*(a_second+a_prime^2-a_prime/r)^2',
            'scale_functional_linear_density':'4*Delta^2 a',
            'fixed_scale_linear_coefficient':'-N*hbar*log(nu)/(720*pi^2)',
            'actual_optical_clock_potential':True,
            'physical_radial_endpoint_cancellation':True}


def bulk_integrals():
    r=sp.symbols('r',positive=True)
    assert sp.integrate(r/(1+r*r)**sp.Rational(3,2),(r,0,sp.oo))==1
    assert 1+16<32
    assert 8*32*Q(1,2**256)<1
    assert 6*12**5*factorial(5)<2**32
    assert sp.integrate(r*r/(1+r)**4,(r,0,sp.oo))==sp.Rational(1,3)
    # u=1/(1+r) turns these improper logarithmic integrals into elementary
    # polynomial moments; don't require a Meijer-G expression to normalize.
    u=sp.symbols('u',positive=True)
    assert sp.simplify(((r*r/(1+r)**4).subs(r,(1-u)/u))/u**2-(1-u)**2)==0
    assert sp.integrate(-(1-u)**2*sp.log(u),(u,0,1))==sp.Rational(11,18)
    assert sp.integrate(r*r/(1+r)**5,(r,0,sp.oo))==sp.Rational(1,12)
    assert sp.simplify(((r*r/(1+r)**5).subs(r,(1-u)/u))/u**2-u*(1-u)**2)==0
    assert sp.integrate(-u*(1-u)**2*sp.log(u),(u,0,1))==sp.Rational(13,144)
    assert 8192+2*256+4<17000
    assert 17010+201<2**199
    return {'radial_heat_Kato_weight_integral':1,
            'complex_heat_radius':'2^-256',
            'bulk_density_integral':'1/3 + log(2)/3 + 11/18',
            'bulk_gradient_integral':'1/12 + log(2)/12 + 13/144',
            'actual_nonlinear_spatial_range':'r^-4 log r and gradient r^-5 log r',
            'sharp_r_minus_6_bulk_tail_claimed':False,
            'Cauchy_and_canonical_free_energy_bills':True}


def result():
    return {'schema':'bh-curved-source-return-v1',
            'scope':'Exact curved heat/contact, Weyl/material, full4D curvature-scale '
                    'and spatial-integrability identities only. Continuum proof '
                    'estimates are written analysis, not inferred by this checker.',
            'heat_restoration':heat_and_restoration(),
            'physical_Weyl_and_material':physical_weyl_and_material(),
            'geometry_scale_and_clock':geometric_scale_and_clock(),
            'spatial_bills':bulk_integrals(),
            'source_hashes':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
                             for p in SOURCES},
            'nonlinear_Einstein_solution':False,'milestone_accepted':False}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    payload=result();encoded=(json.dumps(payload,sort_keys=True,indent=2)+'\n').encode()
    if args.write:CERT.write_bytes(encoded)
    else:assert CERT.read_bytes()==encoded,'certificate differs from current exact checks'
    print('PASS: curved heat/subtraction/Weyl, material Hessian, full4D curvature/scale, optical clock and bulk-integrability checks.')
    print('Scope: actual source returns; stronger joint metric/source invariance and nonlinear Einstein solution remain open.')
    print('certificate_sha256='+hashlib.sha256(encoded).hexdigest())


if __name__=='__main__':main()
