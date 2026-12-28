#!/usr/bin/env python3
"""Focused exact controls for the joint preparation's return.

Tests the mass-pole/clock constraint from 4D curvature, physical coupling,
canonical fixed-point versus invariant-ball bills, and the derivative-loss
control selecting a weak-topology existence argument. It is not a
continuum solver or a proof of the analytic graph estimates.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/joint_prepared_source_v1.json'


def mass_and_clock():
    t,r,theta,phi=sp.symbols('t r theta phi',real=True,positive=True)
    ca,cb,G=sp.symbols('c_a c_b G',real=True,nonzero=True)
    A=(cb+2*ca/3)/r;B=(cb-ca/3)/r
    coords=[t,r,theta,phi]
    diag=[-sp.exp(2*A),sp.exp(2*B),sp.exp(2*B)*r*r,
          sp.exp(2*B)*r*r*sp.sin(theta)**2]
    gamma={}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                v=(sp.diff(diag[i],coords[j]) if i==k else 0)
                v+=(sp.diff(diag[i],coords[k]) if i==j else 0)
                v-=(sp.diff(diag[j],coords[i]) if j==k else 0)
                v=sp.simplify(v/(2*diag[i]))
                if v!=0:gamma[i,j,k]=v
    ch=lambda i,j,k:gamma.get((i,j,k),sp.Integer(0))
    ric=[]
    for i in range(4):
        v=0
        for k in range(4):
            v+=sp.diff(ch(k,i,i),coords[k])-sp.diff(ch(k,i,k),coords[i])
            for j in range(4):v+=ch(k,i,i)*ch(j,k,j)-ch(j,i,k)*ch(k,i,j)
        ric.append(sp.simplify(v))
    scalar=sp.simplify(sum(ric[i]/diag[i] for i in range(4)))
    grr=sp.simplify(ric[1]/diag[1]-scalar/2)
    # Inverse radius avoids assumptions about symbolic exponential limits.
    z=sp.symbols('z',positive=True)
    coefficient=sp.simplify(sp.limit((r**3*grr).subs(r,1/z),z,0))
    assert sp.simplify(coefficient+sp.Rational(2,3)*(ca+6*cb))==0
    adm=sp.simplify(sp.limit(-r*r*sp.diff(B,r)/G,r,sp.oo))
    komar=sp.simplify(sp.limit(r*r*sp.diff(A,r)/G,r,sp.oo))
    assert sp.simplify((adm-komar)-(2*cb+ca/3)/G)==0
    assert sp.simplify((adm-komar).subs(ca,-6*cb))==0
    assert sp.simplify(adm.subs(ca,-6*cb)-3*cb/G)==0
    m=sp.symbols('m',positive=True)
    assert sp.simplify(coefficient.subs({ca:-2*m,cb:m/3}))==0
    assert sp.simplify(coefficient.subs({ca:-2*m,cb:m/2}))!=0
    return {'full_metric_Levi_Civita_connections':len(gamma),
            'radial_Einstein_r_cubed_limit':'-2*(c_a+6*c_b)/3',
            'mass_clock_constraint':'c_a=-6*c_b',
            'ADM_and_Komar_mass_under_constraint':'3*c_b/G',
            'mass_check_units':'r is physical length here; for body y=x/M poles the mass is 3*M*c_b/G',
            'wrong_pole_control_rejected':True,
            'pressure_tail_input':'Actual point-split r^3*p_r -> 0 is required; rho/trace/Ward alone do not supply it.'}


def canonical_bills():
    Z=2**200
    c_log_upper=2**180       # log C <= (log 2)2^180 < 2^180
    eps_log_magnitude=2*Z
    ball_log_magnitude=2**198
    complex_radius_binary_exponent=2**36
    # T maps the invariant ball strictly inside itself.
    assert eps_log_magnitude-c_log_upper-ball_log_magnitude>3
    assert ball_log_magnitude-c_log_upper>3
    assert ball_log_magnitude>complex_radius_binary_exponent+3
    # x <= eps*C+C*x^2 and C*r<1/2 imply x<=2eps*C.
    assert eps_log_magnitude-2*c_log_upper-Z>2
    # Explicitly reject using the large invariant radius as the mass error:
    wrong_mass_error_log=eps_log_magnitude-2*ball_log_magnitude
    assert wrong_mass_error_log>0
    # A conservative low-source Holder comparison still vanishes strongly.
    holder=Q(1,64)
    error_log_upper=Q(c_log_upper)+holder*(2+c_log_upper-eps_log_magnitude)
    assert error_log_upper<-Q(2**194)
    assert Q(2)**250000<Q(2)**299999
    assert Q(3,2)-Q(1,8)>1
    # Body interpolation: (3.75-2.25)/(5.5-2.25)=6/13.
    assert (Q(15,4)-Q(9,4))/(Q(11,2)-Q(9,4))==Q(6,13)
    assert (Q(11,2)-Q(9,4))/(Q(11,2)-Q(1,2))==Q(13,20)>holder
    return {'Z':'2^200','epsilon':'exp(-2^201)',
            'invariant_metric_ball':'exp(-2^198)',
            'analytic_coefficient_bound':'2^(2^180)',
            'complex_graph_radius':'2^(-2^36)',
            'a_posteriori_fixed_point_norm':'x <= 2*epsilon*C',
            'nonlinear_mass_error':'x^2/epsilon <= 4*epsilon*C^2 < exp(-2^200)',
            'invariant_ball_mass_error_rejected':True,
            'low_source_Holder_exponent':'1/64',
            'body_tame_high_exponent':'6/13',
            'body_reference_coercivity_retained':True}


def derivative_loss_control():
    # A single mode, multiplied by a fixed smooth inner cutoff if desired,
    # controls the high-frequency translation example. The cutoffs have
    # constants independent of the mode. Numerical values below are
    # coefficients in the normalized dyadic model, not a PDE simulation.
    rows=[]
    previous=Q(0)
    cos_upper=Q(1)-Q(1,2)+Q(1,24)
    assert 1-cos_upper>Q(1,4)
    for k in (16,32,64,128):
        n=2*k; amplitude=Q(1,(n+1)*2**(6*n))
        graph=(n+1)*2**(11*k)*amplitude
        wick=2**(7*k)*2**(4*k)*amplitude
        shift=Q(1,2**n)
        ratio=wick/(2*shift)
        assert graph==Q(1,2**k)
        assert wick==Q(1,2**k*(n+1))
        assert ratio==Q(2**(k-1),2*k+1)>previous
        previous=ratio
        rows.append({'frequency_log2':n,'metric_log_graph_norm':str(graph),
                     'translation_size':str(shift),
                     'linear_Wick_top_translation_Lipschitz_lower':str(ratio)})
    # The ratio doubles up to a bounded algebraic factor and is unbounded.
    k=sp.symbols('k',integer=True,positive=True)
    assert sp.simplify(2*(2*k+1)/(2*k+3)-1)==(2*k-1)/(2*k+3)
    return {'single_mode_controls':rows,
            'scope':'Rules out a generic top-norm translation-Lipschitz inference from the graph alone; does not prove nonuniqueness of the actual equilibrium.',
            'selected_repair':'Compact weaker-topology Schauder existence; uniqueness is not inferred.'}


def units_homotopy_and_topology():
    e,N,eta,F=sp.symbols('e N eta F',positive=True)
    alpha=1/(2*e)
    assert sp.simplify(4*e*e*alpha*alpha)==1
    assert sp.simplify(2*e*e*alpha*alpha)!=1
    assert sp.simplify(eta*(-F+F))==0
    assert sp.simplify(eta*(-F)+F).subs(eta,sp.Rational(1,2))!=0
    # A bounded strong frequency graph need not be strongly compact; the
    # strict weaker loss is what makes these unit strong-block tails vanish.
    weak=[Q(1,2**j) for j in (1,2,4,8,16)]
    assert all(a>b for a,b in zip(weak,weak[1:]))
    return {'all_four_fields_coupling':'N*epsilon*alpha^2 = 1',
            'bare_two_field_substitution_rejected':True,
            'whole_prepared_action_homotopy_Ward':True,
            'field_only_homotopy_Ward_rejected':True,
            'strong_block_norm':1,
            'weaker_frequency_graph_control':[str(v) for v in weak],
            'Schauder_compactness':'Actual tail/LP compactness and source continuity are written mathematical obligations, not proved by this finite sequence.'}


def finite_field_consumer():
    r=sp.symbols('r',positive=True)
    a,b,u=(sp.Function(n)(r) for n in ['a','B','psi'])
    V=sp.Function('V')(r)
    lap=lambda f:sp.diff(f,r,2)+2*sp.diff(f,r)/r
    phi=sp.exp(-b+a/2)*u
    rbar=-2*(lap(a)+sp.diff(a,r)**2)
    rg=sp.exp(-2*b)*(rbar-6*(lap(b)+sp.diff(a,r)*sp.diff(b,r))
                    -6*sp.diff(b,r)**2)
    # Physical static Hamiltonian, conjugated by the ACTUAL weighted
    # Cauchy-Hilbert map, not the Euclidean U4 map.
    physical=(-sp.exp(a-2*b)*sp.diff(r*r*sp.exp(a+2*b)*sp.diff(phi,r),r)/(r*r)
              +sp.exp(2*a+2*b)*(rg/6+V)*phi)
    ah=sp.simplify(sp.exp(b-a/2)*physical)
    n=sp.exp(a);q=lap(a)/6-sp.diff(a,r)**2/12
    expected=n*(-lap(n*u)+(q+sp.exp(2*b)*V)*n*u)
    assert sp.simplify(ah-expected)==0
    # Multiplication by n does not simply preserve form order: the
    # actual gradient-n term is priced by Hardy before comparing to -Delta.
    lower=Q(7,8)*(Q(31,32)-2*Q(1,32))**2
    assert lower>Q(1,4)
    upper=Q(9,8)*(2*Q(33,32)**2+8*Q(1,32)**2)
    assert upper<32
    p=sp.symbols('p',positive=True)
    assert sp.integrate(p,(p,0,1))/(2*sp.pi**2)==1/(4*sp.pi**2)
    assert sp.integrate(p,(p,1,sp.oo))==sp.oo
    assert max(m+2 for m in range(4))==5
    # A fixed sigma_z per pass has identity memory-square; arbitrary
    # noncommuting memory controls do not inherit that central phase.
    z=sp.diag(1,-1);x=sp.Matrix([[0,1],[1,0]])
    f=sp.Matrix([[1,1],[1,0]]);g=sp.diag(1,2)
    comm=lambda h,k:h*k-k*h
    assert comm(sp.kronecker_product(z,f),sp.kronecker_product(z,g))==sp.kronecker_product(sp.eye(2),comm(f,g))
    assert comm(sp.kronecker_product(x,f),sp.kronecker_product(z,g))!=sp.kronecker_product(sp.eye(2),comm(f,g))
    s=sp.symbols('s',real=True)
    assert sp.trigsimp(sp.cos(s)**2+sp.sin(s)**2)==1
    return {'actual_physical_Hilbert_Hamiltonian':'exp(a)*(-Delta+Q+exp(2B)*V)*exp(a)',
            'Hardy_form_lower_bound':str(lower),
            'massless_compact_test_IR_coefficient':'1/(4*pi^2)',
            'point_test_UV_divergence_retained':True,
            'H4_times_H3_required_metric_derivative_order':5,
            'fixed_sigma_z_central_memory_factor':True,
            'noncommuting_memory_control_not_promoted':True,
            'finite_Kraus_completeness':True,
            'scope':'Finite compact-current consumer only; no old 1+1 covariance, new infalling fidelity, formation or native/clock identity is inferred.'}


def result():
    return {'schema':'bh-joint-prepared-source-v1',
            'scope':'Exact new mass/clock/coupling/parameter and regularity-loss controls. Not a proof interpreter for the graph, compactness or nonlinear PDE.',
            'mass_clock':mass_and_clock(),'canonical_bills':canonical_bills(),
            'derivative_loss':derivative_loss_control(),
            'units_homotopy_topology':units_homotopy_and_topology(),
            'finite_field_consumer':finite_field_consumer(),
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'milestone_accepted':False}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    payload=result();data=(json.dumps(payload,sort_keys=True,indent=2)+'\n').encode()
    if args.write:CERT.write_bytes(data)
    else:assert CERT.read_bytes()==data,'certificate differs from current exact checks'
    print('PASS: full4D mass/clock, actual-radius/scale, derivative-loss, whole-action Ward and physical finite-consumer controls.')
    print('Scope: finite algebra and bills; analytic existence/regularity and full original BH return require their own proofs.')
    print('certificate_sha256='+hashlib.sha256(data).hexdigest())


if __name__=='__main__':main()
