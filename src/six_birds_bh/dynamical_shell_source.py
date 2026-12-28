"""Exact initial constraints for reduced Einstein--conformal shell data.

Dimensionless M=1, a=alpha/M^2>0. This checks the actual new source's
initial jump, not a solved evolution, Page function or endpoint return.
"""
from fractions import Fraction as Q


def point(a,r,q):
    rv=Q(1,2)-1/q;rho_v=1/(q*(r+q))
    return dict(a=str(a),r=str(r),q=str(q),r_p='-1/2',rho='0',exp_2rho='1',
        r_v=str(rv),rho_v=str(rho_v),r_vp=str(-r/(2*q**3)),rho_vp=str(1/(2*q**3)),
        classical_r_v=str(Q(1,2)-1/r),classical_rho_v=str(1/(2*r*r)))


def build_certificate():
    cases=[]
    for k in [16,24,32]:
        eta=Q(1,2**k);a=4*eta+eta**2;points=[]
        for u in [Q(3,2),Q(2),Q(5,2),Q(4)]:
            v=a/(4*u);points.append(point(a,u+v,u-v))
        cases.append(dict(k=k,a=str(a),apparent_horizon=point(a,2+eta,Q(2)),points=points))
    return dict(schema='bh-dynamical-shell-source-v1',
        units='dimensionless r/M; a=alpha/M^2, alpha=c*hbar*G/(12*pi), c=1',
        past_state='past affine conformal in-vacuum; state functions t_v=t_p=0',
        equations=['(r^2-a)*rho_vp=r_v*r_p+exp(2rho)/4','r_vp=-r*rho_vp',
            'r*Delta(r_v)+a*Delta(rho_v)=-1'],cases=cases,
        classical_data_control='Classical Schwarzschild shell data fail the coupled quantum constraints when a>0',
        scope=dict(initial_data_only=True,full_evolution_solved=False,Page_event_derived=False,
            microscopic_endpoint_return_supplied=False,original_finite_host_return=False,
            apparent_horizon_is_event_horizon=False),old_model_runs=0)
