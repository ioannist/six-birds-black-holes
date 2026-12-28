#!/usr/bin/env python3
"""Exact shell, characteristic and apparent-horizon constraint checker."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/dynamical_shell_source_v1.json'


def check_point(p):
    a,r,q,rp,rv,rhov,rvp,rhovp=map(Q,[p[k] for k in ['a','r','q','r_p','r_v','rho_v','r_vp','rho_vp']])
    assert a>0 and r>q>0 and q*q==r*r-a
    assert rp==Q(-1,2) and Q(p['rho'])==0 and Q(p['exp_2rho'])==1
    assert rv==Q(1,2)-1/q and rhov==(r/q-1)/a
    # Mixed equations and integrated incoming-shell constraint, with
    # outgoing p affine before the shell and unit geometrical mass.
    assert (r*r-a)*rhovp==rv*rp+Q(1,4)
    assert rvp==-r*rhovp
    assert r*(rv-Q(1,2))+a*rhov==-1
    rv0=Q(p['classical_r_v']);rhov0=Q(p['classical_rho_v'])
    assert rv0==Q(1,2)-1/r and rhov0==1/(2*r*r)
    assert a/(r*r)<=Q(1,4)
    assert 0<rv0-rv<=a/(r**3)
    assert 0<rhov-rhov0<=a/(r**4)
    # The classical jump cannot simply be imposed on the quantum system.
    assert r*(rv0-Q(1,2))+a*rhov0!=-1
    return a,r,q,rv


def check(d):
    assert d['schema']=='bh-dynamical-shell-source-v1'
    assert d['units']=='dimensionless r/M; a=alpha/M^2, alpha=c*hbar*G/(12*pi), c=1'
    assert d['past_state']=='past affine conformal in-vacuum; state functions t_v=t_p=0'
    assert d['equations']==['(r^2-a)*rho_vp=r_v*r_p+exp(2rho)/4','r_vp=-r*rho_vp',
        'r*Delta(r_v)+a*Delta(rho_v)=-1']
    assert len(d['cases'])==3
    for k,c in zip([16,24,32],d['cases']):
        eta=Q(1,2**k);a=4*eta+eta*eta
        assert c['k']==k and Q(c['a'])==a and len(c['points'])==4
        aa,r,q,rv=check_point(c['apparent_horizon'])
        assert aa==a and rv==0 and q==2 and r==2+eta and r*r==4+a
        assert 0<r-2==a/(r+2)<=a/4
        for u,p in zip([Q(3,2),Q(2),Q(5,2),Q(4)],c['points']):
            aa,r,q,rv=check_point(p);v=a/(4*u)
            assert aa==a and r==u+v and q==u-v
            assert (rv>0)==(r*r>4+a)
            if u==2:
                assert r>2 and Q(p['classical_r_v'])>0>rv
    assert d['scope']==dict(initial_data_only=True,full_evolution_solved=False,Page_event_derived=False,
        microscopic_endpoint_return_supplied=False,original_finite_host_return=False,
        apparent_horizon_is_event_horizon=False)
    assert d['old_model_runs']==0
    return dict(initial_data_points=15,mixed_equation_checks=30,shell_jump_checks=15,
        apparent_horizon_cases=3,classical_jump_failures=15,old_model_runs=0)


def corruptions(d):
    mutations=[lambda x:x['cases'][0]['points'][0].update(r_v=x['cases'][0]['points'][0]['classical_r_v']),
        lambda x:x['cases'][1]['points'][1].update(rho_v='0'),
        lambda x:x['cases'][2]['points'][2].update(rho_vp='0'),
        lambda x:x['cases'][0]['apparent_horizon'].update(r_v='1/100'),
        lambda x:x['scope'].update(Page_event_derived=True),
        lambda x:x['scope'].update(original_finite_host_return=True),
        lambda x:x['scope'].update(apparent_horizon_is_event_horizon=True),
        lambda x:x.update(cases=[])]
    for mutate in mutations:
        bad=deepcopy(d);mutate(bad)
        try:check(bad)
        except (AssertionError,KeyError,ValueError,ZeroDivisionError):continue
        raise AssertionError('corrupted source constraint accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.dynamical_shell_source import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    d=json.loads(CERT.read_text());result=check(d);result['corruptions_rejected']=corruptions(d)
    result['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':main()
