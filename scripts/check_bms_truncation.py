#!/usr/bin/env python3
"""Independent exact checker of new BMS finite sources and sparse protocol.

The graph is reconstructed from four explicit equally likely mechanism coins;
each scale is enumerated once, then cached for the corruption controls.
"""
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib
import json
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def coded(N,q,x):
    value = N*F(x)
    return (value.numerator//value.denominator)%q


def lifted(N,q,a):
    return F(((a+q//2)%q)-q//2,N)


@lru_cache(maxsize=None)
def coin_graph(q):
    result = {}
    for h,a,b,p in product(range(2),range(q),range(q),range(2)):
        z = h,a,b,p
        weights = {}
        for mode,sign in product(range(2),range(2)):
            if mode == 0:
                w = h,a,b,1-p
            elif p == 0:
                w = h,b,a,p
            else:
                w = h,(a+(1 if sign==0 else -1))%q,b,p
            weights[w] = weights.get(w,0)+1
        result[z] = weights
    incoming = {z:0 for z in result}; digest = hashlib.sha256()
    need(len(result)==4*q*q, 'whole original paired source')
    for z in sorted(result):
        need(sum(result[z].values())==4, 'actual stochastic rows')
        for w,k in sorted(result[z].items()):
            need(k>0 and result[w].get(z,0)==k, 'actual uniform detailed balance')
            need(w[0]==z[0], 'all moves preserve hard current')
            incoming[w] += k
            digest.update((','.join(map(str,z))+'>'+','.join(map(str,w))+':'+str(k)+'\n').encode())
    need(all(v==4 for v in incoming.values()), 'actual uniform stationary law')
    return dict(states=len(result),directed_edges=sum(len(r) for r in result.values()),
        quarter_rows_sha256=digest.hexdigest(),row_mass='1',uniform_mass=str(F(1,4*q*q)),
        detailed_balance_failures=0,stationarity_failures=0,current_changes=0,finite_autonomous_EPR='0')


def conditional_row(q,p,x):
    # Pull back two sign-coin outcomes, including duplicate angular outcomes.
    h,a,b = x; out = {}
    for sign in [1,-1]:
        target = (h,b,a) if p==0 else (h,(a+sign)%q,b)
        out[target] = out.get(target,F(0))+F(1,2)
    return out


def composed_entry(q,p,r,x,y):
    return sum(v*conditional_row(q,r,z).get(y,F(0)) for z,v in conditional_row(q,p,x).items())


def audit(data):
    need(set(data)==set(('schema scope canonical_noncomputable_sphere_net_executed '
        'smooth_parameter continuum_limit_evidence returns').split()), 'closed top schema')
    need(data['schema']=='bh-bms-truncation-v1' and data['scope']==
        'paired_spherical_anchor_generic_automaton_and_window_instances', 'finite fixture scope')
    need(data['canonical_noncomputable_sphere_net_executed'] is False and
        data['continuum_limit_evidence']=='separate_Lean_uniform_C0_return_not_finite_graph_enumeration',
        'finite versus uniform limit boundary')
    need(data['smooth_parameter']=='ambient_first_coordinate/7; actual east/west restrictions', 'physical parameter')
    need([r['stage'] for r in data['returns']]==[0,3,7], 'fixed scale coverage')
    expected_keys=set(('stage scale period edge_count sphere_anchors rotation local_group_card '
        'affine_action_card automaton_minimum_rank protocol AB BA P3 strobe_forward strobe_reverse '
        'strobe_EPR parameter vacuum bound no_wrap_guard addition_guard codes vacuum_codes decoded '
        'composed_codes decoded_composition decoded_inverse rotated_decoded error composition_error '
        'hard_current_split future_arrival_split wrap_control bounded_stationary_window_mass '
        'continuum_stationary_probability_or_EPR_limit_claimed').split())
    for row in data['returns']:
        need(set(row)==expected_keys, 'closed source row schema')
        N=row['stage']+1; q=2*N*N+1
        need(row['scale']==N and row['period']==q and q>=3, 'independent growing window')
        need(row['edge_count']==2 and row['sphere_anchors']==[['1','0','0'],['-1','0','0']]
            and row['rotation']==[1,0], 'actual moved sphere orbit')
        need(row['local_group_card']==q**2 and row['automaton_minimum_rank']==2*q*q, 'full translation group/minimum rank')
        # Both affine choices and every translation parameter are distinguished
        # by their actual action on zero and the first basis vector.
        signatures=set()
        for a,b in product(range(q),repeat=2):
            signatures.add((a,b,(a+1)%q,b))
            signatures.add((a,b,a,(b+1)%q))
        need(len(signatures)==row['affine_action_card']==2*q*q, 'exact affine law parameter coverage')
        need(row['protocol']==coin_graph(q), 'same autonomous protocol, full exact graph')
        x=(0,0,0); y=(0,1,0)
        ab=composed_entry(q,0,1,x,y); ba=composed_entry(q,1,0,x,y)
        need(F(row['AB'])==ab==F(1,2) and F(row['BA'])==ba==0
            and F(row['P3'])==abs(ab-ba)==F(1,2), 'actual same-source noncommutator')
        reverse=composed_entry(q,0,1,y,x)
        need(F(row['strobe_forward'])==ab>0 and F(row['strobe_reverse'])==reverse==0
            and row['strobe_EPR']=='positive_infinity', 'different scheduled-process control')
        f=list(map(F,row['parameter'])); C=list(map(F,row['vacuum']))
        need(f==[F(1,7),F(-1,7)] and C==[F(1,11)+F(1,13),-F(1,11)+F(1,13)], 'actual smooth coordinate restrictions')
        B=F(1,7)+F(1,11)+F(1,13)
        need(F(row['bound'])==B and row['no_wrap_guard']==(B+3<=N)
            and row['addition_guard']==(2*B+3<=N), 'explicit bounded-amplitude applicability')
        fc=[coded(N,q,a) for a in f]; cc=[coded(N,q,a) for a in C]
        need(row['codes']==fc and row['vacuum_codes']==cc, 'same scalar floor encoding')
        need(row['composed_codes']==[(a+b)%q for a,b in zip(fc,cc)], 'exact finite group addition')
        decoded=[lifted(N,q,a) for a in fc]; composed=[lifted(N,q,a) for a in row['composed_codes']]
        need(list(map(F,row['decoded']))==decoded and list(map(F,row['decoded_composition']))==composed,
            'actual centered decoder')
        need(list(map(F,row['decoded_inverse']))==[lifted(N,q,-a) for a in fc]
            and list(map(F,row['rotated_decoded']))==decoded[::-1], 'actual inverse and physical half-turn')
        err=[abs(a-b) for a,b in zip(decoded,f)]; ce=[abs(a-b-c) for a,b,c in zip(composed,f,C)]
        need(list(map(F,row['error']))==err and list(map(F,row['composition_error']))==ce, 'actual approximation errors')
        if row['no_wrap_guard']:need(all(e<=F(1,N) for e in err), 'proved one-step scalar bill')
        if row['addition_guard']:need(all(e<=F(2,N) for e in ce), 'actual composed-action bill')
        need(row['hard_current_split']==[0,0] and list(map(F,row['future_arrival_split']))==[0,F(1,N)],
             'current-trivial predictive retarded-time split')
        wc=row['wrap_control']; value=F(N+1); actual=lifted(N,q,coded(N,q,value))
        need(wc==dict(input=str(value),decoded=str(actual),exact_real_translation_return=False)
            and actual!=value, 'no false global real group homomorphism')
        mass=F(sum(abs(lifted(N,q,a))<=1 for a in range(q)),q)
        need(F(row['bounded_stationary_window_mass'])==mass and
            row['continuum_stationary_probability_or_EPR_limit_claimed'] is False,
            'finite stationary law is not a claimed normalized continuum limit')
    return dict(scales=3,exhaustive_protocol_states=sum(4*(2*N*N+1)**2 for N in [1,4,8]),
        exhaustive_protocol_directed_edges=sum(10*(2*N*N+1)**2 for N in [1,4,8]),
        same_source_P3_EPR_returns=3,scalar_action_returns=6,wrap_controls=3,
        finite_graph_enumerations=coin_graph.cache_info().misses,old_model_runs=0)


def rejections(data):
    changes=[lambda d:d.__setitem__('canonical_noncomputable_sphere_net_executed',True),
        lambda d:d['returns'][0].__setitem__('local_group_card',3),
        lambda d:d['returns'][0].__setitem__('rotation',[0,1]),
        lambda d:d['returns'][1].__setitem__('period',9),
        lambda d:d['returns'][0]['protocol'].__setitem__('uniform_mass','1/18'),
        lambda d:d['returns'][0]['protocol'].__setitem__('quarter_rows_sha256','0'*64),
        lambda d:d['returns'][0].__setitem__('AB','0'),
        lambda d:d['returns'][0].__setitem__('P3','0'),
        lambda d:d['returns'][0].__setitem__('strobe_EPR','0'),
        lambda d:d['returns'][1]['decoded'].__setitem__(0,'1/7'),
        lambda d:d['returns'][1]['codes'].__setitem__(0,1),
        lambda d:d['returns'][2]['composed_codes'].__setitem__(0,0),
        lambda d:d['returns'][1].__setitem__('addition_guard',False),
        lambda d:d['returns'][1]['decoded_inverse'].__setitem__(0,'1'),
        lambda d:d['returns'][0]['future_arrival_split'].__setitem__(1,'0'),
        lambda d:d['returns'][1]['wrap_control'].__setitem__('exact_real_translation_return',True),
        lambda d:d['returns'][1].__setitem__('bounded_stationary_window_mass','1'),
        lambda d:d['returns'][0].__setitem__('continuum_stationary_probability_or_EPR_limit_claimed',True)]
    for i,change in enumerate(changes,1):
        bad=deepcopy(data);change(bad)
        try:audit(bad)
        except (ValueError,KeyError,IndexError,TypeError,ZeroDivisionError):continue
        raise ValueError(f'corruption{i} accepted')
    return len(changes)


if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text());report=audit(data)
    report['corruptions_rejected']=rejections(data)
    need(report['finite_graph_enumerations']==3,'mutations reuse checked graphs')
    print(json.dumps(dict(status='PASS',**report),sort_keys=True))
