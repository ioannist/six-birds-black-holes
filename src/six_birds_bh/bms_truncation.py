"""Exact paired-anchor instances of the new BMS automaton/window protocol.

The pair is the actual east/west sphere orbit. It instantiates the generic
finite automaton, not an executable output of the canonical compact-net choice.
Sparse quarter-weight rows avoid dense matrices and repeated model runs.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
import math


def encode(N, q, x):
    return math.floor(N*x) % q


def decode(N, q, a):
    r = a % q
    return F(r if r <= q//2 else r-q, N)


def phase(q, p, x):
    hard, a, b = x
    if p == 0:
        return {(hard,b,a): F(1)}
    return {(hard,(a+1)%q,b): F(1,2), (hard,(a-1)%q,b): F(1,2)}


def kernel_product(q, p, r, x, y):
    return sum(w*phase(q,r,z).get(y,F(0)) for z,w in phase(q,p,x).items())


def graph(q):
    rows = {}
    for hard,a,b,p in product(range(2),range(q),range(q),range(2)):
        z = (hard,a,b,p)
        row = {(hard,a,b,1-p): 2}
        if p == 0:
            row[(hard,b,a,p)] = 2
        else:
            row[(hard,(a+1)%q,b,p)] = 1
            row[(hard,(a-1)%q,b,p)] = 1
        rows[z] = row
    digest = hashlib.sha256()
    incoming = {z:0 for z in rows}
    bad_db = bad_current = 0
    for z,row in sorted(rows.items()):
        assert sum(row.values()) == 4
        for w,weight in sorted(row.items()):
            digest.update((','.join(map(str,z))+'>'+','.join(map(str,w))+':'+str(weight)+'\n').encode())
            incoming[w] += weight
            bad_db += rows[w].get(z,0) != weight
            bad_current += z[0] != w[0]
    return dict(states=len(rows),directed_edges=sum(map(len,rows.values())),
        quarter_rows_sha256=digest.hexdigest(),row_mass='1',
        uniform_mass=str(F(1,len(rows))),detailed_balance_failures=bad_db,
        stationarity_failures=sum(v!=4 for v in incoming.values()),
        current_changes=bad_current,finite_autonomous_EPR='0')


def build():
    rows = []
    for j in [0,3,7]:
        N = j+1; q = 2*N*N+1
        f = [F(1,7),F(-1,7)]
        C = [F(1,11)+F(1,13),F(-1,11)+F(1,13)]
        B = F(1,7)+F(1,11)+F(1,13)
        fc = [encode(N,q,x) for x in f]; cc = [encode(N,q,x) for x in C]
        combined = [(a+b)%q for a,b in zip(fc,cc)]
        values = [decode(N,q,a) for a in fc]
        composed = [decode(N,q,a) for a in combined]
        z = (0,0,0); y = (0,1,0)
        ab = kernel_product(q,0,1,z,y); ba = kernel_product(q,1,0,z,y)
        reverse = kernel_product(q,0,1,y,z)
        signatures = set()
        for turn,a,b in product(range(2),range(q),range(q)):
            signatures.add((a,b,(a+(0 if turn else 1))%q,(b+(1 if turn else 0))%q))
        wrap_x = F(N+1)
        count = sum(abs(decode(N,q,a))<=1 for a in range(q))
        rows.append(dict(stage=j,scale=N,period=q,edge_count=2,
            sphere_anchors=[['1','0','0'],['-1','0','0']],rotation=[1,0],
            local_group_card=q*q,affine_action_card=len(signatures),automaton_minimum_rank=2*q*q,
            protocol=graph(q),AB=str(ab),BA=str(ba),P3=str(abs(ab-ba)),
            strobe_forward=str(ab),strobe_reverse=str(reverse),strobe_EPR='positive_infinity',
            parameter=list(map(str,f)),vacuum=list(map(str,C)),bound=str(B),
            no_wrap_guard=B+3<=N,addition_guard=2*B+3<=N,
            codes=fc,vacuum_codes=cc,decoded=list(map(str,values)),
            composed_codes=combined,decoded_composition=list(map(str,composed)),
            decoded_inverse=[str(decode(N,q,-a)) for a in fc],
            rotated_decoded=list(map(str,values[::-1])),
            error=[str(abs(a-b)) for a,b in zip(values,f)],
            composition_error=[str(abs(a-b-c)) for a,b,c in zip(composed,f,C)],
            hard_current_split=[0,0],future_arrival_split=['0',str(F(1,N))],
            wrap_control=dict(input=str(wrap_x),decoded=str(decode(N,q,encode(N,q,wrap_x))),
                exact_real_translation_return=False),
            bounded_stationary_window_mass=str(F(count,q)),
            continuum_stationary_probability_or_EPR_limit_claimed=False))
    return dict(schema='bh-bms-truncation-v1',
        scope='paired_spherical_anchor_generic_automaton_and_window_instances',
        canonical_noncomputable_sphere_net_executed=False,
        smooth_parameter='ambient_first_coordinate/7; actual east/west restrictions',
        continuum_limit_evidence='separate_Lean_uniform_C0_return_not_finite_graph_enumeration',
        returns=rows)
