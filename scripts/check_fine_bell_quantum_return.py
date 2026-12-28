#!/usr/bin/env python3
"""Independent source-entry and exact marginal/reference checks for new consumer."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1];CERT=ROOT/'certificates/fine_bell_quantum_return_v1.json'


def read(a):return [[Q(x) for x in row] for row in a]
def mm(a,b):return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Q(0)) for j in range(len(b[0]))] for i in range(len(a))]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def scale(a,c):return [[c*x for x in row] for row in a]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def eye(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]


def bell_vectors():return [[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]]
def bell(k):
    v=bell_vectors()[k];return [[Q(x*y,2) for y in v] for x in v]


def check(d):
    assert d['schema']=='bh-fine-bell-quantum-return-v1'
    assert d['original_source']==dict(word=['H_B','CX_BC','H_C','CX_CD'],decoder=['CX_CD','H_C'],
        emission_order=['C','D','B','A'],cut=2,B_at_cut='Hole, next-to-emitted; geometric ownership not inferred')
    assert d['shared_B_consumer']==dict(AB_source='I_4/4',full_CQAB_source_equality=True,
        pure_BC_Bell_shared_output_exists=False,scope='marginal source port only; no arbitrary Ref or full chronology equality')
    assert len(d['cases'])==2
    p=bell(0);q=add(eye(4),scale(p,-1));mixed=scale(eye(4),Q(1,4))
    for diary,c in enumerate(d['cases']):
        assert c['diary']==diary and read(c['AB'])==mixed
        expected=[[Q(0)]*16 for _ in range(16)]
        for a,b,x,y,aa,bb,xx,yy in product(range(2),repeat=8):
            if a==aa and x==y and xx==yy:
                expected[8*a+4*b+2*x+y][8*aa+4*bb+2*xx+yy]=Q((-1)**(b*(x+diary)+bb*(xx+diary)),8)
        assert read(c['source'])==expected
        branches=[scale(q,Q(1,4)),scale(p,Q(1,4))]
        assert [read(x) for x in c['binary_CQAB']]==[read(x) for x in c['fine_CQAB']]==branches
        target=bell(diary)
        assert read(c['decoded_uninserted_BC'])==target
        assert read(c['binary_then_decoded_BC'])==add(scale(target,Q(1,2)),scale(eye(4),Q(1,8)))
        assert read(c['fine_then_decoded_BC'])==mixed
        assert list(map(Q,c['phase_bell_overlaps']))==[Q(5,8),Q(1,4)]
    r=d['reference_counterexample'];omega=[[Q(0)]*16 for _ in range(16)]
    for a in range(4):
        for b in range(4):omega[5*a][5*b]=Q(1,4)
    assert read(r['input'])==omega and r['AB']=='I_4/4' and r['original_purifier_retained'] is True
    v=[q[j][i] for i in range(4) for j in range(4)]
    effect=[[v[i]*v[j]/3 for j in range(16)] for i in range(16)]
    assert read(r['comparison_effect'])==effect
    assert mm(effect,effect)==effect and tr(effect)==1
    # On Omega_4, (I tensor P)|Omega_4> is vec(P)/2. Build both
    # unnormalized NO states directly, independently of the gate producer.
    binary_no=[[x*y/4 for y in v] for x in v]
    fine_no=[[Q(0)]*16 for _ in range(16)]
    for k in range(1,4):
        pk=bell(k);vk=[pk[j][i] for i in range(4) for j in range(4)]
        fine_no=add(fine_no,[[x*y/4 for y in vk] for x in vk])
    assert Q(r['binary_NO_probability'])==tr(mm(effect,binary_no))==Q(3,4)
    assert Q(r['fine_NO_probability'])==tr(mm(effect,fine_no))==Q(1,4)
    assert Q(r['full_record_reference_distance_lower'])==Q(1,2)
    bill=d['causal_completed_filter_bill']
    assert bill['groups']==dict(flag_X=['H','S','S','H']*2,
        transfer_phase=['S']*2,B_phase=['S']*2,fallback_X=['H','S','S','H'],
        EPR_preparation=['H','CX']*2,local_parities=['CX']*4+['H']*4)
    word=sum(bill['groups'].values(),[])
    assert bill['native_calls']=={g:word.count(g) for g in ['H','S','CX']}==dict(H=12,S=10,CX=6)
    assert bill['native_total']==len(word)==28 and bill['Z_reads']==6 and bill['fresh_zero_qubits']==8
    assert bill['analog_selector_pulses']==4 and bill['conditional_exchange_pulses']==2
    assert bill['outside_parity_calls']==dict(H=2,CX=2) and bill['inward_classical_bits']==3
    assert Q(bill['per_native_read_preparation_error'])==Q(1,6500)
    assert Q(bill['conditional_native_error'])==Q(42,6500)
    assert bill['other_existing_error_categories']==5 and bill['static_B_barrier_error_upper']=='2^-215'
    assert Q(5,250)+Q(42,6500)+Q(1,2**215)<Q(bill['conditional_total_error_upper'])==Q(7,250)
    assert bill['earned_global_resource_return'] is False
    t=d['fixed_barrier_tail']
    assert t==dict(state='positive two-delta halfline flat-past ground state, actual retarded continuation',
        lambda_M='2^2048',alpha_M_lower=2**15,profile_derivative_upper='2^185',
        prefactor_upper='2^17',decay_exponent_lower=1024,RMS_upper='2^-822',full_moving_network_bound_paid=False)
    assert Q(2**15,20)>1024 and 1+3*(2**15+1500)<2**17
    assert 185+17-1024==-822
    assert Q(833,800)**2>Q(121,120)**3 and Q(857,800)**2<Q(3,2)**3
    return dict(actual_original_sources=2,source_entries=512,complete_CQAB_returns=4,
                post_infall_quantum_discriminators=2,actual_purified_reference_cases=1,
                auxiliary_past_tail_components=1,distributed_native_calls=28,old_model_runs=0)


def corruptions(d):
    changes=[lambda x:x['original_source'].update(B_at_cut='exterior'),
        lambda x:x['cases'][0]['source'][0].__setitem__(0,'0'),
        lambda x:x['cases'][1].update(fine_CQAB=x['cases'][1]['binary_CQAB'][::-1]),
        lambda x:x['cases'][0].update(phase_bell_overlaps=['5/8','5/8']),
        lambda x:x['shared_B_consumer'].update(scope='all references and histories'),
        lambda x:x['reference_counterexample'].update(fine_NO_probability='3/4'),
        lambda x:x['reference_counterexample'].update(original_purifier_retained=False),
        lambda x:x['fixed_barrier_tail'].update(full_moving_network_bound_paid=True),
        lambda x:x.update(cases=[]),
        lambda x:x['causal_completed_filter_bill'].update(native_total=18),
        lambda x:x['causal_completed_filter_bill'].update(earned_global_resource_return=True)]
    for change in changes:
        bad=deepcopy(d);change(bad)
        try:check(bad)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupted source return accepted')
    return len(changes)


def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.fine_bell_quantum_return import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    d=json.loads(CERT.read_text());r=check(d);r['corruptions_rejected']=corruptions(d)
    r['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest();print(json.dumps(r,sort_keys=True))


if __name__=='__main__':main()
