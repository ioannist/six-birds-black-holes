#!/usr/bin/env python3
"""Check finite branch operators by parity algebra and independent block sums."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/flagged_quantum_consumer_v1.json'


def read(a):return [[Q(x) for x in r] for r in a]
def eye(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def zero(n):return [[Q(0)]*n for _ in range(n)]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c):return [[c*x for x in r] for r in a]
def tr(a):return sum((a[i][i] for i in range(len(a))),Q(0))
def transpose(a):return [list(r) for r in zip(*a)]


def mm(a,b):
    # Skip exact zeros; the channel has sixteen sparse rank-one operators.
    n=len(a);out=zero(n)
    for i in range(n):
        for k in range(n):
            if a[i][k]:
                for j in range(n):
                    if b[k][j]:out[i][j]+=a[i][k]*b[k][j]
    return out


def kron(a,b):
    return [[a[i//len(b)][j//len(b)]*b[i%len(b)][j%len(b)]
             for j in range(len(a)*len(b))] for i in range(len(a)*len(b))]


def block(f,a):
    e=zero(4);e[f][f]=1
    return kron(e,a)


def check(d):
    assert d['schema']=='bh-flagged-quantum-consumer-v1'
    assert d['indexing']=='successA,successB,A,B; false=0,true=1; flags are measured and retained'
    xx=kron([[Q(0),Q(1)],[Q(1),Q(0)]],[[Q(0),Q(1)],[Q(1),Q(0)]])
    zz=[[Q(0)]*4 for _ in range(4)]
    for i in range(4):zz[i][i]=Q((-1)**((i//2)+(i%2)))
    ps=[scale(mm(add(eye(4),scale(zz,(-1)**z)),add(eye(4),scale(xx,(-1)**x))),Q(1,4))
        for z in range(2) for x in range(2)]
    p=kron(eye(4),ps[0]);yes=block(3,ps[0]);gap=add(p,scale(yes,-1))
    assert read(d['bell_effect'])==p and read(d['completed_YES_effect'])==yes
    assert read(d['positive_gap'])==gap and transpose(gap)==gap and mm(gap,gap)==gap and tr(gap)==3
    assert len(d['kraus'])==16
    complete=zero(16);dual=zero(16);ey=zero(16);ops=[]
    for k,item in enumerate(d['kraus']):
        f,b=divmod(k,4);op=read(item['op']);ops.append(op)
        assert item['flags']==[bool(f//2),bool(f%2)] and item['bell']==b
        assert item['completed_YES']==(f==3 and b==0)
        assert op==block(f,ps[b]) and transpose(op)==op and mm(op,op)==op
        complete=add(complete,mm(op,op));dual=add(dual,mm(mm(op,p),op))
        if item['completed_YES']:ey=add(ey,mm(op,op))
    assert complete==eye(16) and dual==p and ey==yes
    assert len(d['cases'])==7
    names=['TMS_comparison_only']+['Bell_flag_'+str(f) for f in range(4)]+['phase_control','coherence_control']
    weights=[Q(64,81),Q(0),Q(0),Q(0),Q(1),Q(0),Q(1,2)]
    successes=[[Q(0)]*4 for _ in range(4)]
    successes[0][0]=Q(8,9);successes[0][3]=successes[3][0]=Q(8,27);successes[3][3]=Q(8,81)
    failure=zero(4);failure[1][1]=Q(1,81)
    expected=[add(block(3,successes),block(0,failure))]+[block(f,ps[0]) for f in range(4)]
    expected.append(block(3,ps[1]));dephased=zero(4);dephased[0][0]=dephased[3][3]=Q(1,2)
    expected.append(block(3,dephased))
    for i,c in enumerate(d['cases']):
        rho=read(c['input']);assert c['name']==names[i] and rho==expected[i] and tr(rho)==1
        out=zero(16)
        for op in ops:out=add(out,mm(mm(op,rho),op))
        ab=[[sum((out[4*f+a][4*f+b] for f in range(4)),Q(0)) for b in range(4)] for a in range(4)]
        assert read(c['output_AB'])==ab and Q(c['total_mass'])==tr(out)==1
        assert Q(c['completed_YES'])==tr(mm(yes,rho))==weights[i]
        assert Q(c['retained_AB_Bell'])==tr(mm(ps[0],ab))==tr(mm(p,rho))
        assert Q(c['retained_AB_Bell'])>=Q(c['completed_YES'])
    ref=d['reference_case'];assert ref['flags']==[True,True]
    rho=zero(8)
    for i in [0,7]:
        for j in [0,7]:rho[i][j]=Q(1,2)
    assert read(ref['input_RefAB'])==rho
    op=kron(eye(2),ps[0]);out=mm(mm(op,rho),op)
    marginal=[[sum((out[4*a+i][4*b+i] for i in range(4)),Q(0)) for b in range(2)] for a in range(2)]
    assert read(ref['weighted_YES_Ref'])==marginal==[[Q(1,4)]*2 for _ in range(2)]
    t=d['conditional_threshold'];a=Q(t['source_YES_lower'])-Q(t['total_implementation_error_upper'])
    assert a==Q(t['completed_YES_strict_lower'])==Q(5671,8100)
    assert Q(t['partner_BC_Bell_lower'])==Q(4,5) and Q(t['accepted_monogamy_upper'])==Q(3,2)
    assert a+Q(4,5)-Q(3,2)==Q(t['strict_gap'])==Q(1,8100)
    assert Q(t['joint_matching_probability_error_sum_must_exceed'])==Q(1,8100)
    assert t['physical_implementation_bound_fully_paid'] is False and d['old_model_runs']==0
    return dict(composed_Kraus=16,universal_dual_returns=2,positive_gap_rank=3,
        finite_interface_cases=7,reference_coherence_cases=1,old_model_runs=0)


def corruptions(d):
    mutations=[lambda x:x['kraus'][0].update(completed_YES=True),
        lambda x:x['kraus'][12]['op'][12].__setitem__(12,'0'),
        lambda x:x['cases'][0].update(completed_YES='4/5'),
        lambda x:x['cases'][1].update(completed_YES='1'),
        lambda x:x['positive_gap'][0].__setitem__(0,'0'),
        lambda x:x['reference_case']['weighted_YES_Ref'][0].__setitem__(1,'0'),
        lambda x:x['conditional_threshold'].update(strict_gap='0'),
        lambda x:x['conditional_threshold'].update(physical_implementation_bound_fully_paid=True),
        lambda x:x.update(cases=[])]
    for mutate in mutations:
        bad=deepcopy(d);mutate(bad)
        try:check(bad)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupted quantum consumer accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.flagged_quantum_consumer import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    d=json.loads(CERT.read_text());result=check(d);result['corruptions_rejected']=corruptions(d)
    result['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':main()
