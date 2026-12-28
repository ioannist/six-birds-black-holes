#!/usr/bin/env python3
"""Check actual finite causality witness, distributed circuit and scope boundary."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/causal_bell_boundary_v1.json'


def decode(a):return [[Q(x) for x in row] for row in a]
def mm(a,b):return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Q(0)) for j in range(len(b[0]))] for i in range(len(a))]
def plus(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def scaled(a,c):return [[c*x for x in row] for row in a]
def pvm():
    vectors=[[1,0,0,1],[1,0,0,-1],[0,1,1,0],[0,1,-1,0]]
    return [[[Q(x*y,2) for y in v] for x in v] for v in vectors]


def check(d):
    assert d['schema']=='bh-causal-bell-boundary-v1'
    assert d['original_instrument']=='binary Bell Luders, quantumABretained'
    z=[[Q(1),Q(0)],[Q(0),Q(0)]];mixed=[[Q(1,2),Q(0)],[Q(0),Q(1,2)]]
    assert len(d['witnesses'])==2
    for a,w in enumerate(d['witnesses']):
        assert w['inside']==a
        expected=[[Q(int(i==j==2*a)) for j in range(4)] for i in range(4)]
        assert decode(w['input'])==expected and decode(w['input_outside'])==z
        assert decode(w['binary_outside'])==(mixed if a==0 else z)
        assert decode(w['fine_outside'])==mixed
    ps=pvm();ident=[[Q(int(i==j)) for j in range(4)] for i in range(4)]
    q=plus(ident,scaled(ps[0],-1));ops=d['distributed'];ks={s:decode(k) for s,k in ops['kraus'].items()}
    assert len(ks)==16
    complete=[[Q(0)]*4 for _ in range(4)]
    for s,k in ks.items():
        assert len(s)==4 and set(s)<={'0','1'}
        zA,zB,xA,xB=map(int,s);label=2*(zA^zB)+(xA^xB)
        assert k==scaled(ps[label],Q(1,2))
        complete=plus(complete,mm(k,k))
    assert complete==ident
    assert ops['local_gates']==dict(H=4,CX=4) and ops['preparation_gates']==dict(H=2,CX=2)
    assert ops['ancilla_Z_reads']==4 and ops['exterior_data_retained'] is True
    assert ops['communication']=='only exterior-to-interior two classical bits after local operations'
    assert d['return_scope']=='terminal Bool+Ref afterdiscardingAB; no laterquantumABuse'
    assert len(d['terminal_operator_basis'])==16
    for row,(i,j) in zip(d['terminal_operator_basis'],product(range(4),repeat=2)):
        assert (row['row'],row['column'])==(i,j)
        x=[[Q(int(a==i and b==j)) for b in range(4)] for a in range(4)]
        binary=[mm(mm(q,x),q),mm(mm(ps[0],x),ps[0])]
        fine_false=[[Q(0)]*4 for _ in range(4)]
        for p in ps[1:]:fine_false=plus(fine_false,mm(mm(p,x),p))
        assert list(map(Q,row['binary_traces']))==list(map(Q,row['fine_traces']))==[tr(b) for b in binary]
        assert tr(fine_false)==tr(binary[0])
        # Actual circuit's coarsened branch equals the fine branch, not binary.
        for outcome in (False,True):
            branch=[[Q(0)]*4 for _ in range(4)]
            for s,k in ks.items():
                good=(int(s[0])^int(s[1]))==0 and (int(s[2])^int(s[3]))==0
                if good==outcome:branch=plus(branch,mm(mm(k,x),k))
            assert branch==(binary[1] if outcome else fine_false)
            # Retaining exterior ancilla bits adds exactly two independent
            # coins to the terminal Bool+Ref branch, not new source content.
            for outside_bits in product(range(2),repeat=2):
                coin_branch=[[Q(0)]*4 for _ in range(4)]
                for s,k in ks.items():
                    good=(int(s[0])^int(s[1]))==0 and (int(s[2])^int(s[3]))==0
                    if good==outcome and (int(s[1]),int(s[3]))==outside_bits:
                        coin_branch=plus(coin_branch,mm(mm(k,x),k))
                assert tr(coin_branch)==tr(binary[int(outcome)])/4
    r=d['robust_comparison']
    expected=[['8/9','0','0','8/27'],['0','1/81','0','0'],['0','0','0','0'],['8/27','0','0','8/81']]
    assert r['sigma']==expected and r['label']=='comparison only, not installed actual field source'
    s=decode(expected);xf=[[s[i^2][j^2] for j in range(4)] for i in range(4)]
    assert decode(r['flipped'])==xf
    probs=[]
    for state in (s,xf):
        out=plus(mm(mm(q,state),q),mm(mm(ps[0],state),ps[0]))
        probs.append(out[1][1]+out[3][3])
    assert probs==[Q(41,81),Q(17,162)]==list(map(Q,r['binary_outside_one']))
    assert Q(r['contrast'])==probs[0]-probs[1]==Q(65,162)
    assert Q(r['actual_distance_upper'])==Q(37,500)
    assert Q(r['causal_uniform_approximation_error_lower'])==Q(65,324)-Q(37,500)==Q(1282,10125)>Q(1,10)>Q(1,25)
    clocks=d['independent_spectator_clocks']
    assert d['clock_scope']=='same emitted order/identity schedule/local AB source, different Clifford spectator formations; no joined physical Page clock asserted'
    assert [x['order'] for x in clocks]==[['B','C0','C1','C2','C3','C4','C5','A']]*2
    assert [x['spectator_pairs'] for x in clocks]==[[[0,3],[1,4],[2,5]],[[0,1],[2,3],[4,5]]]
    assert [x['open_pairs'] for x in clocks]==[[0,1,2,3,2,1,0],[0,1,0,1,0,1,0]]
    assert [x['first_maximum'] for x in clocks]==[4,2]
    pb=Q(65,81);pab=Q(6401,6561)
    for c in clocks:
        expected=[Q(1)]+[pb/Q(2**n) for n in c['open_pairs']]+[pab]
        assert list(map(Q,c['radiation_purity']))==expected
        assert expected.index(min(expected))==c['first_maximum']
    return dict(valid_density_witnesses=2,protocol_kraus=16,operator_basis_cases=16,terminal_branch_returns=32,
                full_branch_circuit_returns=32,outside_coin_returns=128,
                robust_comparison_cases=2,spectator_clocks=2,old_model_runs=0)


def corruptions(d):
    changes=[lambda x:x['witnesses'][1].update(binary_outside=[['1/2','0'],['0','1/2']]),
        lambda x:x['distributed']['kraus']['0000'][0].__setitem__(0,'0'),
        lambda x:x['distributed'].update(communication='interior-to-exterior'),
        lambda x:x.update(return_scope='all quantum continuations'),
        lambda x:x['terminal_operator_basis'][0].update(fine_traces=['0','0']),
        lambda x:x['robust_comparison'].update(actual_distance_upper='0'),
        lambda x:x['robust_comparison'].update(causal_uniform_approximation_error_lower='0'),
        lambda x:x['independent_spectator_clocks'][1].update(first_maximum=1)]
    for change in changes:
        bad=deepcopy(d);change(bad)
        try:check(bad)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupted boundary accepted')
    return len(changes)


def main():
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.causal_bell_boundary import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    data=json.loads(CERT.read_text());r=check(data);r['corruptions_rejected']=corruptions(data)
    r['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest();print(json.dumps(r,sort_keys=True))


if __name__=='__main__':main()
