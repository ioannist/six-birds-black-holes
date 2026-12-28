#!/usr/bin/env python3
"""Independent finite index/Dirichlet and physical-state audit.

Replica sums are audited by expanding tensor indices, eliminating unmatched
phases and evaluating Dirichlet monomials; the audit does not call the
producer's permutation/cycle/moment/density routines.
"""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from pathlib import Path
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]


def dec(x):
    assert isinstance(x,list) and len(x)==2 and all(type(z) is int for z in x)
    assert x[1]>0
    q=F(*x)
    assert [q.numerator,q.denominator]==x
    return q


def exact_index_moment(d,a,b,traces):
    order=sum(k for _,k in traces)
    coords=list(product(range(d),range(a),range(b)))
    # Build each trace directly; reduced-matrix bra indices cycle only the
    # retained factors. Unobserved H always stays on the same replica.
    groups=[]
    offset=0
    for cut,n in traces:
        assert cut in ('A','AB') and n>0
        groups.append((cut,list(range(offset,offset+n))))
        offset+=n
    total=0
    for ket in product(coords,repeat=order):
        bra=list(ket)
        for cut,slots in groups:
            for j,q in enumerate(slots):
                nxt=slots[(j+1)%len(slots)]
                bra[q]=(ket[q][0],ket[nxt][1],ket[nxt][2] if cut=='AB' else ket[q][2])
        counts=Counter(ket)
        if counts==Counter(bra):
            total+=prod(factorial(v) for v in counts.values())
    radial=prod(range(d*a*b,d*a*b+order))
    return total,radial,F(total,radial)


def mmul(x,y):
    return [[sum(x[i][k]*y[k][j] for k in range(len(y)))
             for j in range(len(y[0]))] for i in range(len(x))]


def independent_state(columns):
    vector=[F(x) for row in columns for x in row]
    t=sum(x*x for x in vector)
    assert t>0
    rho=[[u*v/t for v in vector] for u in vector]
    # Tensor order H,A,B: literal full 8x8 pure density then partial trace.
    ab=[[sum(rho[4*h+i][4*h+j] for h in range(2)) for j in range(4)] for i in range(4)]
    aa=[[sum(rho[4*h+2*u+v][4*h+2*w+v] for h in range(2) for v in range(2))
         for w in range(2)] for u in range(2)]
    ent=[]; pur=[]
    for r in (aa,ab):
        assert sum(r[i][i] for i in range(len(r)))==1
        square=mmul(r,r);p=sum(square[i][i] for i in range(len(r)))
        assert p in (F(1),F(1,2))
        assert square==[[p*x for x in row] for row in r]
        pur.append(p);ent.append(int(p==F(1,2)))
    # PSD is earned by the partial trace of the displayed outer-product state.
    return t,aa,ab,pur,ent


def check_catalog(c,paths):
    pairs=Counter(tuple(p) for p in paths);n=len(paths)
    actual=[[F(pairs[i,j],n) for j in range(2)] for i in range(2)]
    current=[sum(r) for r in actual];future=[sum(actual[i][j] for i in range(2)) for j in range(2)]
    assert [[dec(x) for x in r] for r in c['joint']]==actual
    assert [dec(x) for x in c['current']]==current
    assert [dec(x) for x in c['future']]==future
    for i in range(2):
        expected=[q/current[i] for q in actual[i]] if current[i] else future
        assert [dec(x) for x in c['rows'][i]]==expected
        assert sum(expected)==1
    return actual


def verify(data):
    assert data['schema']=='replica-gravity-exact-control-v1'
    assert data['dimensions']==dict(d=2,a=2,b=2,blocks=4,total_species=16)
    for flag in ('full_continuum_JT_saddle_claim','physical_evaporation_clock_claim',
                 'island_or_original_finite_row_agreement_claim','ensemble_sampling_or_asymptotic_certificate'):
        assert data[flag] is False
    assert len(data['replica_cases'])==40
    expected_traces=((('A',2),),(('AB',2),),(('A',3),),(('AB',3),),
                     (('A',2),('AB',2)),(('A',2),('A',2)),
                     (('AB',2),('AB',2)),(('A',1),('AB',1)))
    expected={(d,a,b,tr) for d,a,b in ((1,2,2),(2,1,2),(2,2,1),(2,2,2),(3,2,2))
              for tr in expected_traces}
    keys=[(c['d'],c['a'],c['b'],tuple(tuple(t) for t in c['traces']))
          for c in data['replica_cases']]
    assert len(set(keys))==40 and set(keys)==expected
    for c in data['replica_cases']:
        d,a,b=c['d'],c['a'],c['b'];assert min(d,a,b)>0
        numerator,radial,value=exact_index_moment(d,a,b,c['traces'])
        assert (c['wick'],c['radial'],dec(c['normalized']))==(numerator,radial,value)
        # Independent closed moments discriminate radial and shared-instance errors.
        tr=[tuple(t) for t in c['traces']];D=d*a*b
        if tr==[('A',2)]:assert value==F(a+b*d,D+1)
        if tr==[('AB',2)]:assert value==F(a*b+d,D+1)
        if tr==[('A',2),('AB',2)]:
            q=(a+d*b)*(a*b+d)
            assert value==F((D+4)*q+2*(a*d+b),(D+1)*(D+2)*(D+3))
        if tr==[('A',2),('A',2)]:
            var=value-F(a+b*d,D+1)**2
            assert var==F(2*(a*a-1)*((b*d)**2-1),(D+1)**2*(D+2)*(D+3))
    paths={}
    assert set(data['states'])=={'product','ghz','bell_AB','bell_BH'}
    for name,s in data['states'].items():
        assert len(s['columns'])==2 and all(len(r)==4 for r in s['columns'])
        assert all(type(x) is int for r in s['columns'] for x in r)
        t,aa,ab,purity,entropy=independent_state(s['columns'])
        assert dec(s['norm'])==t
        assert [[dec(z) for z in r] for r in s['A']]==aa
        assert [[dec(z) for z in r] for r in s['AB']]==ab
        assert [dec(q) for q in s['purity']]==purity
        assert s['entropy_bits']==entropy
        paths[name]=entropy
    assert paths==dict(product=[0,0],ghz=[1,1],bell_AB=[1,0],bell_BH=[0,1])
    dc=check_catalog(data['catalogs']['diagonal'],[paths['product'],paths['ghz']])
    ac=check_catalog(data['catalogs']['antidiagonal'],[paths['bell_AB'],paths['bell_BH']])
    check_catalog(data['catalogs']['all_blocks'],list(paths.values()))
    check_catalog(data['catalogs']['singleton'],[paths['product']])
    assert data['catalogs']['diagonal']['current']==data['catalogs']['antidiagonal']['current']
    assert data['catalogs']['diagonal']['future']==data['catalogs']['antidiagonal']['future']
    assert sum(abs(dc[i][j]-ac[i][j]) for i in range(2) for j in range(2))/2==1
    rs=[[dec(q) for q in r] for r in data['resampled_diagonal_joint']]
    assert rs==[[F(1,4)]*2 for _ in range(2)]
    assert sum(abs(dc[i][j]-rs[i][j]) for i in range(2) for j in range(2))/2==F(1,2)


def corruptions(data):
    changes=[('replica_cases',0,'radial'),('replica_cases',4,'wick')]
    bad=[]
    for top,i,key in changes:
        v=deepcopy(data);v[top][i][key]+=1;bad.append(v)
    v=deepcopy(data);c=v['replica_cases'][24];n=sum(t[1] for t in c['traces']);c['radial']=(c['a']*c['b']*c['d'])**n;bad.append(v)
    v=deepcopy(data);v['states']['product']['AB'][0][0]=[1,2];bad.append(v)
    v=deepcopy(data);v['states']['bell_AB']['entropy_bits']=[0,0];bad.append(v)
    v=deepcopy(data);v['states']['ghz']['norm']=[1,1];bad.append(v)
    v=deepcopy(data);v['catalogs']['diagonal']['joint']=v['resampled_diagonal_joint'];bad.append(v)
    v=deepcopy(data);v['catalogs']['singleton']['rows'][1]=[[1,2],[1,2]];bad.append(v)
    v=deepcopy(data);v['full_continuum_JT_saddle_claim']=True;bad.append(v)
    v=deepcopy(data);v['replica_cases'][0]['d']=0;bad.append(v)
    v=deepcopy(data);v['replica_cases'][1]=deepcopy(v['replica_cases'][0]);bad.append(v)
    for v in bad:
        try:verify(v)
        except (AssertionError,ZeroDivisionError,ValueError):pass
        else:raise AssertionError('accepted a corrupted certificate')
    return len(bad)


def main():
    ap=argparse.ArgumentParser();group=ap.add_mutually_exclusive_group(required=True)
    group.add_argument('--output',type=Path);group.add_argument('--check',type=Path);args=ap.parse_args()
    source=ROOT/'src/six_birds_bh/replica_gravity.py'
    if args.check:
        data=json.loads(args.check.read_text());verify(data)
        assert data['audit']['producer_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
        assert data['audit']['checker_sha256']==hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        print(json.dumps(dict(status='PASS',mode='independent_certificate_check',certificate=str(args.check))))
        return
    spec=importlib.util.spec_from_file_location('replica_gravity_producer',source)
    model=importlib.util.module_from_spec(spec);spec.loader.exec_module(model)
    data=model.build();verify(data);n=corruptions(data)
    data['audit']=dict(replica_index_contractions=40,actual_boundary_blocks=4,
                      supported_and_unsupported_catalogs=4,rejected_corruptions=n,
                      producer_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                      checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    assert not args.output.exists();args.output.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(status='PASS',**data['audit'],certificate=str(args.output))))


if __name__=='__main__':main()
