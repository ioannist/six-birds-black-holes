#!/usr/bin/env python3
"""Signed-stabilizer source replay and independent rational field circuit verifier."""
import hashlib
import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'));sys.path.insert(0,str(ROOT/'scripts'))
from six_birds_bh.stabilizer import StabilizerState
from check_recovery_models import full_stabilizer_density,require

Z=(F(0),)*4
O=(F(1),F(0),F(0),F(0))
I=(F(0),F(0),F(1),F(0))
R=(F(0),F(1,2),F(0),F(0))
ALPHABET=('h','s','sdg','x','z','t','tdg')


def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def neg(a):return tuple(-x for x in a)
def conj(a):return a[:2]+tuple(-x for x in a[2:])
def mul(a,b):
    out=[F(0)]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if x and y:out[i^j]+=x*y*(2 if i&j&1 else 1)*(-1 if i&j&2 else 1)
    return tuple(out)
def total(xs):
    out=Z
    for x in xs:out=add(out,x)
    return out

def scalar(v):
    require(type(v) is list and len(v)==4 and all(type(x) is str for x in v),'field shape')
    q=tuple(map(F,v));require(all(str(x)==s for x,s in zip(q,v,strict=True)),'canonical rational field')
    return q

def sm(a,c):return tuple(x*c for x in a)
def nonnegative(a):
    require(a[2:]==(0,0),'real fidelity')
    x,y=a[:2]
    if y==0:return x>=0
    if y>0:return x>=0 or 2*y*y>=x*x
    return x>=0 and x*x>=2*y*y

def ge(a,b):return nonnegative(add(a,neg(b)))
def eye(n):return [[O if i==j else Z for j in range(n)] for i in range(n)]
def adj(A):return [[conj(x) for x in col] for col in zip(*A,strict=True)]
def mm(A,B):return [[total(mul(x,y) for x,y in zip(row,col,strict=True)) for col in zip(*B,strict=True)] for row in A]
def read(A,n):
    require(type(A) is list and len(A)==n and all(type(row) is list and len(row)==n for row in A),'matrix dimensions')
    return [[scalar(x) for x in row] for row in A]
def lifted(U):return [[U[i%2][j%2] if i//2==j//2 else Z for j in range(4)] for i in range(4)]
def sympy_field(x):
    x=sp.expand(x);a,b=sp.expand(sp.re(x)),sp.expand(sp.im(x))
    return tuple(F(str(v)) for v in [a.coeff(sp.sqrt(2),0),a.coeff(sp.sqrt(2)),b.coeff(sp.sqrt(2),0),b.coeff(sp.sqrt(2))])
def source(g):
    s=StabilizerState(2);s.gate('h',0);s.gate('cx',0,1)
    if g:s.gate(g,0)
    M=full_stabilizer_density(s)
    return [[sympy_field(M[i,j]) for j in range(4)] for i in range(4)]

def gates():
    phase=mul(R,add(O,I))
    return dict(h=[[R,R],[R,neg(R)]],s=[[O,Z],[Z,I]],sdg=[[O,Z],[Z,neg(I)]],
        x=[[Z,O],[O,Z]],z=[[O,Z],[Z,neg(O)]],t=[[O,Z],[Z,phase]],tdg=[[O,Z],[Z,conj(phase)]])


def check_payload(data):
    require(data['schema_version']==1,'decoder schema')
    language=dict(width=1,fresh_ancillas=0,output_wires=[0],discarded_wires=[],alphabet=list(ALPHABET),
        inverses=dict(h='h',s='sdg',sdg='s',x='x',z='z',t='tdg',tdg='t'),connectivity='one wire',
        depth='one nonempty gate per layer; chronological serial word length',measurements=False,
        classical_postprocessing=False,free_gates=[],
        basis_order='reference first, radiation second; physical wire 0; reference wire 1',
        gate_count='word length',t_count='number of t or tdg gates',t_depth='t_count on one serial wire',
        success='squared Bell fidelity >= 1 - epsilon')
    require(data['language']==language,'fixed physical resource and output contract')
    depth=data['maximum_enumerated_depth'];require(type(depth) is int and depth==3,'declared full depth coverage')
    words=[list(w) for n in range(depth+1) for w in product(ALPHABET,repeat=n)]
    require(data['code_count']==len(words)==400,'bounded word cardinality')
    matrices=gates()
    for g,U in matrices.items():
        require(mm(adj(U),U)==eye(2),'lawful complete unitary gate')
        require(matrices[language['inverses'][g]]==adj(U),'explicit inverse alphabet')
    require(len(data['fixtures'])==3,'idle/H/S source coverage')
    bell=source(None)
    for fixture,g in zip(data['fixtures'],[None,'h','s'],strict=True):
        require(fixture['name']==('idle' if g is None else 'one_diary_'+g),'original source name')
        require(fixture['registers']==dict(n=1,m=1,k=0),'original source registers')
        schedule=[dict(emitted=0,gates=[] if g is None else [dict(name=g,wires=[0])])]
        require(fixture['schedule']==schedule,'original legal H/S source schedule')
        for key,value in dict(time=1,radiation=[0],interior=[],reference=[1],formation_environment=[]).items():
            require(fixture[key]==value,'original inaccessible reference/access convention')
        rho=source(g);require(read(fixture['source'],4)==rho,'actual signed source state')
        require(len(fixture['codes'])==len(words),'complete bounded-code coverage')
        fidelities=[];winning=[]
        for row,word in zip(fixture['codes'],words,strict=True):
            require(row['word']==word,'complete chronological words without pruning')
            require(row['depth']==row['gate_count']==len(word),'actual serial depth and gate count')
            nt=sum(x in ['t','tdg'] for x in word)
            require(row['t_count']==row['t_depth']==nt,'actual T count/depth currency')
            U=eye(2)
            for x in word:U=mm(matrices[x],U)
            require(read(row['matrix'],2)==U and mm(adj(U),U)==eye(2),'complete physical code denotation')
            V=lifted(U);out=mm(mm(V,rho),adj(V))
            require(read(row['output'],4)==out,'actual reference-preserving decoder output')
            fid=sm(total(out[i][j] for i in [0,3] for j in [0,3]),F(1,2))
            require(scalar(row['squared_bell_fidelity'])==fid and ge(fid,Z) and ge(O,fid),'exact squared Bell fidelity')
            exact=out==bell
            require(type(row['exact']) is bool and row['exact']==exact,'full coherent Bell success')
            require((fid==O)==exact,'pure Bell fidelity/equality return')
            if exact:winning.append(word)
            fidelities.append(fid)
        minimum=min(map(len,winning))
        require(fixture['minimum_exact_depth']==minimum==(0 if g is None else 1),'minimum coherent decoder depth')
        require(fixture['exact_witness'] in winning and len(fixture['exact_witness'])==minimum,'same-language successful witness')
        require(fixture['excluded_smaller']==[w for w in words if len(w)<minimum],'universal smaller-depth exclusion coverage')
        require(len(fixture['profile'])==depth+1,'all depth/tolerance profiles')
        for d,profile in enumerate(fixture['profile']):
            candidates=[fid for fid,w in zip(fidelities,words,strict=True) if len(w)<=d]
            best=candidates[0]
            for fid in candidates[1:]:
                if ge(fid,best):best=fid
            require(profile['depth']==d and scalar(profile['maximum_squared_bell_fidelity'])==best,'exhaustive optimal fidelity at depth')
            require(len(profile['epsilon_success'])==4,'tolerance coverage')
            for item,e in zip(profile['epsilon_success'],[F(0),F(1,4),F(1,2),F(3,4)],strict=True):
                threshold=(1-e,F(0),F(0),F(0))
                require(scalar(item['epsilon'])==(e,F(0),F(0),F(0)),'declared tolerance convention')
                require(type(item['success']) is bool and item['success']==ge(best,threshold),'actual tolerance-indexed success')
    return dict(fixtures=3,codes_per_fixture=400,physical_code_checks=1200,minimum_h_depth=1,
        minimum_s_depth=1,s_depth_zero_squared_fidelity='1/2')


def main():
    base=ROOT/'certificates/decoding/first_coherent'
    manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for n,h in manifest[group].items():require(hashlib.sha256((ROOT/n).read_bytes()).hexdigest()==h,'decoder provenance')
    print('PASS exact decoder source/field/coverage/resources/fidelity check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)

if __name__=='__main__':main()
