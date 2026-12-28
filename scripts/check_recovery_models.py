#!/usr/bin/env python3
"""Independent source reconstruction and exact recovery/minimum verification."""
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.stabilizer import StabilizerState


def require(test,message):
    if not test:raise ValueError(message)


def scalar(parts):
    require(type(parts) is list and len(parts)==4,'four exact scalar coefficients')
    values=[]
    for text in parts:
        require(type(text) is str,'rational coefficient text')
        q=Fraction(text);require(str(q)==text,'canonical rational coefficient')
        values.append(sp.Rational(q.numerator,q.denominator))
    return values[0]+values[1]*sp.sqrt(2)+sp.I*values[2]+sp.I*values[3]*sp.sqrt(2)


def matrix(rows,size):
    require(type(rows) is list and len(rows)==size and all(len(row)==size for row in rows),'matrix dimensions')
    return sp.Matrix([[scalar(v) for v in row] for row in rows])


def full_stabilizer_density(state):
    size=1<<state.n;rho=sp.zeros(size)
    for p in state.group():
        for j in range(size):rho[j^p.x,j]+=sp.I**p.phase*(-1)**((p.z&j).bit_count())
    return rho/size


def reduced(rho,wires,n):
    rest=[q for q in range(n) if q not in wires]
    def embed(a,b):
        return sum(((a>>j)&1)<<q for j,q in enumerate(wires))+sum(((b>>j)&1)<<q for j,q in enumerate(rest))
    return sp.Matrix(1<<len(wires),1<<len(wires),lambda i,j:
        sp.simplify(sum(rho[embed(i,b),embed(j,b)] for b in range(1<<len(rest)))))


def expected_specs():
    def step(e,*gates):return dict(emitted=e,gates=[dict(name=g[0],wires=list(g[1:])) for g in gates])
    return [dict(name='idle_formation',n=2,m=1,k=1,primary=True,schedule=[step(0),step(1)]),
      dict(name='formation_masked_copy',n=2,m=1,k=1,primary=True,schedule=[step(1,('cx',0,1)),step(0)]),
      dict(name='one_diary_scrambled',n=3,m=1,k=1,primary=True,schedule=[step(2,('h',0),('cx',0,2),('cx',1,0),('s',2)),step(1,('h',0)),step(0)]),
      dict(name='two_diary_scrambled',n=3,m=2,k=1,primary=True,schedule=[step(2,('h',0),('cx',0,2),('cx',1,2),('s',2)),step(0,('cx',1,0)),step(1)]),
      dict(name='phase_budget_increases',n=3,m=1,k=0,primary=True,schedule=[step(2,('h',0),('cx',0,1)),step(0),step(1)]),
      dict(name='interior_budget_increases',n=3,m=1,k=1,primary=True,schedule=[step(2,('cx',1,0)),step(0),step(1)]),
      dict(name='controlled_h_nonorthogonal',n=2,m=1,k=0,primary=False,schedule=[step(1,('ch',0,1)),step(0)])]


def check_cell(cell,source,radiation,interior,n,m,k,primary):
    access=sorted(set(radiation)|set(interior));size=1<<len(access)
    require(cell['interior']==list(interior) and cell['access']==access,'actual legal access set')
    conditioned={}
    labels=list(source)
    require(len(cell['conditioned'])==len(labels),'conditioned catalog coverage')
    for (d,f),row in zip(labels,cell['conditioned'],strict=True):
        require((row['diary'],row['formation'])==(d,f),'catalog label binding')
        rho=reduced(source[d,f],access,n)
        require(matrix(row['density'],size)==rho,'original source-to-cut density')
        conditioned[d,f]=rho
    dichotomy=all(A==B or A*B==sp.zeros(size) for (x,A),(y,B) in combinations(conditioned.items(),2))
    require(type(cell['equal_or_orthogonal']) is bool and cell['equal_or_orthogonal']==dichotomy,'equal-or-orthogonal criterion')
    if primary:require(dichotomy,'primary stabilizer theorem failed')
    splits=[[list(x),list(y)] for x,y in combinations(labels,2) if x[0]!=y[0] and conditioned[x]==conditioned[y]]
    require(cell['split_pair']==(splits[0] if splits else None) and cell['split_pair_count']==len(splits),'actual diary-sensitive split pairs')
    require(type(cell['descriptive_success']) is bool and cell['descriptive_success']==(not splits),'descriptive factor on reached densities')
    if not splits:
        require('descriptive_factor' in cell,'missing reached-image factor table')
        table=cell['descriptive_factor'];representatives=[]
        for row in table:
            label=tuple(row['representative'])
            require(label in conditioned,'factor representative is reached')
            require(row['diary']==label[0],'factor readout on representative')
            require(not any(conditioned[label]==conditioned[x] for x in representatives),'factor image has duplicate state')
            representatives.append(label)
        for label,rho in conditioned.items():
            matches=[row for row in table if rho==conditioned[tuple(row['representative'])]]
            require(len(matches)==1 and matches[0]['diary']==label[0],'factor table covers every formation input')
    else:require('descriptive_factor' not in cell,'split fiber carries a purported factor')
    averages=[sum((conditioned[d,f] for f in range(1<<k)),sp.zeros(size))/(1<<k) for d in range(1<<m)]
    require(len(cell['averaged'])==1<<m and all(matrix(a,size)==b for a,b in zip(cell['averaged'],averages,strict=True)),'uniform formation average')
    overlaps=[]
    for d,e in combinations(range(1<<m),2):
        v=sp.simplify(sp.trace(averages[d]*averages[e]))
        if v!=0:overlaps.append((d,e,v))
    require(len(cell['class_overlaps'])==len(overlaps),'orthogonal class witness coverage')
    for claimed,(d,e,v) in zip(cell['class_overlaps'],overlaps,strict=True):
        require(claimed['diaries']==[d,e] and scalar(claimed['trace_overlap'])==v,'actual averaged-state overlap')
    operational=not overlaps
    require(type(cell['operational_success']) is bool and cell['operational_success']==operational,'orthogonal-support recovery criterion')
    if primary:require(cell['descriptive_success']==operational,'primary descriptive/operational equality')
    if operational:
        require('measurement' in cell,'missing uniform physical witness')
        proof=cell['measurement'];require(len(proof['effects'])==1<<m,'measurement outcome coverage')
        effects=[matrix(E,size) for E in proof['effects']];failure=matrix(proof['failure'],size)
        require(sum(effects,sp.zeros(size))+failure==sp.eye(size),'measurement completeness')
        for E in effects+[failure]:
            require(E==E.conjugate().T and E.conjugate().T*E==E,'positive projective effect certificate')
        for (d,f),rho in conditioned.items():
            require(all(sp.simplify(sp.trace(E*rho))==int(e==d) for e,E in enumerate(effects)),'one instrument must work on every formation input')
            require(sp.simplify(sp.trace(failure*rho))==0,'zero failure probability on catalog')
    else:require('measurement' not in cell,'failed cell carries a purported recovery witness')


def check_fixture(data,spec):
    require(data['spec']==spec,'frozen source specification')
    n,m,k=spec['n'],spec['m'],spec['k'];primary=spec['primary']
    states={};full={}
    for d in range(1<<m):
        for f in range(1<<k):
            s=StabilizerState(n)
            for q in range(m):
                if (d>>q)&1:s.gate('x',q)
            for q in range(k):
                if (f>>q)&1:s.gate('x',m+q)
            states[d,f]=s;full[d,f]=full_stabilizer_density(s)
    active=list(range(n));radiation=[]
    require(len(data['clocks'])==n+1,'all clocks including absorption')
    for t,row in enumerate(data['clocks']):
        require(row['time']==t and row['active']==active and row['radiation']==radiation,'clock/register binding')
        subsets=[s for size in range(len(active)+1) for s in combinations(active,size)]
        require(len(row['cuts'])==len(subsets),'exhaustive subset coverage')
        for cell,interior in zip(row['cuts'],subsets,strict=True):
            check_cell(cell,full,radiation,interior,n,m,k,primary)
        for name in ('descriptive','operational'):
            minimum=min(len(c['interior']) for c in row['cuts'] if c[name+'_success'])
            claim=row['budgets'][name]
            require(claim['minimum']==minimum,'budget minimum')
            require(any(c['interior']==claim['witness'] and len(c['interior'])==minimum and c[name+'_success'] for c in row['cuts']),'minimum has a successful subset')
            require(claim['excluded']==[c['interior'] for c in row['cuts'] if len(c['interior'])<minimum],'all smaller subsets excluded')
        beta=[min(c['split_pair_count'] for c in row['cuts'] if len(c['interior'])==size) for size in range(len(active)+1)]
        require(row['beta']==beta,'minimum split-pair ledger by subset size')
        for small in row['cuts']:
            for large in row['cuts']:
                if set(small['interior'])<=set(large['interior']):
                    for kind in ('descriptive','operational'):
                        require(not small[kind+'_success'] or large[kind+'_success'],'existential access upward closure')
        if t==0:require(row['budgets']['descriptive']['minimum']==row['budgets']['operational']['minimum']==m,'actual initial diary budget')
        if t==n:break
        step=spec['schedule'][t]
        for gate in step['gates']:
            require(set(gate['wires'])<=set(active),'illegal radiation/environment gate')
            if gate['name']=='ch':
                require(n==2 and gate['wires']==[0,1],'held-out controlled-H convention')
                U=sp.eye(4);U[1,1]=U[1,3]=U[3,1]=1/sp.sqrt(2);U[3,3]=-1/sp.sqrt(2)
                require((U.conjugate().T*U).applyfunc(sp.simplify)==sp.eye(4),'actual unitary control')
                full={label:(U*rho*U.conjugate().T).applyfunc(sp.simplify) for label,rho in full.items()}
            else:
                for label,s in states.items():s.gate(gate['name'],*gate['wires']);full[label]=full_stabilizer_density(s)
        emitted=step['emitted'];require(emitted in active,'illegal repeated emission')
        active.remove(emitted);radiation.append(emitted)
    for kind in ('descriptive','operational'):
        collapse=next(c['time'] for c in data['clocks'] if c['budgets'][kind]['minimum']==0)
        require(data['collapse_times'][kind]==collapse,'criterion-specific collapse time')
        require(all(c['budgets'][kind]['minimum']==0 for c in data['clocks'][collapse:]),'radiation-only recovery persistence')


def check_payload(data):
    require(data['schema_version']==1,'recovery schema')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'fixture coverage')
    for fixture,spec in zip(data['fixtures'],specs,strict=True):check_fixture(fixture,spec)
    return dict(fixtures=len(specs),subset_cells=sum(len(c['cuts']) for f in data['fixtures'] for c in f['clocks']))


def main():
    base=ROOT/'certificates/recovery_v1';manifest=json.loads((base/'manifest.json').read_text())
    for key in ('sources','artifacts'):
        for name,digest in manifest[key].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {key}: {name}')
    result=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS exact source/measurement/recovery-budget check:',json.dumps(result,sort_keys=True),flush=True)


if __name__=='__main__':main()
