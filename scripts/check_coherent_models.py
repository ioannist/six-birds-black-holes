#!/usr/bin/env python3
"""Independent signed-density replay, physical channel and logical-null checks."""
import hashlib
import json
import sys
from itertools import combinations
from pathlib import Path
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'));sys.path.insert(0,str(ROOT/'scripts'))
from six_birds_bh.stabilizer import StabilizerState
from check_recovery_models import scalar,require,full_stabilizer_density,reduced


def read_matrix(rows,n,m):
    require(type(rows) is list and len(rows)==n and all(type(row) is list and len(row)==m for row in rows),'rectangular matrix dimensions')
    return sp.Matrix([[scalar(v) for v in row] for row in rows])


def expected_specs():
    def step(e,*gates):return dict(emitted=e,gates=[dict(name=g[0],wires=list(g[1:])) for g in gates])
    return [dict(name='idle_formation',n=2,m=1,k=1,primary=True,schedule=[step(0),step(1)]),
      dict(name='formation_cz',n=2,m=1,k=1,primary=True,schedule=[step(0,('h',0),('cx',1,0),('h',0)),step(1)]),
      dict(name='classical_copy',n=2,m=1,k=0,primary=True,schedule=[step(1,('cx',0,1)),step(0)]),
      dict(name='phase_budget_increases',n=3,m=1,k=0,primary=True,schedule=[step(2,('h',0),('cx',0,1)),step(0),step(1)]),
      dict(name='two_diary_scrambled',n=3,m=2,k=1,primary=True,
           schedule=[step(2,('h',0),('cx',0,2),('cx',1,2),('s',2)),step(0,('cx',1,0)),step(1)])]


def bell_target(dr):
    return sp.Matrix(dr*dr,dr*dr,lambda i,j:
        sp.Rational(1,dr) if i//dr==i%dr and j//dr==j%dr else 0)


def pauli_tensor(m,x,z):
    matrices=[sp.eye(2),sp.Matrix([[0,1],[1,0]]),sp.diag(1,-1),sp.Matrix([[0,-sp.I],[sp.I,0]])]
    P=sp.ones(1,1)
    for q in reversed(range(m)):P=sp.kronecker_product(P,matrices[((x>>q)&1)+2*((z>>q)&1)])
    return P


def check_cell(cell,full,conditioned,classical,n,m,k,radiation,interior):
    access=sorted(set(radiation)|set(interior));hole=[q for q in range(n) if q not in access]
    ref=list(range(n,n+m));ef=list(range(n+m,n+m+k));comp=hole+ef
    total=n+m+k;dr,da,dc=1<<m,1<<len(access),1<<len(comp)
    require(cell['interior']==list(interior) and cell['access']==access,'actual selected physical wires')
    require(cell['reference']==ref and cell['formation_environment']==ef and cell['inaccessible_physical']==hole,'separate Ref and whole E_F complement')
    RA=reduced(full,access+ref,total);RC=reduced(full,comp+ref,total)
    C=reduced(full,comp,total);A=reduced(full,access,total)
    require(read_matrix(cell['reference_access'],dr*da,dr*da)==RA,'actual source Ref/access matrix')
    require(read_matrix(cell['reference_complement'],dr*dc,dr*dc)==RC,'actual source Ref/hole/E_F matrix')
    require(read_matrix(cell['complement'],dc,dc)==C and read_matrix(cell['access_density'],da,da)==A,'actual marginal source matrices')
    require(reduced(full,ref,total)==sp.eye(dr)/dr,'original Bell reference remains uniform')
    alpha=sp.trace(A*A)
    require(alpha>0 and A*A==alpha*A and scalar(cell['flat_scalar'])==alpha,'derived actual flat source scalar')
    delta=RC-sp.kronecker_product(sp.eye(dr)/dr,C);success=delta==sp.zeros(dr*dc)
    require(type(cell['decoupled']) is bool and cell['decoupled']==success,'full-complement decoupling')
    require(scalar(cell['decoupling_gap'])==sp.trace(delta*delta.conjugate().T),'exact decoupling residual')
    RB=reduced(full,hole+ref,total);B=reduced(full,hole,total)
    wrong=RB==sp.kronecker_product(sp.eye(dr)/dr,B)
    require(type(cell['wrong_complement_decoupled']) is bool and cell['wrong_complement_decoupled']==wrong,'formation-environment ablation')
    if success:
        require('channel' in cell and 'no_recovery' not in cell,'success requires actual channel')
        proof=cell['channel'];require(proof['good_count']==dc and proof['completion_count']==da,'Kraus family coverage')
        require(len(proof['kraus'])==dc+da,'complete Kraus outcome list')
        ops=[read_matrix(K,dr,da) for K in proof['kraus']]
        require(sum((K.conjugate().T*K for K in ops),sp.zeros(da)).applyfunc(sp.simplify)==sp.eye(da),'physical trace-preserving Kraus completeness')
        def returned(rho):
            out=sp.zeros(dr*dr)
            for K in ops:
                for r in range(dr):
                    for s in range(dr):
                        block=rho[r*da:(r+1)*da,s*da:(s+1)*da]
                        out[r*dr:(r+1)*dr,s*dr:(s+1)*dr]+=K*block*K.conjugate().T
            return out.applyfunc(sp.simplify)
        target=bell_target(dr);out=returned(RA)
        require(out==target and read_matrix(proof['output'],dr*dr,dr*dr)==out,'actual full Bell recovery, including coherences')
        require(proof['uniform_formation_inputs']==1<<k,'formation input coverage')
        for f,rho in conditioned.items():
            require(returned(reduced(rho,access+ref,n+m))==target,'one channel must work for every formation label')
    else:
        require('no_recovery' in cell and 'channel' not in cell,'failure requires logical-null obstruction')
        proof=cell['no_recovery'];x,z=proof['pauli_x'],proof['pauli_z']
        require(type(x) is int and type(z) is int and 0<=x<dr and 0<=z<dr and (x or z),'nonzero legal logical Pauli')
        P=pauli_tensor(m,x,z)
        require(read_matrix(proof['input_operator'],dr,dr)==P and P!=sp.zeros(dr),'actual nonzero logical operator')
        response=sp.Matrix(da,da,lambda a,b:sp.simplify(dr*sum(P[r,s]*RA[r*da+a,s*da+b] for r in range(dr) for s in range(dr))))
        require(response==sp.zeros(da) and read_matrix(proof['encoded_zero'],da,da)==response,'actual encoded logical null direction')
    states={label:reduced(rho,access,n) for label,rho in classical.items()}
    splits=any(d!=e and a==b for ((d,f),a),((e,g),b) in combinations(states.items(),2))
    averages=[sum((states[d,f] for f in range(1<<k)),sp.zeros(da))/(1<<k) for d in range(dr)]
    classical_success=all(a*b==sp.zeros(da) for a,b in combinations(averages,2))
    require(classical_success==(not splits),'primary classical criteria agree')
    require(not success or classical_success,'coherent success must retain classical diary')
    return not splits,classical_success


def initial_sources(spec):
    n,m,k=spec['n'],spec['m'],spec['k'];total=n+m+k
    state=StabilizerState(total)
    for q in range(m):state.gate('h',q);state.gate('cx',q,n+q)
    for f in range(k):state.gate('h',m+f);state.gate('cx',m+f,n+m+f)
    conditioned={}
    for f in range(1<<k):
        row=StabilizerState(n+m)
        for q in range(m):row.gate('h',q);row.gate('cx',q,n+q)
        for q in range(k):
            if (f>>q)&1:row.gate('x',m+q)
        conditioned[f]=row
    classical={}
    for d in range(1<<m):
        for f in range(1<<k):
            row=StabilizerState(n)
            for q in range(m):
                if (d>>q)&1:row.gate('x',q)
            for q in range(k):
                if (f>>q)&1:row.gate('x',m+q)
            classical[d,f]=row
    return state,conditioned,classical


def check_fixture(data,spec):
    require(data['spec']==spec,'frozen coherent source specification')
    n,m,k=spec['n'],spec['m'],spec['k'];state,conditioned,classical=initial_sources(spec)
    require(len(data['clocks'])==n+1,'complete bounded clock')
    active=list(range(n));radiation=[]
    for t,row in enumerate(data['clocks']):
        require(row['time']==t and row['active']==active and row['radiation']==radiation,'source clock/active register binding')
        subsets=[I for size in range(len(active)+1) for I in combinations(active,size)]
        require(len(row['cuts'])==len(subsets),'all coherent interior subsets')
        full=full_stabilizer_density(state)
        qs={f:full_stabilizer_density(s) for f,s in conditioned.items()}
        cs={l:full_stabilizer_density(s) for l,s in classical.items()}
        flags=[check_cell(c,full,qs,cs,n,m,k,radiation,I) for c,I in zip(row['cuts'],subsets,strict=True)]
        minimum=min(len(c['interior']) for c in row['cuts'] if c['decoupled'])
        claim=row['coherent_budget'];require(claim['minimum']==minimum,'coherent budget minimum')
        require(any(c['interior']==claim['witness'] and len(c['interior'])==minimum and c['decoupled'] for c in row['cuts']),'successful minimum channel witness')
        require(claim['excluded']==[c['interior'] for c in row['cuts'] if len(c['interior'])<minimum],'all smaller coherent subsets excluded')
        for index,name in enumerate(('descriptive','operational')):
            b=min(len(I) for I,flag in zip(subsets,flags,strict=True) if flag[index])
            c=row['classical_budgets'][name];require(c['minimum']==b,'matching original classical minimum')
            require(any(list(I)==c['witness'] and len(I)==b and flag[index] for I,flag in zip(subsets,flags,strict=True)),'actual classical subset witness')
            require(c['excluded']==[list(I) for I in subsets if len(I)<b],'all smaller classical exclusions')
        for a in row['cuts']:
            for b in row['cuts']:
                if set(a['interior'])<=set(b['interior']):require(not a['decoupled'] or b['decoupled'],'fixed-clock coherent access upward closure')
        if t==0:require(minimum==m,'actual coherent initial value')
        if t==n:break
        step=spec['schedule'][t]
        for gate in step['gates']:
            require(set(gate['wires'])<=set(active),'gate touches emitted/reference/environment wire')
            for s in [state]+list(conditioned.values())+list(classical.values()):s.gate(gate['name'],*gate['wires'])
        emitted=step['emitted'];require(emitted in active,'legal unique physical emission')
        active.remove(emitted);radiation.append(emitted)
    expected={name:next(t['time'] for t in data['clocks'] if t['classical_budgets'][name]['minimum']==0) for name in ('descriptive','operational')}
    expected['coherent']=next(t['time'] for t in data['clocks'] if t['coherent_budget']['minimum']==0)
    require(data['collapse_times']==expected,'three distinct criterion-specific collapse fields')
    require(expected['descriptive']<=expected['operational']<=expected['coherent'],'actual collapse ordering on fixed instances')
    require(all(t['coherent_budget']['minimum']==0 for t in data['clocks'][expected['coherent']:]),'radiation-only coherent persistence')


def check_payload(data):
    require(data['schema_version']==1,'coherent schema')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'coherent fixture coverage')
    for row,spec in zip(data['fixtures'],specs,strict=True):check_fixture(row,spec)
    return dict(fixtures=len(specs),subset_cells=sum(len(t['cuts']) for f in data['fixtures'] for t in f['clocks']))


def main():
    base=ROOT/'certificates/coherent_v1';manifest=json.loads((base/'manifest.json').read_text())
    for key in ('sources','artifacts'):
        for name,digest in manifest[key].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {key}: {name}')
    print('PASS exact coherent source/channel/null/minimum check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)


if __name__=='__main__':main()
