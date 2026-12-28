#!/usr/bin/env python3
"""Independent signed-source, original formation sum and pair/collision check."""
import hashlib,json,sys
from itertools import combinations
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'));sys.path.insert(0,str(ROOT/'scripts'))
from six_birds_bh.stabilizer import StabilizerState
from check_adequacy_models import expected_specs,read_matrix,require,coordinates,positive_definite
from check_recovery_models import full_stabilizer_density,reduced,scalar


def original_sources(spec):
    n,m,k=spec['n'],spec['m'],spec['k'];purified=[];conditioned={}
    for d in range(1<<m):
        s=StabilizerState(n+k)
        for q in range(m):
            if d>>q&1:s.gate('x',q)
        for f in range(k):s.gate('h',m+f);s.gate('cx',m+f,n+f)
        purified.append(s)
        for f in range(1<<k):
            row=StabilizerState(n)
            for q in range(m+k):
                if (d|(f<<m))>>q&1:row.gate('x',q)
            conditioned[d,f]=row
    return purified,conditioned


def check_fixture(data,spec):
    require(data['spec']==spec,'fixed original classical source')
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;r=d-1;total=n+k
    expected=[g for f in range(k) for g in [dict(name='h',wires=[m+f]),dict(name='cx',wires=[m+f,n+f])]]
    require(data['common_preparation']==expected,'one fixed formation-only common word, independent of diary')
    require(data['basis_inputs']==list(range(d)),'every original diary basis input')
    sources,conditioned=original_sources(spec);active=list(range(n));radiation=[]
    weights=[[sp.Integer(1 if (z&q).bit_count()%2==0 else -1)/sp.sqrt(d) for q in range(d)] for z in range(1,d)]
    counts=dict(cells=0,pairs=0,equal_pairs=0,orthogonal_pairs=0,success=0,collisions=0,cross_formation_collisions=0)
    require(len(data['clocks'])==n+1,'all original bounded clocks')
    for t,row in enumerate(data['clocks']):
        require(row['time']==t and row['active']==active and row['radiation']==radiation,'actual source clock and emitted wires')
        full=[full_stabilizer_density(s) for s in sources]
        cond={p:full_stabilizer_density(s) for p,s in conditioned.items()}
        physical=[sum((cond[q,f] for f in range(1<<k)),sp.zeros(1<<n))/(1<<k) for q in range(d)]
        require(len(row['purified_densities'])==d and len(row['physical_averages'])==d,'all diary preparations')
        for q in range(d):
            require(read_matrix(row['purified_densities'][q],1<<total,1<<total)==full[q],'actual common-word full purified source')
            require(reduced(full[q],list(range(n)),total)==physical[q] and read_matrix(row['physical_averages'][q],1<<n,1<<n)==physical[q],
                    'actual formation trace equals original uniform conditioned sum')
        directions=[sum((w[q]*physical[q] for q in range(d)),sp.zeros(1<<n)) for w in weights]
        C=sp.Matrix(r,r,lambda i,j:sp.trace(directions[i]*directions[j]))
        require(read_matrix(row['audit_gram'],r,r)==C and positive_definite(C),'actual diagonal physical HS Gram')
        subsets=[list(I) for size in range(len(active)+1) for I in combinations(active,size)]
        require(len(row['cuts'])==len(subsets),'complete legal interior coverage')
        for cell,interior in zip(row['cuts'],subsets,strict=True):
            counts['cells']+=1;access=sorted(set(radiation)|set(interior));a=1<<len(access)
            ef=list(range(n,n+k));comp=[q for q in range(n) if q not in access]+ef
            require(cell['interior']==interior and cell['access']==access,'actual selected source')
            require(cell['reference']==[] and cell['formation_environment']==ef and cell['complement']==comp,'classical source with whole inaccessible E_F')
            conditioned_access={p:reduced(P,access,n) for p,P in cond.items()}
            averages=[sum((conditioned_access[q,f] for f in range(1<<k)),sp.zeros(a))/(1<<k) for q in range(d)]
            require(len(cell['averages'])==d,'all actual diary averages')
            for q in range(d):
                require(read_matrix(cell['averages'][q],a,a)==averages[q]==reduced(full[q],access,total),'original mixture and purification return on actual cut')
            pairs=list(combinations(range(d),2));require(len(cell['pairs'])==len(pairs),'complete diary-pair coverage')
            collisions=[]
            for proof,(q,p) in zip(cell['pairs'],pairs,strict=True):
                counts['pairs']+=1
                eq=averages[q]==averages[p];orth=averages[q]*averages[p]==sp.zeros(a)
                require(type(proof['left']) is int and type(proof['right']) is int and proof['left']==q and proof['right']==p,'original pair labels')
                require(type(proof['equal']) is bool and proof['equal']==eq and type(proof['orthogonal']) is bool and proof['orthogonal']==orth,'actual averaged pair classification')
                require(eq!=orth,'normalized primary averages are exactly equal or orthogonal')
                require(scalar(proof['overlap'])==sp.trace(averages[q]*averages[p]),'actual pair overlap')
                counts['equal_pairs' if eq else 'orthogonal_pairs']+=1
                if eq:collisions.append((q,p))
            observed=[sum((w[q]*averages[q] for q in range(d)),sp.zeros(a)) for w in weights]
            L=sp.Matrix.hstack(*[coordinates(P) for P in observed]);null=L.nullspace()
            if null:
                H=sp.Matrix.hstack(*null);Xi=(H*(H.T*C*H).inv()*H.T).applyfunc(sp.simplify)
            else:Xi=sp.zeros(r)
            require(read_matrix(cell['diagonal_response'],a*a,r)==L and type(cell['rank']) is int and cell['rank']==L.rank(),'original diagonal physical partial-trace response')
            require(read_matrix(cell['diagonal_residual'],r,r)==Xi,'independent kernel-Gram diagonal Xi')
            success=not collisions
            require(type(cell['success']) is bool and cell['success']==success==(Xi==sp.zeros(r)),'primary classical physical converse')
            if success:
                counts['success']+=1;require('collision' not in cell,'success excludes diary collisions')
                require(all(A*B==sp.zeros(a) for A,B in combinations(averages,2)),'physical measurement orthogonality criterion')
            else:
                counts['collisions']+=1;p=cell['collision'];q,e=p['left'],p['right'];f,g=p['left_formation'],p['right_formation']
                require((q,e) in collisions and type(f) is int and type(g) is int and 0<=f<1<<k and 0<=g<1<<k,'actual distinct-diary and legal formation witness')
                if f!=g:counts['cross_formation_collisions']+=1
                logical=sp.diag(*[int(i==q)-int(i==e) for i in range(d)])
                require(read_matrix(p['logical_difference'],d,d)==logical and logical!=sp.zeros(d) and sp.trace(logical)==0,'genuine nonzero diagonal logical difference')
                require(read_matrix(p['selected_difference'],a,a)==averages[q]-averages[e]==sp.zeros(a),'actual lost averaged logical difference')
                require(read_matrix(p['conditioned_density'],a,a)==conditioned_access[q,f]==conditioned_access[e,g],'original conditioned split pair, not only a formal average collision')
        if t<n:
            step=spec['schedule'][t]
            for gate in step['gates']:
                require(set(gate['wires'])<=set(active),'physical-only legal gates, E_F inaccessible')
                for s in sources+list(conditioned.values()):s.gate(gate['name'],*gate['wires'])
            require(step['emitted'] in active,'legal emission')
            active.remove(step['emitted']);radiation.append(step['emitted'])
    return counts


def check_control(c):
    require(c['scope']=='General uniform I,I,I,X CPTP control; outside the primary common Clifford source.','general CPTP source boundary')
    require(c['conditioned_bits']==[[0,0,0,1],[1,1,1,0]],'all uniform CPTP branch outputs')
    states=[sp.diag(sp.Rational(3,4),sp.Rational(1,4)),sp.diag(sp.Rational(1,4),sp.Rational(3,4))]
    require(len(c['averages'])==2,'two classical outputs')
    for q in range(2):require(read_matrix(c['averages'][q],2,2)==states[q],'actual uniform branch average')
    require(c['equal'] is False and c['orthogonal'] is False and scalar(c['overlap'])==sp.trace(states[0]*states[1])==sp.Rational(3,8),'overlapping unequal averages of equal-or-orthogonal conditioned states')
    require(c['diagonal_injective'] is True and c['operational'] is False,'diagonal injection does not supply generic recovery')
    require(states[0]-states[1]==sp.diag(sp.Rational(1,2),-sp.Rational(1,2)),'actual nonzero diagonal response')


def check_payload(data):
    require(data['schema_version']==1,'classical converse schema')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'complete original primary sources')
    check_control(data['mixture_control'])
    totals=dict(fixtures=len(specs),cells=0,pairs=0,equal_pairs=0,orthogonal_pairs=0,success=0,collisions=0,cross_formation_collisions=0)
    for data,spec in zip(data['fixtures'],specs,strict=True):
        for key,value in check_fixture(data,spec).items():totals[key]+=value
    return totals


def main():
    base=ROOT/'certificates/classical_converse_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for name,digest in manifest[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'classical converse provenance')
    data=json.loads((base/'models.json').read_text())
    print('PASS signed original common-word/formation-average/pair/converse check:',json.dumps(check_payload(data),sort_keys=True),flush=True)
if __name__=='__main__':main()
