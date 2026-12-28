#!/usr/bin/env python3
"""Independent signed-source, total-channel and diagonal kernel-Gram verification."""
import hashlib,json,sys
from itertools import combinations
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from check_adequacy_models import (choi_response,coordinates,positive_definite,expected_specs,
    initial_sources,pauli_tensor,read_matrix,scalar,require,full_stabilizer_density,reduced)


def residual(L,C):
    null=L.nullspace()
    if not null:return sp.zeros(C.rows)
    H=sp.Matrix.hstack(*null)
    return (H*(H.T*C*H).inv()*H.T).applyfunc(sp.simplify)


def check_fixture(data,spec):
    require(data['spec']==spec,'fixed original classical physical source')
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;r=d-1;g=d*d-1
    labels=[(0,z) for z in range(1,d)];all_labels=[(x,z) for x in range(d) for z in range(d) if x or z]
    basis=[pauli_tensor(m,*p)/sp.sqrt(d) for p in labels]
    all_basis=[pauli_tensor(m,*p)/sp.sqrt(d) for p in all_labels]
    require(data['logical_labels']==[list(p) for p in labels],'actual complete diagonal logical family')
    require(data['target_labels']==[list(p) for p in all_labels],'unchanged full logical target coordinates')
    D=sp.Matrix(g,r,lambda i,j:int(all_labels[i]==labels[j]))
    require(read_matrix(data['target_embedding'],g,r)==D,'diagonal target embedding, not coherent target deletion')
    tau=sp.diag(*[sp.Rational(i+1,d*(d+1)//2) for i in range(d)])
    require(read_matrix(data['logical_base'],d,d)==tau and len(set(tau.diagonal()))==d,'nondegenerate diagonal base')
    epsilon=scalar(data['path_epsilon']);require(epsilon==tau[0,0]*sp.sqrt(d)/2,'physical diagonal path scale')
    for H in basis:
        require(H==sp.diag(*H.diagonal()) and sp.trace(H)==0,'actual traceless diagonal direction')
        for sign in [-1,1]:require(positive_definite(tau+sign*epsilon*H),'two-sided positive diagonal density path')
    state,_,classical=initial_sources(spec);active=list(range(n));radiation=[]
    require(len(data['clocks'])==n+1,'complete original clock coverage')
    counts=dict(cells=0,decoders=0,nulls=0,classical_only=0,nonzero_completions=0)
    for t,row in enumerate(data['clocks']):
        require(row['time']==t,'clock binding')
        full=full_stabilizer_density(state);ref=list(range(n,n+m));total=n+m+k
        choi=reduced(full,list(range(n))+ref,total)
        physical=[choi_response(choi,H) for H in basis]
        all_physical=[choi_response(choi,H) for H in all_basis]
        require(len(row['physical_directions'])==r,'complete physical diagonal image')
        for raw,H in zip(row['physical_directions'],physical,strict=True):
            require(read_matrix(raw,1<<n,1<<n)==H,'actual original physical diagonal direction')
        C=sp.Matrix(r,r,lambda i,j:sp.trace(physical[i]*physical[j]))
        all_C=sp.Matrix(g,g,lambda i,j:sp.trace(all_physical[i]*all_physical[j]))
        require(read_matrix(row['audit_gram'],r,r)==C and positive_definite(C),'inherited physical HS Gram')
        require(read_matrix(row['physical_base'],1<<n,1<<n)==choi_response(choi,tau),'actual encoded diagonal base')
        subsets=[list(I) for size in range(len(active)+1) for I in combinations(active,size)]
        require(len(row['cuts'])==len(subsets),'complete legal interior subset coverage')
        classical_full={p:full_stabilizer_density(s) for p,s in classical.items()}
        for cell,interior in zip(row['cuts'],subsets,strict=True):
            counts['cells']+=1;access=sorted(set(radiation)|set(interior));a=1<<len(access)
            require(cell['interior']==interior and cell['access']==access,'actual physical selected cut')
            ra=reduced(full,access+ref,total)
            observed=[choi_response(ra,H) for H in basis]
            L=sp.Matrix.hstack(*[coordinates(H) for H in observed])
            Xi=residual(L,C)
            require(read_matrix(cell['observation'],a*a,r)==L and cell['rank']==L.rank(),'actual diagonal partial-trace probe')
            require(read_matrix(cell['diagonal_residual'],r,r)==Xi,'independent diagonal kernel-Gram residual')
            require(read_matrix(cell['target_residual'],g,g)==D*Xi*D.T,'return to full actual logical target coordinates')
            require(type(cell['adequate']) is bool and cell['adequate']==(Xi==sp.zeros(r)),'actual linear adequacy')
            all_L=sp.Matrix.hstack(*[coordinates(choi_response(ra,H)) for H in all_basis])
            all_Xi=residual(all_L,all_C)
            require(read_matrix(cell['coherent_residual'],g,g)==all_Xi,'separate unreduced coherent target residual')
            require(read_matrix(cell['selected_base'],a,a)==choi_response(ra,tau),'same selected base point')
            densities={p:reduced(P,access,n) for p,P in classical_full.items()}
            averages=[sum((densities[q,f] for f in range(1<<k)),sp.zeros(a))/(1<<k) for q in range(d)]
            operational=all(averages[i]*averages[j]==sp.zeros(a) for i in range(d) for j in range(i+1,d))
            require(type(cell['operational']) is bool and cell['operational']==operational,'actual formation-averaged class orthogonality')
            require(operational==cell['adequate'],'finite primary diagonal linear/operational comparison')
            if operational:
                counts['decoders']+=1
                if all_Xi!=sp.zeros(g):counts['classical_only']+=1
                require('decoder' in cell and 'null_obstruction' not in cell,'success needs a physical channel')
                proof=cell['decoder'];require(proof['fallback']==0,'declared total fallback output')
                require(len(proof['effects'])==d,'complete diary outcomes')
                effects=[read_matrix(E,a,a) for E in proof['effects']]
                failure=read_matrix(proof['failure'],a,a);effects.append(failure)
                for E in effects:require(E==E.conjugate().T and E*E==E,'positive projective effects')
                require(sum(effects,sp.zeros(a))==sp.eye(a),'complete measurement including none')
                if failure!=sp.zeros(a):counts['nonzero_completions']+=1
                require(len(proof['kraus'])==(d+1)*a,'all outcomes and source basis Kraus operators')
                ops=[read_matrix(K,d,a) for K in proof['kraus']]
                for index,K in enumerate(ops):
                    outcome,b=divmod(index,a);target=outcome if outcome<d else 0
                    expected=sp.Matrix(d,a,lambda i,j:effects[outcome][b,j] if i==target else 0)
                    require(K==expected,'actual total measure/prepare operator, no postselection')
                require(sum((K.conjugate().T*K for K in ops),sp.zeros(a))==sp.eye(a),'CPTP completeness off the reached support')
                dual=[sum((K.conjugate().T*P*K for K in ops),sp.zeros(a)) for P in all_basis]
                M=sp.Matrix.vstack(*[coordinates(P).T for P in dual])
                require(read_matrix(proof['linear_map'],g,a*a)==M,'actual Kraus-induced real HS linear decoder')
                require((M*L).applyfunc(sp.simplify)==D and read_matrix(proof['factor_return'],g,r)==D,'proved physical diagonal factor on every direction')
                require(len(proof['uniform_outputs'])==d*(1<<k) and len(proof['none_probabilities'])==d*(1<<k),'complete unknown-formation decoder coverage')
                for claimed,none,(q,f) in zip(proof['uniform_outputs'],proof['none_probabilities'],sorted(densities),strict=True):
                    require(claimed['diary']==q and claimed['formation']==f,'original conditioned label coverage')
                    rho=densities[q,f]
                    returned=sum((K*rho*K.conjugate().T for K in ops),sp.zeros(d)).applyfunc(sp.simplify)
                    expected=sp.diag(*[int(i==q) for i in range(d)])
                    require(returned==expected and read_matrix(claimed['output'],d,d)==returned,'one actual channel returns every original diagonal input')
                    require(scalar(none)==sp.trace(failure*rho)==0,'unused outcome zero derived on the original source')
            else:
                counts['nulls']+=1
                require('null_obstruction' in cell and 'decoder' not in cell,'failure needs a nonzero lost diagonal operator')
                proof=cell['null_obstruction'];v=read_matrix(proof['coordinates'],r,1)
                H=sum((v[j]*basis[j] for j in range(r)),sp.zeros(d))
                require(v!=sp.zeros(r,1) and L*v==sp.zeros(a*a,1),'nonzero diagonal kernel witness')
                require(read_matrix(proof['logical'],d,d)==H and H!=sp.zeros(d),'actual nonzero diagonal operator')
                require(choi_response(ra,H)==sp.zeros(a) and read_matrix(proof['selected'],a,a)==sp.zeros(a),'original selected response really vanishes')
        if t<n:
            step=spec['schedule'][t]
            for gate in step['gates']:
                state.gate(gate['name'],*gate['wires'])
                for s in classical.values():s.gate(gate['name'],*gate['wires'])
            q=step['emitted'];active.remove(q);radiation.append(q)
    return counts


def check_converse(c):
    require(c['name']=='uniform_I_I_I_X' and c['scope']=='General CPTP control, outside the primary Clifford source.','general biased bit-flip source boundary')
    I=sp.eye(2);X=sp.Matrix([[0,1],[1,0]]);Z=sp.diag(1,-1)/sp.sqrt(2)
    require(len(c['kraus'])==4,'all physical biased bit-flip branches')
    ops=[read_matrix(K,2,2) for K in c['kraus']]
    require(ops==[I/2,I/2,I/2,X/2] and sum((K.conjugate().T*K for K in ops),sp.zeros(2))==I,'complete biased bit-flip CPTP channel')
    apply=lambda H:sum((K*H*K.conjugate().T for K in ops),sp.zeros(2))
    states=[sp.diag(sp.Rational(3,4),sp.Rational(1,4)),sp.diag(sp.Rational(1,4),sp.Rational(3,4))]
    require(len(c['classical_states'])==2,'both classical inputs')
    for q in range(2):
        require(read_matrix(c['classical_states'][q],2,2)==states[q]==apply(I[:,q]*I[:,q].T),'actual full-support classical output')
    require(read_matrix(c['logical_direction'],2,2)==Z and read_matrix(c['response'],2,2)==apply(Z)==Z/2,'actual diagonal physical response')
    require(scalar(c['linear_scale'])==sp.Rational(1,2) and scalar(c['linear_inverse'])==2,'injective diagonal response')
    require(read_matrix(c['linear_residual'],1,1)==sp.zeros(1),'zero actual diagonal linear residual')
    inverse=sp.diag(sp.Rational(3,2),-sp.Rational(1,2))
    require(read_matrix(c['forced_inverse_basis_zero'],2,2)==inverse and inverse[1,1]<0,'a returning positive map would be negative on a basis state')
    require(sp.Rational(3,2)*states[0]-sp.Rational(1,2)*states[1]==I[:,0]*I[:,0].T,'forced inverse relation')
    require(c['operational_recovery'] is False,'linear residual is separate from measurement recovery')


def check_payload(data):
    require(data['schema_version']==1,'classical physical adequacy schema')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'complete fixed source coverage')
    totals=dict(fixtures=len(specs),cells=0,decoders=0,nulls=0,classical_only=0,nonzero_completions=0)
    for fixture,spec in zip(data['fixtures'],specs,strict=True):
        for k,v in check_fixture(fixture,spec).items():totals[k]+=v
    check_converse(data['converse'])
    return totals


def main():
    base=ROOT/'certificates/classical_adequacy_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for n,h in manifest[group].items():require(hashlib.sha256((ROOT/n).read_bytes()).hexdigest()==h,'classical physical provenance')
    print('PASS exact classical physical/diagonal/total-channel/kernel check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
