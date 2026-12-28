"""Original physical diagonal diary family, total decoding and HS residuals."""
from itertools import combinations
import json
from pathlib import Path
import sympy as sp
from .adequacy import physical_unitary, reduce_operator, hs_coordinates
from .coherent import specs, logical_pauli
from .recovery import run_fixture, matrix, scalar

ROOT=Path(__file__).resolve().parents[2]


def read_scalar(v):
    a,b,c,d=map(sp.Rational,v)
    return a+b*sp.sqrt(2)+sp.I*(c+d*sp.sqrt(2))


def read_matrix(rows):return sp.Matrix([[read_scalar(v) for v in row] for row in rows])


def build_fixture(spec,prior):
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;g=d*d-1;r=d-1
    full_labels=[(x,z) for x in range(d) for z in range(d) if x or z]
    labels=[(0,z) for z in range(1,d)];indices=[full_labels.index(p) for p in labels]
    logical=[logical_pauli(m,*p)/sp.sqrt(d) for p in labels]
    target=sp.Matrix(g,r,lambda i,j:int(i==indices[j]))
    tau=sp.diag(*[sp.Rational(i+1,d*(d+1)//2) for i in range(d)])
    epsilon=tau[0,0]*sp.sqrt(d)/2
    classical=run_fixture(spec)
    def prepare(P):
        return sp.Matrix(1<<n,1<<n,lambda a,b:P[a&(d-1),b&(d-1)]/(1<<k)
            if a>>m==b>>m and a>>(m+k)==0 else 0)
    active=list(range(n));radiation=[];gates=[];clocks=[]
    full_basis=[logical_pauli(m,*p)/sp.sqrt(d) for p in full_labels]
    for t in range(n+1):
        U=physical_unitary(n,gates)
        encode=lambda P:(U*prepare(P)*U.conjugate().T).applyfunc(sp.simplify)
        physical=[encode(P) for P in logical]
        C=sp.Matrix(r,r,lambda i,j:sp.trace(physical[i]*physical[j]))
        invroot=C.inv().cholesky();cuts=[]
        for original,full in zip(classical['clocks'][t]['cuts'],prior['clocks'][t]['cuts'],strict=True):
            access=original['access'];a=1<<len(access)
            observed=[reduce_operator(P,access,n) for P in physical]
            L=sp.Matrix.hstack(*[hs_coordinates(P) for P in observed]);W=L*invroot
            Xi=(invroot*(sp.eye(r)-W.pinv()*W)*invroot.T).applyfunc(sp.simplify)
            cell=dict(interior=original['interior'],access=access,observation=matrix(L),rank=L.rank(),
                diagonal_residual=matrix(Xi),target_residual=matrix(target*Xi*target.T),
                adequate=Xi==sp.zeros(r),operational=original['operational_success'],
                coherent_residual=full['residual'],selected_base=matrix(reduce_operator(encode(tau),access,n)))
            if original['operational_success']:
                effects=[read_matrix(E) for E in original['measurement']['effects']]
                failure=read_matrix(original['measurement']['failure']);all_effects=effects+[failure]
                ops=[sp.Matrix(d,a,lambda i,j:E[b,j] if i==(out if out<d else 0) else 0)
                     for out,E in enumerate(all_effects) for b in range(a)]
                if sum((K.conjugate().T*K for K in ops),sp.zeros(a))!=sp.eye(a):
                    raise AssertionError('incomplete total classical decoder')
                M=sp.Matrix.vstack(*[hs_coordinates(sum((P[q,q]*effects[q] for q in range(d)),
                    P[0,0]*failure)).T for P in full_basis])
                if (M*L).applyfunc(sp.simplify)!=target:raise AssertionError('failed physical diagonal factor')
                def returned(rho):
                    probs=[sp.trace(E*rho) for E in effects]
                    probs[0]+=sp.trace(failure*rho)
                    return sp.diag(*probs).applyfunc(sp.simplify)
                uniform=[dict(diary=row['diary'],formation=row['formation'],output=matrix(returned(read_matrix(row['density']))))
                    for row in original['conditioned']]
                cell['decoder']=dict(effects=[matrix(E) for E in effects],failure=matrix(failure),fallback=0,
                    kraus=[matrix(K) for K in ops],linear_map=matrix(M),factor_return=matrix(M*L),
                    uniform_outputs=uniform,none_probabilities=[scalar(sp.trace(failure*read_matrix(row['density']))) for row in original['conditioned']])
            else:
                v=L.nullspace()[0]
                H=sum((v[j]*logical[j] for j in range(r)),sp.zeros(d))
                cell['null_obstruction']=dict(coordinates=matrix(v),logical=matrix(H),
                    selected=matrix(reduce_operator(encode(H),access,n)))
            cuts.append(cell)
        clocks.append(dict(time=t,physical_directions=[matrix(P) for P in physical],audit_gram=matrix(C),
            physical_base=matrix(encode(tau)),cuts=cuts))
        if t<n:
            step=spec['schedule'][t];gates+=step['gates'];q=step['emitted'];active.remove(q);radiation.append(q)
    return dict(spec=spec,logical_labels=[list(p) for p in labels],target_labels=[list(p) for p in full_labels],
        target_embedding=matrix(target),logical_base=matrix(tau),path_epsilon=scalar(epsilon),clocks=clocks)


def converse_control():
    I=sp.eye(2);X=sp.Matrix([[0,1],[1,0]]);Z=sp.diag(1,-1)/sp.sqrt(2)
    channel=lambda P:(3*P+X*P*X)/4
    states=[channel(I[:,d]*I[:,d].T) for d in range(2)]
    return dict(name='uniform_I_I_I_X',scope='General CPTP control, outside the primary Clifford source.',
        kraus=[matrix(I/2)]*3+[matrix(X/2)],classical_states=[matrix(P) for P in states],
        logical_direction=matrix(Z),response=matrix(channel(Z)),linear_scale=scalar(sp.Rational(1,2)),
        linear_residual=matrix(sp.zeros(1)),linear_inverse=scalar(2),
        forced_inverse_basis_zero=matrix(sp.diag(sp.Rational(3,2),-sp.Rational(1,2))),
        operational_recovery=False)


def build_models():
    prior=json.loads((ROOT/'certificates/adequacy_v1/models.json').read_text())
    return dict(schema_version=1,scope='Physical encoded diagonal logical family and actual total projective measure/prepare returns; full coherent target compared separately.',
        fixtures=[build_fixture(spec,row) for spec,row in zip(specs(),prior['fixtures'],strict=True)],converse=converse_control())
