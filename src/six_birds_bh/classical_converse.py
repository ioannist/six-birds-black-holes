"""One formation-only preparation word and the actual averaged diary catalog."""
from itertools import combinations
import sympy as sp
from .circuits import DenseState
from .coherent import specs
from .adequacy import hs_coordinates
from .recovery import matrix, scalar


def build_fixture(spec):
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;r=d-1
    prep=[g for f in range(k) for g in [dict(name='h',wires=[m+f]),dict(name='cx',wires=[m+f,n+f])]]
    states=[];conditioned={}
    for q in range(d):
        s=DenseState(n+k)
        for j in range(m):
            if q>>j&1:s.gate('x',j)
        for g in prep:s.gate(g['name'],*g['wires'])
        states.append(s)
        for f in range(1<<k):
            v=DenseState(n)
            for j in range(m+k):
                if ((q|(f<<m))>>j)&1:v.gate('x',j)
            conditioned[q,f]=v
    active=list(range(n));radiation=[];clocks=[]
    for t in range(n+1):
        physical=[s.density(range(n)) for s in states]
        basis=[[sp.Rational((-1)**((z&q).bit_count()),1)/sp.sqrt(d) for q in range(d)] for z in range(1,d)]
        directions=[sum((weights[q]*physical[q] for q in range(d)),sp.zeros(1<<n)) for weights in basis]
        C=sp.Matrix(r,r,lambda i,j:sp.trace(directions[i]*directions[j]))
        cuts=[]
        for size in range(len(active)+1):
            for interior in combinations(active,size):
                access=sorted(set(radiation)|set(interior));a=1<<len(access)
                averages=[s.density(access) for s in states]
                pair_table=[dict(left=q,right=p,equal=averages[q]==averages[p],
                    orthogonal=averages[q]*averages[p]==sp.zeros(a),
                    overlap=scalar(sp.trace(averages[q]*averages[p]))) for q,p in combinations(range(d),2)]
                observed=[sum((weights[q]*averages[q] for q in range(d)),sp.zeros(a)) for weights in basis]
                L=sp.Matrix.hstack(*[hs_coordinates(P) for P in observed])
                invroot=C.inv().cholesky();W=L*invroot
                Xi=(invroot*(sp.eye(r)-W.pinv()*W)*invroot.T).applyfunc(sp.simplify)
                success=not any(p['equal'] for p in pair_table)
                cell=dict(interior=list(interior),access=access,reference=[],formation_environment=list(range(n,n+k)),
                    complement=[q for q in range(n) if q not in access]+list(range(n,n+k)),
                    averages=[matrix(P) for P in averages],pairs=pair_table,
                    diagonal_response=matrix(L),diagonal_residual=matrix(Xi),rank=L.rank(),success=success)
                if not success:
                    pair=next(p for p in pair_table if p['equal']);q,p=pair['left'],pair['right']
                    f,g=next((f,g) for f in range(1<<k) for g in range(1<<k)
                        if conditioned[q,f].density(access)==conditioned[p,g].density(access))
                    logical=sp.diag(*[int(i==q)-int(i==p) for i in range(d)])
                    cell['collision']=dict(left=q,right=p,left_formation=f,right_formation=g,
                        logical_difference=matrix(logical),selected_difference=matrix(averages[q]-averages[p]),
                        conditioned_density=matrix(conditioned[q,f].density(access)))
                cuts.append(cell)
        clocks.append(dict(time=t,active=list(active),radiation=list(radiation),
            purified_densities=[matrix(s.density(range(n+k))) for s in states],
            physical_averages=[matrix(P) for P in physical],audit_gram=matrix(C),cuts=cuts))
        if t<n:
            step=spec['schedule'][t]
            for gate in step['gates']:
                if not set(gate['wires'])<=set(active):raise ValueError('illegal original physical schedule')
                for s in states+list(conditioned.values()):s.gate(gate['name'],*gate['wires'])
            active.remove(step['emitted']);radiation.append(step['emitted'])
    return dict(spec=spec,common_preparation=prep,basis_inputs=list(range(d)),clocks=clocks)


def mixture_control():
    rows=[[0,0,0,1],[1,1,1,0]]
    outputs=[sp.diag(sp.Rational(row.count(0),4),sp.Rational(row.count(1),4)) for row in rows]
    return dict(scope='General uniform I,I,I,X CPTP control; outside the primary common Clifford source.',
        conditioned_bits=rows,averages=[matrix(P) for P in outputs],overlap=scalar(sp.trace(outputs[0]*outputs[1])),
        equal=False,orthogonal=False,diagonal_injective=True,operational=False)


def build_models():
    return dict(schema_version=1,scope='Original primary classical diagonal converse via one formation-only word, purification tracing, averaged pair law and actual diagonal residual.',
        fixtures=[build_fixture(spec) for spec in specs()],mixture_control=mixture_control())
