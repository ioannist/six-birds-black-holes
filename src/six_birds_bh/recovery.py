"""Exact classical recovery on actual radiation plus selected interior wires.

Descent uses conditioned matrix-label fibers. Operational witnesses use one
complete positive measurement for all diary/formation inputs. A CH control
keeps distinct density labels separate from physical distinguishability.
"""
from itertools import combinations
import sympy as sp

from .circuits import DenseState,initial_state


def scalar(value):
    value=sp.expand(value);a,b=sp.expand(sp.re(value)),sp.expand(sp.im(value))
    parts=[a.coeff(sp.sqrt(2),0),a.coeff(sp.sqrt(2)),b.coeff(sp.sqrt(2),0),b.coeff(sp.sqrt(2))]
    if any(not v.is_Rational for v in parts) or sp.simplify(value-(parts[0]+parts[1]*sp.sqrt(2)+sp.I*parts[2]+sp.I*parts[3]*sp.sqrt(2)))!=0:
        raise ValueError('outside Q(sqrt(2),i)')
    return [str(v) for v in parts]


def matrix(M):return [[scalar(M[i,j]) for j in range(M.cols)] for i in range(M.rows)]


def support_projector(rho):
    columns=rho.columnspace()
    if not columns:return sp.zeros(rho.rows)
    V=sp.Matrix.hstack(*columns)
    return (V*(V.conjugate().T*V).inv()*V.conjugate().T).applyfunc(sp.simplify)


def cut_record(states,radiation,interior,m,k):
    access=sorted(set(radiation)|set(interior))
    densities={(d,f):s.density(access) for (d,f),s in states.items()}
    labels=sorted(densities);splits=[];dichotomy=True
    for x,y in combinations(labels,2):
        A,B=densities[x],densities[y]
        if A!=B and A*B!=sp.zeros(A.rows):dichotomy=False
        if x[0]!=y[0] and A==B:splits.append([list(x),list(y)])
    averages=[sum((densities[d,f] for f in range(1<<k)),sp.zeros(1<<len(access)))/(1<<k) for d in range(1<<m)]
    overlaps=[]
    for d,e in combinations(range(1<<m),2):
        value=sp.simplify(sp.trace(averages[d]*averages[e]))
        if value!=0:overlaps.append(dict(diaries=[d,e],trace_overlap=scalar(value)))
    operational=not overlaps
    result=dict(interior=list(interior),access=access,
        conditioned=[dict(diary=d,formation=f,density=matrix(densities[d,f])) for d,f in labels],
        averaged=[matrix(A) for A in averages],equal_or_orthogonal=dichotomy,
        descriptive_success=not splits,split_pair=splits[0] if splits else None,
        split_pair_count=len(splits),operational_success=operational,class_overlaps=overlaps)
    if not splits:
        representatives=[]
        for x in labels:
            if not any(densities[x]==densities[y] for y in representatives):representatives.append(x)
        result['descriptive_factor']=[dict(representative=list(x),diary=x[0]) for x in representatives]
    if operational:
        effects=[support_projector(A) for A in averages]
        failure=sp.eye(1<<len(access))-sum(effects,sp.zeros(1<<len(access)))
        for P in effects+[failure]:
            if P!=P.conjugate().T or P*P!=P:raise AssertionError('not a positive projector')
        for (d,f),rho in densities.items():
            if any(sp.simplify(sp.trace(P*rho))!=int(d==e) for e,P in enumerate(effects)):
                raise AssertionError('measurement is not uniform over formation')
            if sp.simplify(sp.trace(failure*rho))!=0:raise AssertionError('source failure branch')
        result['measurement']=dict(effects=[matrix(P) for P in effects],failure=matrix(failure))
    return result


def run_fixture(spec):
    n,m,k=spec['n'],spec['m'],spec['k']
    states={(d,f):initial_state(DenseState,n=n,m=m,k=k,diary=d,formation=f)
            for d in range(1<<m) for f in range(1<<k)}
    radiation=[];active=list(range(n));clocks=[]
    for t in range(n+1):
        cuts=[]
        for size in range(len(active)+1):
            for interior in combinations(active,size):cuts.append(cut_record(states,radiation,interior,m,k))
        budgets={}
        for name in ('descriptive','operational'):
            success=[r for r in cuts if r[name+'_success']]
            if not success:raise AssertionError('full physical carrier failed to recover diary')
            b=min(len(r['interior']) for r in success)
            witness=next(r['interior'] for r in success if len(r['interior'])==b)
            budgets[name]=dict(minimum=b,witness=witness,
                excluded=[r['interior'] for r in cuts if len(r['interior'])<b])
        beta=[min(r['split_pair_count'] for r in cuts if len(r['interior'])==size)
              for size in range(len(active)+1)]
        clocks.append(dict(time=t,radiation=list(radiation),active=list(active),cuts=cuts,budgets=budgets,beta=beta))
        if t==n:break
        step=spec['schedule'][t]
        for gate in step['gates']:
            if not set(gate['wires'])<=set(active):raise ValueError('illegal radiation gate')
            for state in states.values():
                if gate['name']=='ch':
                    c,target=gate['wires'];out=state.vector.copy()
                    for i in range(1<<n):
                        if (i>>c)&1 and not ((i>>target)&1):
                            j=i|(1<<target);a,b=state.vector[i],state.vector[j]
                            out[i]=sp.expand((a+b)/sp.sqrt(2));out[j]=sp.expand((a-b)/sp.sqrt(2))
                    state.vector=out
                else:state.gate(gate['name'],*gate['wires'])
        emitted=step['emitted']
        if emitted not in active:raise ValueError('illegal emission')
        radiation.append(emitted);active.remove(emitted)
    return dict(spec=spec,clocks=clocks,collapse_times={name:next(row['time'] for row in clocks
        if row['budgets'][name]['minimum']==0) for name in ('descriptive','operational')})


def fixtures():
    def step(emitted,*gates):return dict(emitted=emitted,gates=[dict(name=g[0],wires=list(g[1:])) for g in gates])
    return [
      dict(name='idle_formation',n=2,m=1,k=1,primary=True,schedule=[step(0),step(1)]),
      dict(name='formation_masked_copy',n=2,m=1,k=1,primary=True,schedule=[step(1,('cx',0,1)),step(0)]),
      dict(name='one_diary_scrambled',n=3,m=1,k=1,primary=True,
           schedule=[step(2,('h',0),('cx',0,2),('cx',1,0),('s',2)),step(1,('h',0)),step(0)]),
      dict(name='two_diary_scrambled',n=3,m=2,k=1,primary=True,
           schedule=[step(2,('h',0),('cx',0,2),('cx',1,2),('s',2)),step(0,('cx',1,0)),step(1)]),
      dict(name='phase_budget_increases',n=3,m=1,k=0,primary=True,
           schedule=[step(2,('h',0),('cx',0,1)),step(0),step(1)]),
      dict(name='interior_budget_increases',n=3,m=1,k=1,primary=True,
           schedule=[step(2,('cx',1,0)),step(0),step(1)]),
      dict(name='controlled_h_nonorthogonal',n=2,m=1,k=0,primary=False,
           schedule=[step(1,('ch',0,1)),step(0)])]
