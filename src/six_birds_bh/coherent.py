"""Exact coherent recovery with separate Ref/E_F and explicit rectangular Kraus maps."""
from itertools import combinations
import sympy as sp

from .circuits import DenseState,initial_state
from .recovery import matrix,scalar,run_fixture


def specs():
    def step(e,*gates):return dict(emitted=e,gates=[dict(name=g[0],wires=list(g[1:])) for g in gates])
    return [
      dict(name='idle_formation',n=2,m=1,k=1,primary=True,schedule=[step(0),step(1)]),
      dict(name='formation_cz',n=2,m=1,k=1,primary=True,
           schedule=[step(0,('h',0),('cx',1,0),('h',0)),step(1)]),
      dict(name='classical_copy',n=2,m=1,k=0,primary=True,
           schedule=[step(1,('cx',0,1)),step(0)]),
      dict(name='phase_budget_increases',n=3,m=1,k=0,primary=True,
           schedule=[step(2,('h',0),('cx',0,1)),step(0),step(1)]),
      dict(name='two_diary_scrambled',n=3,m=2,k=1,primary=True,
           schedule=[step(2,('h',0),('cx',0,2),('cx',1,2),('s',2)),step(0,('cx',1,0)),step(1)])]


def bell_matrix(dr):
    v=sp.Matrix([int(r==s)/sp.sqrt(dr) for r in range(dr) for s in range(dr)])
    return v*v.conjugate().T


def encoded_operator(rho,operator,dr,da):
    return sum((dr*operator[r,s]*rho[r*da:(r+1)*da,s*da:(s+1)*da]
        for r in range(dr) for s in range(dr)),sp.zeros(da)).applyfunc(sp.simplify)


def logical_pauli(m,x,z):
    dr=1<<m;P=sp.zeros(dr)
    for r in range(dr):P[r^x,r]=sp.I**((x&z).bit_count())*(-1)**((z&r).bit_count())
    return P


def coherent_cell(state,conditioned,n,m,k,radiation,interior):
    access=sorted(set(radiation)|set(interior));hole=[q for q in range(n) if q not in access]
    ref=list(range(n,n+m));ef=list(range(n+m,n+m+k));comp=hole+ef
    dr,da,dc=1<<m,1<<len(access),1<<len(comp)
    rhoRA=state.density(access+ref);rhoRC=state.density(comp+ref);rhoC=state.density(comp)
    rhoA=state.density(access)
    target=sp.kronecker_product(sp.eye(dr)/dr,rhoC)
    residual=rhoRC-target;success=residual==sp.zeros(dr*dc)
    rhoRB=state.density(hole+ref);rhoB=state.density(hole)
    alpha=sp.simplify(sp.trace(rhoA*rhoA))
    if rhoA*rhoA!=alpha*rhoA or alpha<=0:raise AssertionError('actual access marginal is not common-flat')
    out=dict(interior=list(interior),access=access,inaccessible_physical=hole,reference=ref,
      formation_environment=ef,reference_access=matrix(rhoRA),reference_complement=matrix(rhoRC),
      complement=matrix(rhoC),access_density=matrix(rhoA),flat_scalar=scalar(alpha),
      decoupled=success,decoupling_gap=scalar(sp.trace(residual*residual.conjugate().T)),
      wrong_complement_decoupled=rhoRB==sp.kronecker_product(sp.eye(dr)/dr,rhoB))
    if success:
        def embed(r,a,c):
            return sum(((r>>j)&1)<<q for j,q in enumerate(ref))+sum(((a>>j)&1)<<q for j,q in enumerate(access))+sum(((c>>j)&1)<<q for j,q in enumerate(comp))
        ops=[sp.Matrix(dr,da,lambda r,a:sp.conjugate(state.vector[embed(r,a,c)])/sp.sqrt(alpha)) for c in range(dc)]
        Q=sp.eye(da)-rhoA/alpha
        for a0 in range(da):ops.append(sp.Matrix(dr,da,lambda r,a:Q[a0,a] if r==0 else 0))
        complete=sum((K.conjugate().T*K for K in ops),sp.zeros(da)).applyfunc(sp.simplify)
        if complete!=sp.eye(da):raise AssertionError('incomplete physical channel')
        def apply_joint(rho):
            return sum((sp.kronecker_product(sp.eye(dr),K)*rho*sp.kronecker_product(sp.eye(dr),K).conjugate().T
                for K in ops),sp.zeros(dr*dr)).applyfunc(sp.simplify)
        recovered=apply_joint(rhoRA)
        if recovered!=bell_matrix(dr):raise AssertionError('wrong recovered Bell state')
        if any(apply_joint(s.density(access+ref))!=bell_matrix(dr) for s in conditioned.values()):
            raise AssertionError('channel depends on unknown formation')
        out['channel']=dict(kraus=[matrix(K) for K in ops],output=matrix(recovered),
            good_count=dc,completion_count=da,uniform_formation_inputs=1<<k)
    else:
        for x in range(1<<m):
            for z in range(1<<m):
                if x==z==0:continue
                P=logical_pauli(m,x,z)
                if encoded_operator(rhoRA,P,dr,da)==sp.zeros(da):
                    out['no_recovery']=dict(pauli_x=x,pauli_z=z,input_operator=matrix(P),
                        encoded_zero=matrix(sp.zeros(da)))
                    return out
        raise AssertionError('nondecoupled primary channel lacks expected logical null witness')
    return out


def run_coherent(spec):
    n,m,k=spec['n'],spec['m'],spec['k']
    state=initial_state(DenseState,n=n,m=m,k=k,quantum_diary=True,purify_formation=True)
    conditioned={f:initial_state(DenseState,n=n,m=m,k=k,formation=f,quantum_diary=True) for f in range(1<<k)}
    classical=run_fixture(spec)
    active=list(range(n));radiation=[];clocks=[]
    for t in range(n+1):
        cells=[coherent_cell(state,conditioned,n,m,k,radiation,I) for size in range(len(active)+1)
            for I in combinations(active,size)]
        winners=[c for c in cells if c['decoupled']];b=min(len(c['interior']) for c in winners)
        clocks.append(dict(time=t,active=list(active),radiation=list(radiation),cuts=cells,
          coherent_budget=dict(minimum=b,witness=next(c['interior'] for c in winners if len(c['interior'])==b),
              excluded=[c['interior'] for c in cells if len(c['interior'])<b]),
          classical_budgets=classical['clocks'][t]['budgets']))
        if t==n:break
        step=spec['schedule'][t]
        for g in step['gates']:
            if not set(g['wires'])<=set(active):raise ValueError('illegal reference/radiation/environment gate')
            state.gate(g['name'],*g['wires'])
            for s in conditioned.values():s.gate(g['name'],*g['wires'])
        emitted=step['emitted'];active.remove(emitted);radiation.append(emitted)
    return dict(spec=spec,clocks=clocks,collapse_times=dict(**classical['collapse_times'],
        coherent=next(t['time'] for t in clocks if t['coherent_budget']['minimum']==0)))
