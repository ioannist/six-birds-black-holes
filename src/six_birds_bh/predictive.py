"""Exact remaining-schedule, correlated-environment and future-law returns."""
from functools import lru_cache
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import matrix,scalar
from .multiwire_programs import program_operators,costs
from .tomography import test_word,local,tensor,sign


def clean(P):return P.applyfunc(lambda z:sp.expand(sp.simplify(z)))


def specifications():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def primary(d):return dict(kind='primary',diary=d)
    return [dict(name='empty',n=0,e=0,m=0,k=0,purify_formation=False,schedule=[],sources=[dict(kind='empty')]),
      dict(name='native_phase',n=3,e=0,m=1,k=0,purify_formation=False,
        schedule=[step(1,('h',0),('cx',0,1)),step(2),step(0)],sources=[primary(0),primary(1)]),
      dict(name='correlated_formation',n=2,e=1,m=1,k=1,purify_formation=True,
        schedule=[step(1,('h',0),('cx',0,1)),step(0,('h',0),('s',0))],sources=[primary(0),primary(1)]),
      dict(name='environment_control',n=1,e=1,m=0,k=0,purify_formation=False,
        schedule=[step(0,('h',0),('s',0))],sources=[dict(kind='bell_environment'),dict(kind='dephased_environment')]),
      dict(name='visible_idle',n=1,e=0,m=1,k=0,purify_formation=False,
        schedule=[step(0)],sources=[primary(0)]),
      dict(name='visible_h',n=1,e=0,m=1,k=0,purify_formation=False,
        schedule=[step(0,('h',0))],sources=[primary(0)]),
      dict(name='complex_mixed',n=2,e=1,m=0,k=0,purify_formation=False,
        schedule=[step(0,('h',0),('cx',0,1)),step(1,('sdg',1),('h',1),('s',1))],sources=[dict(kind='complex_gram')])]


def initial(spec,source):
    n,e=spec['n'],spec['e'];kind=source['kind']
    if kind=='empty':return sp.eye(1)
    if kind=='primary':
        state=initial_state(DenseState,n=n,m=spec['m'],k=spec['k'],diary=source['diary'],
            purify_formation=spec['purify_formation'])
        return state.density(range(n+e))
    if kind=='bell_environment':
        state=DenseState(2);state.gate('h',0);state.gate('cx',0,1)
        return state.density(range(2))
    if kind=='dephased_environment':return sp.diag(sp.Rational(1,2),0,0,sp.Rational(1,2))
    if kind=='complex_gram':
        v=sp.Matrix([1,sp.I,0,1,0,0,0,1])/2;w=sp.Matrix([0,1,1,sp.I,1,0,0,0])/2
        return clean((2*v*v.conjugate().T+w*w.conjugate().T)/3)
    raise ValueError('unknown source')


def reduced(P,wires,total):
    other=[q for q in range(total) if q not in wires]
    def unpack(a,b):return sum(((a>>j)&1)<<q for j,q in enumerate(wires))+sum(((b>>j)&1)<<q for j,q in enumerate(other))
    return clean(sp.Matrix(1<<len(wires),1<<len(wires),lambda i,j:
        sum(P[unpack(i,b),unpack(j,b)] for b in range(1<<len(other)))))


@lru_cache(None)
def _word_matrix(n,word):
    columns=[]
    for j in range(1<<n):
        state=DenseState(n);state.vector=[sp.Integer(i==j) for i in range(1<<n)]
        for name,wires in word:state.gate(name,*wires)
        columns.append(sp.Matrix(state.vector))
    return clean(sp.Matrix.hstack(*columns))


def word_matrix(n,word):return _word_matrix(n,tuple((g['name'],tuple(g['wires'])) for g in word))
def compiled(spec,t):return [g for step in spec['schedule'][:t] for g in step['gates']]
def remaining(spec,t,r):return [g for step in spec['schedule'][t:t+r] for g in step['gates']]


def terminal_tests(n,P):
    rows=[];reconstructed=sp.zeros(1<<n)
    for labels in product(range(4),repeat=n):
        word=test_word(labels);ops=program_operators(n,word);probabilities=[];expectation=0
        for h,A in ops:
            p=sp.simplify(sp.trace(A*P*A.conjugate().T));probabilities.append(scalar(p))
            b=sum(x<<q for q,x in enumerate(h[-1])) if n else 0
            expectation+=sign(labels,b)*p
        expectation=sp.simplify(expectation)
        reconstructed+=expectation*tensor([local(a) for a in labels])/(1<<n)
        rows.append(dict(labels=list(labels),word=word,costs=costs(word),probabilities=probabilities,expectation=scalar(expectation)))
    reconstructed=clean(reconstructed)
    assert reconstructed==P
    return rows,reconstructed


def build_fixture(spec):
    n,e=spec['n'],spec['e'];total=n+e;rows=[]
    order=[s['emitted'] for s in spec['schedule']]
    chart=sp.Matrix(1<<n,1<<n,lambda i,j:int(i==sum(((j>>a)&1)<<q for a,q in enumerate(order))))
    for source in spec['sources']:
        P=initial(spec,source);states=[]
        for t in range(n+2):
            U=word_matrix(n,compiled(spec,t));UE=sp.kronecker_product(sp.eye(1<<e),U)
            states.append(clean(UE*P*UE.conjugate().T))
        terminal=reduced(states[n],list(range(n)),total)
        terminal_raw=reduced(states[n],order,total)
        assert clean(chart*terminal_raw*chart.T)==terminal
        tests,reconstructed=terminal_tests(n,terminal);cuts=[]
        for t in range(n+2):
            U=word_matrix(n,compiled(spec,t));physical=reduced(states[t],list(range(n)),total)
            radiation=[step['emitted'] for step in spec['schedule'][:t]]
            R=reduced(states[t],radiation,total);advances=[]
            for r in range(n+3):
                end=min(t+r,n+1);suffix=remaining(spec,t,r);V=word_matrix(n,suffix)
                VE=sp.kronecker_product(sp.eye(1<<e),V)
                returned=clean(VE*states[t]*VE.conjugate().T)
                assert returned==states[end] and clean(V*U)==word_matrix(n,compiled(spec,t+r))
                advances.append(dict(rounds=r,word=suffix,unitary=matrix(V),joint_return=matrix(returned)))
            V=word_matrix(n,remaining(spec,t,max(n-t,0)))
            backward=clean(V.conjugate().T*reconstructed*V)
            assert backward==physical and reduced(physical,radiation,n)==R
            cuts.append(dict(clock=t,prefix=compiled(spec,t),prefix_unitary=matrix(U),joint=matrix(states[t]),
                physical=matrix(physical),radiation_wires=radiation,radiation=matrix(R),
                reconstructed_current=matrix(backward),advances=advances))
        rows.append(dict(source=source,initial_joint=matrix(P),terminal_physical=matrix(terminal),terminal_raw_radiation=matrix(terminal_raw),
            tests=tests,reconstructed_terminal=matrix(reconstructed),cuts=cuts))
    return dict(spec=spec,terminal_chart=matrix(chart),sources=rows)


def build_models():
    return dict(schema_version=1,scope=dict(probability_laws=True,finite_sample_state_oracle=False,
        fixed_known_schedule=True,external_correlations_reconstructed=False,semiclassical_formed_layer=False,
        continuation_cost_separate=True),fixtures=[build_fixture(spec) for spec in specifications()],
        controls=dict(strict_current_cut=dict(fixture='native_phase',clock=2),
            unknown_schedule=['visible_idle','visible_h'],joint_invisible=dict(fixture='environment_control')))
