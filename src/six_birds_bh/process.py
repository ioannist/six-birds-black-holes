"""Actual positive logical preparations and original channel/Choi visibility."""
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import matrix,scalar
from .predictive import clean,reduced,word_matrix,terminal_tests
from .tomography import tensor,local,sign


def specifications():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def fixture(name,n,m,k,schedule):return dict(name=name,n=n,m=m,k=k,schedule=schedule)
    return [fixture('empty',0,0,0,[]),fixture('native_idle',2,1,1,[step(0),step(1)]),
      fixture('native_cnot',2,1,1,[step(0,('cx',0,1)),step(1)]),
      fixture('one_y',1,1,0,[step(0,('h',0),('s',0))]),
      fixture('two_diary',2,2,0,[step(1,('cx',0,1),('s',0)),step(0,('h',0))])]


def preparation_word(axes,bits):
    word=[]
    for q,(a,b) in enumerate(zip(axes,bits,strict=True)):
        if b:word.append(dict(name='x',wires=[q]))
        if a in [0,1]:word.append(dict(name='h',wires=[q]))
        if a==1:word.append(dict(name='s',wires=[q]))
    return word


def prepared_density(m,word):
    if not m:return sp.eye(1)
    st=DenseState(m)
    for g in word:st.gate(g['name'],*g['wires'])
    return st.density(range(m))


def output_from_preparation(spec,t,word):
    n,m,k=spec['n'],spec['m'],spec['k']
    if not n:return sp.eye(1)
    out=sp.zeros(1<<t);radiation=[s['emitted'] for s in spec['schedule'][:t]]
    for f in range(1<<k):
        st=initial_state(DenseState,n=n,m=m,k=k,diary=0,formation=f)
        for g in word+[g for s in spec['schedule'][:t] for g in s['gates']]:st.gate(g['name'],*g['wires'])
        out+=st.density(radiation)/(1<<k)
    return clean(out)


def original_choi(spec,t):
    n,m,k=spec['n'],spec['m'],spec['k']
    if not n:return sp.eye(1)
    st=initial_state(DenseState,n=n,m=m,k=k,quantum_diary=True,purify_formation=True)
    for s in spec['schedule'][:t]:
        for g in s['gates']:st.gate(g['name'],*g['wires'])
    radiation=[s['emitted'] for s in spec['schedule'][:t]]
    return st.density(radiation+list(range(n,n+m)))


def operator_response(spec,t,P):
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m
    U=word_matrix(n,[g for s in spec['schedule'][:t] for g in s['gates']])
    radiation=[s['emitted'] for s in spec['schedule'][:t]];out=sp.zeros(1<<t)
    for f in range(1<<k):
        rest=sp.zeros(1<<(n-m));rest[f,f]=1
        out+=reduced(clean(U*sp.kronecker_product(rest,P)*U.conjugate().T),radiation,n)/(1<<k)
    return clean(out)


def build_fixture(spec):
    m=spec['m'];d=1<<m;cuts=[]
    for t in range(spec['n']+1):
        queries=[];responses={};a=1<<t
        for axes in product(range(3),repeat=m):
            for bits in product(range(2),repeat=m):
                word=preparation_word(axes,bits);input_=prepared_density(m,word)
                output=output_from_preparation(spec,t,word);tests,reconstructed=terminal_tests(t,output)
                assert output==operator_response(spec,t,input_)
                responses[axes,bits]=reconstructed
                queries.append(dict(axes=list(axes),bits=list(bits),preparation_word=word,preparation_gates=len(word),
                    input=matrix(input_),output=matrix(output),tests=tests,reconstructed_output=matrix(reconstructed)))
        paulis=[];pauli_responses={}
        for labels in product(range(4),repeat=m):
            axes=tuple({0:2,1:0,2:1,3:2}[s] for s in labels);P=tensor([local(s) for s in labels])
            rebuilt=sp.zeros(a)
            for bits in product(range(2),repeat=m):
                b=sum(x<<q for q,x in enumerate(bits));rebuilt+=sign(labels,b)*responses[axes,bits]
            rebuilt=clean(rebuilt);assert rebuilt==operator_response(spec,t,P)
            pauli_responses[labels]=rebuilt;paulis.append(dict(labels=list(labels),response=matrix(rebuilt)))
        units=[];reconstructed_choi=sp.zeros(d*a)
        for r in range(d):
            for s in range(d):
                P=sp.zeros(d);P[r,s]=1;response=sp.zeros(a)
                for labels,Ps in pauli_responses.items():response+=sp.trace(tensor([local(v) for v in labels])*P)*Ps/d
                response=clean(response);assert response==operator_response(spec,t,P)
                reconstructed_choi[r*a:(r+1)*a,s*a:(s+1)*a]=response/d
                units.append(dict(row=r,column=s,response=matrix(response)))
        choi=original_choi(spec,t);assert reconstructed_choi==choi
        cuts.append(dict(clock=t,radiation=[s['emitted'] for s in spec['schedule'][:t]],
            queries=queries,pauli_responses=paulis,matrix_units=units,
            original_choi=matrix(choi),reconstructed_choi=matrix(reconstructed_choi)))
    return dict(spec=spec,cuts=cuts)


def build_models():
    return dict(schema_version=1,scope=dict(actual_positive_preparations=True,preparation_bill_separate=True,
        output_test_depth=2,probability_laws=True,reference_measured=False,formation_label_visible=False,
        environment_dilation_reconstructed=False,unknown_diary_preparation_oracle=False,
        semiclassical_formed_layer=False,gravitational_closure=False),
        fixtures=[build_fixture(s) for s in specifications()],
        strictness=dict(idle='native_idle',dephasing='native_cnot',clock=1,
            basis_responses_equal=True,x_y_responses_different=True,
            scope='Two declared original channel sources; not nonclosure under one fixed known schedule.'))
