"""Actual fixed-program Pauli tests, exact law reconstruction and native cuts."""
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import matrix,scalar
from .multiwire_programs import program_operators,costs,gate_layers,measurement_layers,output_ops


def local(a):return [sp.eye(2),sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)][a]
def tensor(factors):return sp.kronecker_product(*reversed(factors)) if factors else sp.eye(1)
def clean(P):return P.applyfunc(sp.simplify)

def test_word(labels):
    if not labels:return []
    ys=[dict(name='sdg',wires=[q]) for q,a in enumerate(labels) if a==2]
    return ([dict(kind='gates',gates=ys)] if ys else [])+[dict(kind='measure',axes=['x' if a in [1,2] else 'z' for a in labels])]

def sign(labels,outcome):return (-1)**sum(((outcome>>q)&1) for q,a in enumerate(labels) if a!=0)

def state_cases(n):
    out=[]
    def add(name,P,source):out.append(dict(name=name,density=matrix(P),source=source))
    if n==0:add('empty',sp.eye(1),dict(kind='empty'))
    if n==1:
        for d in range(2):
            s=initial_state(DenseState,n=1,m=1,diary=d);s.gate('h',0);s.gate('s',0)
            add('y'+str(d),s.density([0]),dict(kind='original_y',diary=d,gates=[dict(name='h',wires=[0]),dict(name='s',wires=[0])]))
        add('zero',sp.diag(1,0),dict(kind='basis'))
        add('complex_mixed',sp.Matrix([[sp.Rational(2,3),sp.Rational(1,6)+sp.I/9],[sp.Rational(1,6)-sp.I/9,sp.Rational(1,3)]]),dict(kind='positive_mixed_control'))
    if n==2:
        for d in range(2):
            s=initial_state(DenseState,n=2,m=2,diary=d);s.gate('h',0);s.gate('cx',0,1)
            add('bell'+str(d),s.density(range(2)),dict(kind='original_bell',diary=d))
        v=sp.Matrix([1,sp.I,0,1]);add('complex_entangled',v*v.conjugate().T/3,dict(kind='positive_gram_control'))
    if n==3:
        for d in range(2):
            s=initial_state(DenseState,n=3,m=1,diary=d);s.gate('h',0);s.gate('cx',0,1)
            add('phase'+str(d),s.density(range(3)),dict(kind='original_phase',diary=d))
        s=initial_state(DenseState,n=3,m=1);s.gate('h',0);s.gate('cx',0,1);s.gate('cx',1,2)
        add('ghz',s.density(range(3)),dict(kind='original_ghz'))
    return out


def tomography_cells():
    from .classical_adequacy import read_matrix
    rows=[]
    for n in range(4):
        sources=state_cases(n);tests=[];reconstructed=[sp.zeros(1<<n) for _ in sources]
        for labels in product(range(4),repeat=n):
            word=test_word(labels);P=tensor([local(a) for a in labels]);ops=program_operators(n,word);branches=[]
            for h,A in ops:
                outcome=sum(b<<q for q,b in enumerate(h[-1])) if n else 0
                E=clean(A.conjugate().T*A)
                branches.append(dict(history=h,outcome=outcome,sign=sign(labels,outcome),operator=matrix(A),effect=matrix(E)))
            runs=[]
            for j,source in enumerate(sources):
                ρ=read_matrix(source['density']);prob=[scalar(sp.simplify(sp.trace(A*ρ*A.conjugate().T))) for h,A in ops]
                from .classical_adequacy import read_scalar
                expectation=sp.simplify(sum(b['sign']*read_scalar(p) for b,p in zip(branches,prob,strict=True)))
                assert expectation==sp.simplify(sp.trace(P*ρ))
                reconstructed[j]+=expectation*P/(1<<n)
                runs.append(dict(source=source['name'],probabilities=prob,pauli_expectation=scalar(expectation)))
            tests.append(dict(labels=list(labels),word=word,costs=costs(word),pauli=matrix(P),branches=branches,runs=runs))
        rows.append(dict(wires=n,sources=sources,tests=tests,reconstructed=[matrix(clean(P)) for P in reconstructed]))
    return rows


def low_grade_control():
    from .classical_adequacy import read_matrix
    sources=state_cases(1)[:2];rows=[]
    words=[[]]+[[g] for g in gate_layers(1)+measurement_layers(1)]
    for wi,w in enumerate(words):
        ops=program_operators(1,w)
        for output in [[],[0]]:
            for decode in product([False,True],repeat=len(ops)):
                laws=[]
                for s in sources:
                    P=read_matrix(s['density']);values=[sp.simplify(sp.trace(A*P*A.conjugate().T)) for h,A in ops]
                    laws.append([scalar(sum(p for p,d in zip(values,decode,strict=True) if d==b)) for b in [False,True]])
                rows.append(dict(word_index=wi,word=w,output=output,decode=list(decode),laws=laws))
    assert len(rows)==48 and all(r['laws'][0]==r['laws'][1] for r in rows)
    return dict(ancilla_cap=0,depth=1,output_subsets=[[],[0]],codes=rows,
        scope='Complete one-wire cap-zero depth-one classical code laws with every free binary map; no one-shot density reconstruction claim.')


def native_cuts():
    out=[]
    for d in range(2):
        s=initial_state(DenseState,n=3,m=1,diary=d);initial=s.density([2,1,0]);cuts=[dict(time=0,emitted=[],radiation_order=[],radiation=matrix(s.density([])),whole=matrix(initial))]
        for t,q in enumerate([1,2,0],start=1):
            if t==1:s.gate('h',0);s.gate('cx',0,1)
            emitted=[1,2,0][:t];order=sorted(emitted,reverse=True)
            cuts.append(dict(time=t,emitted=emitted,radiation_order=order,radiation=matrix(s.density(order)),whole=matrix(s.density([2,1,0]))))
        out.append(dict(diary=d,spec=dict(n=3,m=1,k=0,emission_order=[1,2,0],gates=[dict(name='h',wires=[0]),dict(name='cx',wires=[0,1])]),cuts=cuts))
    assert out[0]['cuts'][2]['radiation']==out[1]['cuts'][2]['radiation']
    assert out[0]['cuts'][3]['radiation']!=out[1]['cuts'][3]['radiation']
    return out


def build_models():
    return dict(schema_version=1,convention=dict(matrix_order='wire 0 least significant; labels and measurement outcomes in increasing wire order',
        tests='all I/X/Y/Z strings; I uses a Z outcome with sign +1',
        preparation='one disjoint Sdg layer on Y wires, then local X/Z round; empty register uses empty word',
        interpretation='exact experiment-law equivalence and per-test depth, not finite-shot or one-copy density reconstruction',
        predictive_scope='same-register programs; later evaporation adds access and can separate equal current densities'),
        tomography=tomography_cells(),low_grade=low_grade_control(),native_cuts=native_cuts(),
        after_semantic_joint=after_semantic_joint_probe())


def after_semantic_joint_probe():
    """Original Clifford source: exterior YY is paid at depth two; joint XXX at one."""
    gates=[dict(name='cx',wires=[0,2]),dict(name='h',wires=[0]),dict(name='cx',wires=[0,1]),dict(name='cx',wires=[0,2])]
    gates += [dict(name=name,wires=[q]) for q in range(3) for name in ['h','s','h']]
    gates += [dict(name='x',wires=[0])]
    sources=[];exterior=[];whole=[]
    for d in range(2):
        st=initial_state(DenseState,n=3,m=1,diary=d)
        for g in gates:st.gate(g['name'],*g['wires'])
        P=st.density(range(3));R=st.density([1,2]);whole.append(P);exterior.append(R)
        sources.append(dict(diary=d,whole=matrix(P),exterior=matrix(R),infall=matrix(st.density([0])),
            ab=matrix(st.density([0,1]))))
    words=[[]]+[[l] for l in gate_layers(2)+measurement_layers(2)];below=[];code_count=0
    for w in words:
        ops=program_operators(2,w);laws=[[scalar(sp.simplify(sp.trace(A*R*A.conjugate().T))) for h,A in ops] for R in exterior]
        assert laws[0]==laws[1]
        below.append(dict(word=w,costs=costs(w),histories=[h for h,A in ops],laws=laws))
        code_count += 4*(2**len(ops))
    decoders=[]
    for name,labels,states in [('exterior_yy',[2,2],exterior),('joint_xxx',[1,1,1],whole)]:
        w=test_word(labels);ops=program_operators(len(labels),w);runs=[]
        for d,P in enumerate(states):
            probabilities=[sp.simplify(sp.trace(A*P*A.conjugate().T)) for h,A in ops]
            outcomes=[sum(b<<q for q,b in enumerate(h[-1])) for h,A in ops]
            parity_law=[sum(p for b,p in zip(outcomes,probabilities,strict=True) if b.bit_count()%2==k) for k in range(2)]
            assert parity_law==[int(k==d) for k in range(2)]
            runs.append(dict(diary=d,probabilities=[scalar(p) for p in probabilities],parity_law=[scalar(p) for p in parity_law]))
        decoders.append(dict(name=name,word=w,costs=costs(w),histories=[h for h,A in ops],runs=runs))
    return dict(scope='Exact original-source conditional-leakage control after classical semantic recovery. No C.5 applicability or full Lean adapter claimed.',
        spec=dict(n=3,m=1,k=0,gates=gates,emission_order=[1,2,0],matrix_order=[0,1,2]),sources=sources,
        below_grade=dict(depth=1,ancilla_cap=0,physical_wires=2,complete_codes=code_count,words=below),decoders=decoders,
        conditional_information_bits='1',exterior_diary_entropy_bits='1',joint_diary_entropy_bits='0')
