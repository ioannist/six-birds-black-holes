"""Exact original-source sampled histories and terminal-readout currency controls."""
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .multiwire_programs import clean,gate_layers,gate_unitary,program_operators,costs
from .recovery import matrix,scalar


def gate(name,*wires):return dict(name=name,wires=list(wires))

def spec(name,n,m,k,gates,order,diary=0,purify=False,quantum=False):
    return dict(name=name,n=n,m=m,k=k,diary=diary,purify_formation=purify,
        quantum_diary=quantum,emission_order=order,
        schedule=[dict(emitted=q,gates=gates if j==0 else []) for j,q in enumerate(order)])


def source(s):
    st=initial_state(DenseState,n=s['n'],m=s['m'],k=s['k'],diary=s['diary'],
        purify_formation=s['purify_formation'],quantum_diary=s['quantum_diary'])
    for step in s['schedule']:
        for g in step['gates']:st.gate(g['name'],*g['wires'])
    return st,st.density(range(st.n))


def placed(P,wires,width):
    rest=[q for q in range(width) if q not in wires]
    def part(i,ws):return sum(((i>>q)&1)<<j for j,q in enumerate(ws))
    return sp.Matrix(1<<width,1<<width,lambda i,j:
        P[part(i,wires),part(j,wires)] if part(i,rest)==part(j,rest) else 0)


def basis_effect(width,b):
    E=sp.zeros(1<<width);E[b,b]=1;return E


def bell_effects():
    U=gate_unitary(2,gate('cx',0,1))*gate_unitary(2,gate('h',0))
    return [clean(U*basis_effect(2,j)*U.conjugate().T) for j in range(4)]


def branch(A,P):return clean(A*P*A.conjugate().T)


def law(ops,P):return [sp.simplify(sp.trace(branch(A,P))) for A in ops]


def dumps(values):return [scalar(v) for v in values]


def value(parts):
    a,b,c,d=map(sp.Rational,parts)
    return a+b*sp.sqrt(2)+sp.I*(c+d*sp.sqrt(2))


def certain_cases():
    rows=[];B=bell_effects()[0];Q=[sp.eye(4)-B,B]
    # Both operators act physically; the formation purifier is never observed.
    continuation=[placed(basis_effect(1,c),[1],4)*placed(Q[b],[0,2],4)
        for b,c in product(range(2),repeat=2)]
    for d in range(2):
        s=spec('correlated_certain',3,1,1,[gate('cx',1,0),gate('s',1)],[0,1,2],diary=d,purify=True)
        st,P=source(s)
        M=[sp.diag(*[int(((i&1)^((i>>1)&1))==r) for i in range(16)]) for r in range(2)]
        recorded=[branch(E,P) for E in M]
        history=[sp.trace(branch(N,recorded[r])) for r in range(2) for N in continuation]
        original=law(continuation,P)
        returned=[history[j]+history[4+j] for j in range(4)]
        if recorded[d]!=P or any(recorded[1-d]) or returned!=original:raise AssertionError('full correlated certainty return')
        maps=[dict(mask=m,original=scalar(sum(p for j,p in enumerate(original) if m>>j&1)),
            after_record=scalar(sum(p for j,p in enumerate(returned) if m>>j&1))) for m in range(16)]
        rows.append(dict(spec=s,cut=2,access=[0,1],environment=[3],full=matrix(P),
            selected=matrix(st.density([0,1])),record_effects=[matrix(E) for E in M],
            branches=[matrix(V) for V in recorded],continuation=[matrix(N) for N in continuation],
            original_law=dumps(original),history_law=dumps(history),returned_law=dumps(returned),free_maps=maps))
    # The source index is averaged; only actual instrument outcomes are retained.
    sampled=[sp.simplify(sum(value(row['history_law'][i])/2 for row in rows)) for i in range(8)]
    s=spec('uncertain_reference',1,1,0,[],[0],quantum=True)
    st,P=source(s);Z=[placed(basis_effect(1,c),[0],2) for c in range(2)]
    forgotten=clean(sum((branch(E,P) for E in Z),sp.zeros(4)))
    return dict(rows=rows,mixture_history_law=dumps(sampled),
        uncertain=dict(spec=s,full=matrix(P),forgotten=matrix(forgotten),
            local_before=matrix(st.density([0])),local_after=matrix(sp.eye(2)/2)))


def bell_partner_case():
    s=spec('early_bell_partner',3,1,0,[gate('h',1),gate('cx',1,2)],[2,1,0])
    st,P=source(s);effects=bell_effects();binary=[sp.eye(4)-effects[0],effects[0]]
    z=[basis_effect(1,c) for c in range(2)]
    def joint(es):return [placed(z[c],[2],3)*placed(E,[0,1],3) for E in es for c in range(2)]
    fullops=joint(effects);binops=joint(binary)
    full=law(fullops,P);bins=law(binops,P)
    coarse=branch(placed(binary[0],[0,1],3),P)
    refined=clean(sum((branch(placed(E,[0,1],3),P) for E in effects[1:]),sp.zeros(8)))
    # An overlapping exterior observation changes the declared Bell marginal.
    overlap_s=spec('overlap_disturbance',3,1,0,[gate('h',0),gate('cx',0,1)],[2,1,0])
    _,overlap=source(overlap_s)
    afterZ=clean(sum((branch(placed(z[c],[1],3),overlap) for c in range(2)),sp.zeros(8)))
    A=placed(effects[0],[0,1],3)
    return dict(spec=s,cut=2,early=[2],outgoing=1,interior=0,full=matrix(P),
        bc=matrix(st.density([1,2])),bell_effects=[matrix(E) for E in effects],
        full_joint_law=dumps(full),binary_joint_law=dumps(bins),
        binary_false_branch=matrix(coarse),refined_false_branch=matrix(refined),
        partner_gate_depth=0,partner_measurement_rounds=1,
        overlap=dict(spec=overlap_s,source=matrix(overlap),after_z=matrix(afterZ),
            bell_before=scalar(sp.trace(A*overlap)),bell_after=scalar(sp.trace(A*afterZ))))


def bell_diary_case():
    gs=[gate('cx',0,2),gate('h',0),gate('cx',0,1),gate('cx',0,2)]+[
        gate(g,q) for q in range(3) for g in ['h','s','h']]+[gate('x',0)]
    B=bell_effects()[0];effects=[sp.eye(4)-B,B];X=sp.Matrix([[0,1],[1,0]])
    ops=[placed((sp.eye(2)+(-1)**c*X)/2,[2],3)*placed(E,[0,1],3) for E in effects for c in range(2)]
    rows=[]
    for d in range(2):
        s=spec('bell_diary_control',3,1,0,gs,[1,2,0],diary=d)
        st,P=source(s)
        rows.append(dict(spec=s,cut=2,full=matrix(P),bc=matrix(st.density([1,2])),joint_law=dumps(law(ops,P))))
    return dict(rows=rows,decode=[c^(1-b) for b,c in product(range(2),repeat=2)],
        target='original diary; quantum early-partner identity not established')


def terminal_cases():
    rows=[]
    for ancillas in range(2):
        width=1+ancillas;words=[[]]+[[g] for g in gate_layers(width)];cases=[]
        for prefix in words:
            terminal=dict(kind='measure',axes=['z']*width);word=prefix+[terminal]
            ops=program_operators(width,word);runs=[]
            for d in range(2):
                st=initial_state(DenseState,1,1,0,d);st.gate('h',0)
                P=sp.kronecker_product(basis_effect(ancillas,0),st.density([0]))
                U=sp.eye(1<<width)
                for layer in prefix:
                    for g in layer['gates']:U=gate_unitary(width,g)*U
                evolved=clean(U*P*U.conjugate().T)
                p=law([A for _,A in ops],P)
                diag=[evolved[j,j] for j in range(1<<width)]
                # Histories enumerate wire 0 first, so packed outcomes need an explicit chart.
                by_packed=[0]*(1<<width)
                for (h,A),v in zip(ops,p,strict=True):by_packed[sum(b<<q for q,b in enumerate(h[-1]))]=v
                if by_packed!=diag:raise AssertionError('terminal Z word/diagonal return')
                runs.append(dict(diary=d,prepared=matrix(P),evolved=matrix(evolved),probabilities=dumps(diag)))
            maps=[]
            for mask in range(1<<(1<<width)):
                p1=[sum(value(r['probabilities'][j]) for j in range(1<<width) if mask>>j&1) for r in runs]
                maps.append(dict(mask=mask,probability_one=dumps(p1),decodes=p1==[0,1]))
            cases.append(dict(prefix=prefix,program=word,costs=costs(word),runs=runs,free_maps=maps))
        rows.append(dict(ancillas=ancillas,width=width,cases=cases))
    return dict(rows=rows,empty=dict(width=0,ancillas=0,prefix=[],program=[],gate_depth=0,measurement_rounds=0,law=['1']),
        scope='All disjoint gate prefixes of length at most one, cap one, followed by full Z readout and every binary classical map; one-way instruction adapter.')


def build_models():
    return dict(version=1,certain=certain_cases(),partner=bell_partner_case(),diary=bell_diary_case(),terminal=terminal_cases(),
        scope=dict(actual_quantum_histories=True,formation_environment_measured=False,
            free_classical_processing=True,terminal_adapter='gate depth D to total instruction depth D+1 on nonempty registers',
            binary_bell_distinct_from_full_refinement=True,diary_is_early_partner=False,
            universal_C5_exclusion=False,semiclassical_formed_layer=False,gravitational_closure=False))
