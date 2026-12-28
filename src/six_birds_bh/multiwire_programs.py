"""Finite disjoint layers, real ancilla/output channels and terminal decoders."""
from itertools import combinations,product
from pathlib import Path
import sympy as sp
from .circuits import DenseState,initial_state
from .coherent import specs,bell_matrix
from .recovery import matrix,scalar
from .recorded_instruments import Instrument,states
from .classical_adequacy import read_matrix

NAMES=('h','s','sdg','x','z','t','tdg')
INVERSE=dict(h='h',s='sdg',sdg='s',x='x',z='z',t='tdg',tdg='t',cx='cx')


def clean(P):return P.applyfunc(sp.simplify)


def atoms(width):
    return [dict(name=name,wires=[q]) for name in NAMES for q in range(width)]+[
        dict(name='cx',wires=[c,t]) for c in range(width) for t in range(width) if c!=t]


def gate_layers(width):
    alphabet=atoms(width);out=[]
    for size in range(1,width+1):
        for choice in combinations(range(len(alphabet)),size):
            row=[alphabet[i] for i in choice];used=[q for g in row for q in g['wires']]
            if len(used)==len(set(used)):out.append(dict(kind='gates',gates=row))
    return out


def measurement_layers(width):
    return [dict(kind='measure',axes=list(a)) for a in product([None,'z','x'],repeat=width) if any(a)]


def gate_unitary(width,gate):
    columns=[]
    for j in range(1<<width):
        s=DenseState(width);s.vector=[sp.Integer(i==j) for i in range(1<<width)]
        s.gate(gate['name'],*gate['wires']);columns.append(sp.Matrix(s.vector))
    return clean(sp.Matrix.hstack(*columns))


def layer_operators(width,layer):
    if layer['kind']=='gates':
        U=sp.eye(1<<width)
        for g in layer['gates']:U=gate_unitary(width,g)*U
        return [([],clean(U))]
    local={'z':[sp.diag(1,0),sp.diag(0,1)],
        'x':[sp.Matrix([[1,1],[1,1]])/2,sp.Matrix([[1,-1],[-1,1]])/2]}
    measured=[q for q,a in enumerate(layer['axes']) if a]
    out=[]
    for h in product(range(2),repeat=len(measured)):
        result=sp.ones(1,1);values=dict(zip(measured,h,strict=True))
        for q in reversed(range(width)):
            result=sp.kronecker_product(result,local[layer['axes'][q]][values[q]] if q in values else sp.eye(2))
        out.append((list(h),result))
    return out


def program_operators(width,word):
    out=[([],sp.eye(1<<width))]
    for layer in word:
        out=[(h+[r],clean(B*A)) for h,A in out for r,B in layer_operators(width,layer)]
    return out


def costs(word):
    return dict(depth=len(word),gate_depth=sum(l['kind']=='gates' for l in word),
        gates=sum(len(l['gates']) for l in word if l['kind']=='gates'),
        t_count=sum(g['name'] in ('t','tdg') for l in word if l['kind']=='gates' for g in l['gates']),
        t_depth=sum(any(g['name'] in ('t','tdg') for g in l['gates']) for l in word if l['kind']=='gates'),
        measurement_rounds=sum(l['kind']=='measure' for l in word))


def output_ops(width,out):
    rest=[q for q in range(width) if q not in out]
    def embed(a,b):return sum(((a>>j)&1)<<q for j,q in enumerate(out))+sum(((b>>j)&1)<<q for j,q in enumerate(rest))
    return [sp.Matrix(1<<len(out),1<<width,lambda a,j:sp.Integer(j==embed(a,b))) for b in range(1<<len(rest))]


def bounded_cases():
    inputs=states();by_ancilla=[]
    for ancillas in range(2):
        width=1+ancillas;layers=gate_layers(width)+measurement_layers(width);words=[[]]+[[l] for l in layers]
        prep=sp.zeros(1<<width,2);prep[0,0]=prep[1,1]=1
        subsets=[list(s) for k in range(width+1) for s in combinations(range(width),k)];rows=[]
        for word in words:
            hs=program_operators(width,word);M=Instrument([[A] for h,A in hs]);runs=[]
            laws=[]
            for source in inputs:
                P=read_matrix(source['density']);full=prep*P*prep.conjugate().T
                B=[M.branch(i,full) for i in range(len(hs))];law=[sp.trace(Q) for Q in B];laws.append(law)
                outputs=[]
                for out in subsets:
                    # Entire realized operators include ancilla preparation and rectangular trace.
                    N=Instrument([[T*A*prep for T in output_ops(width,out)] for _,A in hs])
                    outputs.append(dict(wires=out,branches=[matrix(N.branch(i,P)) for i in range(len(hs))],
                        recorded=matrix(N.recorded(P))))
                runs.append(dict(source=source['name'],prepared=matrix(full),branches=[matrix(Q) for Q in B],
                    probabilities=[scalar(p) for p in law],outputs=outputs))
            codes=[]
            for mask in range(1<<len(hs)):
                codes.append(dict(mask=mask,probability_one=[scalar(sum(p for j,p in enumerate(law) if mask>>j&1)) for law in laws]))
            reference_outputs=[]
            for out in subsets:
                N=Instrument([[T*A*prep for T in output_ops(width,out)] for _,A in hs])
                operators=[sp.kronecker_product(sp.eye(2),A) for A in N.recorded_ops()]
                Q=clean(sum((A*bell_matrix(2)*A.conjugate().T for A in operators),sp.zeros(2*len(hs)*(1<<len(out)))))
                reference_outputs.append(dict(wires=out,density=matrix(Q)))
            rows.append(dict(word=word,costs=costs(word),reference_outputs=reference_outputs,histories=[h for h,A in hs],
                operators=[matrix(A) for h,A in hs],runs=runs,all_classical_maps=codes))
        by_ancilla.append(dict(ancillas=ancillas,width=width,preparation=matrix(prep),outputs=subsets,
            layers=layers,words=rows,code_count=sum(len(row['all_classical_maps'])*len(subsets) for row in rows)))
    return inputs,by_ancilla


def terminal_cases():
    rows=[]
    for spec in specs():
        n,m,k=spec['n'],spec['m'],spec['k'];forward=[g for step in spec['schedule'] for g in step['gates']]
        inverse=[dict(name=INVERSE[g['name']],wires=g['wires']) for g in reversed(forward)]
        word=[dict(kind='gates',gates=[g]) for g in inverse]+[dict(kind='measure',axes=['z']*n)]
        operators=program_operators(n,word);M=Instrument([[A] for h,A in operators]);runs=[]
        decode=[sum((bit<<q) for q,bit in enumerate(h[-1][:m])) for h,A in operators]
        for d,f in product(range(1<<m),range(1<<k)):
            s=initial_state(DenseState,n=n,m=m,k=k,diary=d,formation=f)
            for g in forward:s.gate(g['name'],*g['wires'])
            P=s.density(range(n));B=[M.branch(i,P) for i in range(len(operators))];law=[sp.trace(Q) for Q in B]
            returned=[sum(p for p,label in zip(law,decode,strict=True) if label==r) for r in range(1<<m)]
            if returned!=[sp.Integer(r==d) for r in range(1<<m)]:raise AssertionError('terminal decoder not uniform')
            runs.append(dict(diary=d,formation=f,radiation=matrix(P),branches=[matrix(Q) for Q in B],
                probabilities=[scalar(p) for p in law],returned=[scalar(p) for p in returned]))
        rows.append(dict(spec=spec,compiled_word=forward,inverse=inverse,program=word,costs=costs(word),
            ancillas=0,output=[],histories=[h for h,A in operators],operators=[matrix(A) for h,A in operators],decode=decode,runs=runs))
    return rows


def correlated_cases():
    bell=bell_matrix(2);S=gate_unitary(2,dict(name='s',wires=[0]));basis=sp.zeros(4);basis[1,1]=1
    inputs=[dict(name='bell',density=matrix(bell)),dict(name='phase_bell',density=matrix(S*bell*S.conjugate().T)),
        dict(name='mixed_entangled',density=matrix((bell+basis)/2))]
    cases=[]
    words=[[l] for l in measurement_layers(2)]+[
        [dict(kind='gates',gates=[dict(name='t',wires=[0]),dict(name='h',wires=[1])]),
         dict(kind='gates',gates=[dict(name='cx',wires=[0,1])]),dict(kind='measure',axes=['x','z'])]]
    for word in words:
        hs=program_operators(2,word);M=Instrument([[A] for _,A in hs]);runs=[]
        for source in inputs:
            P=read_matrix(source['density']);B=[M.branch(j,P) for j in range(len(hs))]
            runs.append(dict(source=source['name'],branches=[matrix(Q) for Q in B],
                probabilities=[scalar(sp.trace(Q)) for Q in B],recorded=matrix(M.recorded(P))))
        cases.append(dict(word=word,costs=costs(word),histories=[h for h,A in hs],operators=[matrix(A) for h,A in hs],runs=runs))
    return dict(inputs=inputs,cases=cases)


def build_models():
    inputs,cases=bounded_cases()
    return dict(schema_version=1,scope='Finite fixed multiwire programs; complete one-physical-wire ancilla<=1 depth<=1 placements/layers/outputs/free-bit-readouts; original finite Clifford terminal decoder upper bounds. No adaptive coverage or optimal multiwire depth claim.',
        convention=dict(physical_width=1,ancilla_cap=1,total_instruction_depth_bound=1,
            alphabet=list(NAMES)+['cx'],connectivity='all-to-all',gate_layers='nonempty disjoint primitive supports',
            measurement_layers='nonempty local X/Z products; idle has Unit outcome',
            adaptive=False,retain_full_history=True,classical_postprocessing='all maps, free',
            output_selection='all subsets; remaining quantum wires traced',
            basis='wire 0 least significant; chronological history with measured wires ascending'),
        inputs=inputs,bounded=cases,correlated=correlated_cases(),terminal=terminal_cases())
