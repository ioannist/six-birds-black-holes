"""Exact recorded Kraus instruments, chronological programs and original sources."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import sympy as sp
from .recovery import matrix,scalar
from .classical_adequacy import read_matrix
from .circuits import DenseState,initial_state
from .coherent import specs,bell_matrix
ROOT=Path(__file__).resolve().parents[2]


def clean(P):return P.applyfunc(sp.simplify)


@dataclass
class Instrument:
    ops:list

    @property
    def outcomes(self):return len(self.ops)
    @property
    def hidden(self):return len(self.ops[0])
    @property
    def input(self):return self.ops[0][0].cols
    @property
    def output(self):return self.ops[0][0].rows

    def branch(self,w,P):
        return clean(sum((A*P*A.conjugate().T for A in self.ops[w]),sp.zeros(self.output)))

    def recorded_ops(self):
        return [sp.Matrix.vstack(*[A if v==w else sp.zeros(self.output,self.input)
            for v in range(self.outcomes)]) for w,row in enumerate(self.ops) for A in row]

    def recorded(self,P):
        return clean(sum((A*P*A.conjugate().T for A in self.recorded_ops()),
            sp.zeros(self.outcomes*self.output)))

    def compose(self,N):
        if self.output!=N.input:raise ValueError('instrument dimensions')
        return Instrument([[B*A for A in row for B in other] for row in self.ops for other in N.ops])


def instrument_specs():
    I=sp.eye(2);X=sp.Matrix([[0,1],[1,0]]);Y=sp.Matrix([[0,-sp.I],[sp.I,0]]);Z=sp.diag(1,-1)
    return dict(z=Instrument([[(I+Z)/2],[(I-Z)/2]]),x=Instrument([[(I+X)/2],[(I-X)/2]]),
        y=Instrument([[(I+Y)/2],[(I-Y)/2]]),
        hidden=Instrument([[I/2,Z/2],[X/sp.sqrt(2),sp.zeros(2)]]),
        read_z=Instrument([[sp.Matrix([[1,0]])],[sp.Matrix([[0,1]])]]),
        reset_z=Instrument([[sp.Matrix([[1,0],[0,0]])],[sp.Matrix([[0,1],[0,0]])]]))


def states():
    I=sp.eye(2);X=sp.Matrix([[0,1],[1,0]]);Y=sp.Matrix([[0,-sp.I],[sp.I,0]])
    return [dict(name='zero',density=matrix(sp.diag(1,0))),dict(name='one',density=matrix(sp.diag(0,1))),
        dict(name='plus',density=matrix((I+X)/2)),dict(name='minus',density=matrix((I-X)/2)),
        dict(name='phase_plus',density=matrix((I+Y)/2)),
        dict(name='biased_complex',density=matrix(sp.Matrix([[sp.Rational(2,3),sp.I/6],[-sp.I/6,sp.Rational(1,3)]])))]


def generic_cases():
    instruments=instrument_specs();inputs=states();out=[]
    for name,M in instruments.items():
        rows=[]
        for source in inputs:
            P=read_matrix(source['density']);B=[M.branch(w,P) for w in range(M.outcomes)]
            rows.append(dict(source=source['name'],branches=[matrix(v) for v in B],
                probabilities=[scalar(sp.trace(v)) for v in B],recorded=matrix(M.recorded(P)),
                forgotten=matrix(sum(B,sp.zeros(M.output)))))
        bell=bell_matrix(2)
        R=clean(sum((sp.kronecker_product(sp.eye(2),A)*bell*sp.kronecker_product(sp.eye(2),A).conjugate().T
            for A in M.recorded_ops()),sp.zeros(2*M.outcomes*M.output)))
        out.append(dict(name=name,input=M.input,output=M.output,outcomes=M.outcomes,hidden=M.hidden,
            operators=[[matrix(A) for A in row] for row in M.ops],cases=rows,reference_recorded=matrix(R)))
    composition=[]
    for left,M in instruments.items():
        if M.output!=2:continue
        for right,N in instruments.items():
            joint=M.compose(N);cases=[]
            for source in inputs:
                P=read_matrix(source['density']);first=M.recorded(P)
                sequential=clean(sum((sp.kronecker_product(sp.eye(M.outcomes),A)*first*
                    sp.kronecker_product(sp.eye(M.outcomes),A).conjugate().T for A in N.recorded_ops()),
                    sp.zeros(M.outcomes*N.outcomes*N.output)))
                combined=joint.recorded(P)
                if sequential!=combined:raise AssertionError('wrong chronological recorded composition')
                cases.append(dict(source=source['name'],recorded=matrix(combined),sequential=matrix(sequential),
                    probabilities=[scalar(sp.trace(joint.branch(w,P))) for w in range(joint.outcomes)]))
            composition.append(dict(first=left,second=right,cases=cases))
    return inputs,out,composition


def programs():
    primitives=instrument_specs();source=[]
    for d in range(2):
        s=initial_state(DenseState,n=1,m=1,k=0,diary=d)
        s.gate('h',0);source.append(s.density([0]))
    words=[]
    for depth in range(4):
        for w in product(['z','x'],repeat=depth):
            histories=list(product(range(2),repeat=depth));operators=[]
            for h in histories:
                A=sp.eye(2)
                for a,b in zip(w,h,strict=True):A=primitives[a].ops[b][0]*A
                operators.append(clean(A))
            M=Instrument([[A] for A in operators]);laws=[];runs=[]
            for P in source:
                B=[M.branch(h,P) for h in range(len(histories))];law=[sp.trace(v) for v in B];laws.append(law)
                runs.append(dict(branches=[matrix(v) for v in B],probabilities=[scalar(p) for p in law],
                    recorded=matrix(M.recorded(P))))
            codes=[]
            for mask in range(1<<len(histories)):
                returned=[sum(p for j,p in enumerate(law) if mask>>j&1) for law in laws]
                codes.append(dict(mask=mask,probability_one=[scalar(p) for p in returned],success=returned==[0,1]))
            words.append(dict(word=list(w),rounds=depth,histories=[list(h) for h in histories],
                operators=[matrix(A) for A in operators],runs=runs,codes=codes))
    return dict(source=dict(n=1,m=1,k=0,schedule=[dict(gates=[dict(name='h',wires=[0])],emitted=0)],
        densities=[matrix(P) for P in source]),convention=dict(width=1,ancillas=0,alphabet=['z','x'],
        adaptive=False,retain_full_history=True,classical_postprocessing='all maps, free',currency='serial primitive Pauli measurement rounds',
        exhaustive_bound=3),words=words,minimum_rounds=1)


def primary_returns():
    prior=json.loads((ROOT/'certificates/classical_adequacy_v1/models.json').read_text());out=[]
    for spec,fixture in zip(specs(),prior['fixtures'],strict=True):
        n,m,k=spec['n'],spec['m'],spec['k'];rows=[]
        sources={(d,f):initial_state(DenseState,n=n,m=m,k=k,diary=d,formation=f)
            for d in range(1<<m) for f in range(1<<k)}
        for t,clock in enumerate(fixture['clocks']):
            for cell in clock['cuts']:
                if not cell['operational']:continue
                effects=[read_matrix(E) for E in cell['decoder']['effects']]+[read_matrix(cell['decoder']['failure'])]
                M=Instrument([[E] for E in effects]);runs=[]
                for (d,f),s in sorted(sources.items()):
                    P=s.density(cell['access']);B=[M.branch(w,P) for w in range(len(effects))]
                    if B[d]!=P or any(V!=sp.zeros(P.rows) for w,V in enumerate(B) if w!=d):
                        raise AssertionError('original source not retained by its projective instrument')
                    runs.append(dict(diary=d,formation=f,branches=[matrix(V) for V in B],probabilities=[scalar(sp.trace(V)) for V in B]))
                rows.append(dict(time=t,interior=cell['interior'],access=cell['access'],outcomes=list(range(1<<m))+['none'],
                    effects=[matrix(E) for E in effects],runs=runs))
            if t<n:
                for gate in spec['schedule'][t]['gates']:
                    for s in sources.values():s.gate(gate['name'],*gate['wires'])
        out.append(dict(spec=spec,cells=rows))
    return out


def xor_control():
    z=instrument_specs()['z'];I=sp.eye(2)
    first=Instrument([[sp.kronecker_product(z.ops[b][0],I)] for b in range(2)])
    second=Instrument([[sp.kronecker_product(I,z.ops[b][0])] for b in range(2)])
    joint=first.compose(second);rows=[]
    for a,b in product(range(2),repeat=2):
        P=sp.zeros(4);P[2*a+b,2*a+b]=1
        rows.append(dict(input=[a,b],target=a^b,joint_probabilities=[scalar(sp.trace(joint.branch(w,P))) for w in range(4)]))
    return dict(first=[matrix(v[0]) for v in first.ops],second=[matrix(v[0]) for v in second.ops],rows=rows,
        first_split=[[0,0],[0,1]],second_split=[[0,0],[1,0]],joint_decode=[0,1,1,0],
        scope='Compatible two-wire classical joint-record control, not an F37 universal exclusion or a gate-depth bound.')


def build_models():
    inputs,instruments,composition=generic_cases()
    return dict(schema_version=1,scope='Finite complete recorded instruments, actual sequential continuation, original nondisturbing diary records and fixed ZX program/free-readout minimum.',
        inputs=inputs,instruments=instruments,composition=composition,programs=programs(),primary=primary_returns(),xor=xor_control())
