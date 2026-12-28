#!/usr/bin/env python3
"""Independent entry-contraction/sequential-branch/signed-source instrument check.

Does not import the producer or its Instrument, channel or program interpreters.
The signed stabilizer implementation supplies original physical preparations.
"""
import hashlib
import json
import sys
from itertools import combinations,product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import (read_matrix,scalar,require,expected_specs,initial_sources,
    full_stabilizer_density,reduced,StabilizerState)


def clean(P):return P.applyfunc(sp.simplify)


def fixed_instruments():
    one=sp.eye(2);x=sp.Matrix([[0,1],[1,0]]);y=sp.Matrix([[0,-sp.I],[sp.I,0]]);z=sp.diag(1,-1)
    return {'z':[[sp.diag(1,0)],[sp.diag(0,1)]],
        'x':[[(one+x)/2],[(one-x)/2]],'y':[[(one+y)/2],[(one-y)/2]],
        'hidden':[[one/2,z/2],[x/sp.sqrt(2),sp.zeros(2)]],
        'read_z':[[sp.Matrix([[1,0]])],[sp.Matrix([[0,1]])]],
        'reset_z':[[sp.Matrix([[1,0],[0,0]])],[sp.Matrix([[0,1],[0,0]])]]}


def fixed_inputs():
    return {'zero':sp.diag(1,0),'one':sp.diag(0,1),
        'plus':sp.Matrix([[1,1],[1,1]])/2,'minus':sp.Matrix([[1,-1],[-1,1]])/2,
        'phase_plus':sp.Matrix([[1,-sp.I],[sp.I,1]])/2,
        'biased_complex':sp.Matrix([[sp.Rational(2,3),sp.I/6],[-sp.I/6,sp.Rational(1,3)]])}


def update(ops,P):
    """Direct entry contraction, with the adjoint's conjugation explicit."""
    out=ops[0].rows;inp=P.rows
    return sp.Matrix(out,out,lambda i,j:sp.simplify(sum(
        A[i,r]*P[r,s]*sp.conjugate(A[j,s]) for A in ops for r in range(inp) for s in range(inp))))


def blocks(parts):return sp.diag(*parts)


def check_operator_family(row,ops):
    o,i=ops[0][0].shape;w=len(ops);k=len(ops[0])
    require((row['input'],row['output'],row['outcomes'],row['hidden'])==(i,o,w,k),'physical input/output and visible/hidden index dimensions')
    require(len(row['operators'])==w and all(len(r)==k for r in row['operators']),'all visible and private Kraus operators')
    for claimed,expected in zip(row['operators'],ops,strict=True):
        for A,B in zip(claimed,expected,strict=True):require(read_matrix(A,o,i)==B,'fixed actual instrument operators')
    require(clean(sum((A.conjugate().T*A for r in ops for A in r),sp.zeros(i)))==sp.eye(i),'total physical completeness')


def check_instrument(row,ops,inputs):
    check_operator_family(row,ops);o=ops[0][0].rows;w=len(ops)
    require(len(row['cases'])==len(inputs),'complete source coverage')
    zeros=0
    for case,(name,P) in zip(row['cases'],inputs.items(),strict=True):
        require(case['source']==name,'original generic source binding')
        B=[update(r,P) for r in ops];prob=[sp.trace(V) for V in B]
        require(len(case['branches'])==w and len(case['probabilities'])==w,'all outcomes including zero branches')
        for raw,p,V,q in zip(case['branches'],case['probabilities'],B,prob,strict=True):
            require(read_matrix(raw,o,o)==V and scalar(p)==q,'actual unnormalized branch and trace probability')
            require(V==V.conjugate().T and all(e>=0 for e in V.eigenvals()) and q>=0,'positive branches and nonnegative mass')
            if q==0:require(V==sp.zeros(o),'zero probability is the zero branch');zeros+=1
        require(sum(prob)==1,'total outcome law')
        R=read_matrix(case['recorded'],w*o,w*o)
        require(R==blocks(B),'visible classical blocks and private Kraus summation')
        forgotten=sp.Matrix(o,o,lambda a,b:sum(R[j*o+a,j*o+b] for j in range(w)))
        require(read_matrix(case['forgotten'],o,o)==forgotten==sum(B,sp.zeros(o)),'actual record-forgetting marginal')
    # Independent Bell block contraction: input Bell block P_rs=|r><s|/2.
    ref=sp.zeros(2*w*o)
    for r,s in product(range(2),repeat=2):
        E=sp.zeros(2);E[r,s]=sp.Rational(1,2)
        ref[r*w*o:(r+1)*w*o,s*w*o:(s+1)*w*o]=blocks([update(A,E) for A in ops])
    require(read_matrix(row['reference_recorded'],2*w*o,2*w*o)==ref,'untouched external reference and outcome/output chart')
    marginal=sp.Matrix(2,2,lambda r,s:sum(ref[r*w*o+a,s*w*o+a] for a in range(w*o)))
    require(marginal==sp.eye(2)/2,'complete channel preserves the external reference marginal')
    return zeros


def check_composition(row,M,N,inputs):
    require(len(row['cases'])==len(inputs),'all sequential input sources')
    o=N[0][0].rows;w=len(M);v=len(N)
    for case,(name,P) in zip(row['cases'],inputs.items(),strict=True):
        require(case['source']==name,'composition original source')
        first=[update(r,P) for r in M]
        B=[update(r,Q) for Q in first for r in N];prob=[sp.trace(Q) for Q in B]
        R=blocks(B)
        require(read_matrix(case['recorded'],w*v*o,w*v*o)==R,'combined channel equals recursive actual branch evolution')
        require(read_matrix(case['sequential'],w*v*o,w*v*o)==R,'physical continuation retains both visible records')
        require(len(case['probabilities'])==w*v and [scalar(p) for p in case['probabilities']]==prob,'ordered joint outcome law')
        require([sum(prob[a*v:(a+1)*v]) for a in range(w)]==[sp.trace(Q) for Q in first],'continuation preserves the first outcome law')
        require(sum(prob)==1 and all(p>=0 for p in prob),'sequential normalization')


def program_sources(source):
    require({k:source[k] for k in ('n','m','k','schedule')}==dict(n=1,m=1,k=0,
        schedule=[dict(gates=[dict(name='h',wires=[0])],emitted=0)]),'actual legal emitted Hadamard diary source')
    out=[]
    require(len(source['densities'])==2,'both original diary inputs')
    for d,raw in enumerate(source['densities']):
        s=StabilizerState(1)
        if d:s.gate('x',0)
        s.gate('h',0);P=full_stabilizer_density(s)
        require(read_matrix(raw,2,2)==P,'original signed-source physical return');out.append(P)
    return out


def check_word(row,word,sources,primitives):
    histories=list(product(range(2),repeat=len(word)))
    require(row['word']==list(word) and type(row['rounds']) is int and row['rounds']==len(word),'fixed chronological word and charged rounds')
    require(row['histories']==[list(h) for h in histories],'every full chronological history, including zero branches')
    require(len(row['operators'])==len(histories) and len(row['runs'])==2,'program operator and original source coverage')
    # Independent recursion through states, rather than the producer's word operator.
    laws=[]
    for P,run in zip(sources,row['runs'],strict=True):
        B=[P]
        for a in word:B=[update(ops,Q) for Q in B for ops in primitives[a]]
        law=[sp.trace(Q) for Q in B];laws.append(law)
        require(len(run['branches'])==len(histories) and len(run['probabilities'])==len(histories),'every program branch')
        require([read_matrix(Q,2,2) for Q in run['branches']]==B,'actual chronological state updates')
        require([scalar(q) for q in run['probabilities']]==law and sum(law)==1,'actual program law')
        require(read_matrix(run['recorded'],2*len(histories),2*len(histories))==blocks(B),'actual full history recorded state')
    # Independently check word channels on all matrix units, not just diary inputs.
    ops=[read_matrix(A,2,2) for A in row['operators']]
    for h,A in zip(histories,ops,strict=True):
        expected=sp.eye(2)
        for axis,b in zip(reversed(word),reversed(h),strict=True):expected=expected*primitives[axis][b][0]
        require(clean(A-expected)==sp.zeros(2),'chronological whole-program Kraus operator')
    require(clean(sum((A.conjugate().T*A for A in ops),sp.zeros(2)))==sp.eye(2),'complete history instrument')
    code_count=1<<len(histories)
    require(len(row['codes'])==code_count,'all arbitrary free classical maps of the complete history')
    successes=0
    for mask,code in enumerate(row['codes']):
        require(type(code['mask']) is int and code['mask']==mask,'each free postprocessor exactly once')
        probs=[sum(p for j,p in enumerate(law) if (mask>>j)&1) for law in laws]
        success=probs==[0,1]
        require(len(code['probability_one'])==2 and [scalar(q) for q in code['probability_one']]==probs,'actual pushed-forward classical law')
        require(type(code['success']) is bool and code['success']==success,'same-language diary decoding')
        successes+=int(success)
    return code_count,successes


def check_programs(data):
    require(data['convention']==dict(width=1,ancillas=0,alphabet=['z','x'],adaptive=False,
        retain_full_history=True,classical_postprocessing='all maps, free',
        currency='serial primitive Pauli measurement rounds',exhaustive_bound=3),'declared program and resource language')
    sources=program_sources(data['source']);primitives=fixed_instruments()
    words=[w for k in range(4) for w in product(('z','x'),repeat=k)]
    require(len(data['words'])==len(words),'all bounded finite ZX words')
    counts=dict(words=0,codes=0,successful_codes=0);successful_rounds=[]
    for row,w in zip(data['words'],words,strict=True):
        codes,success=check_word(row,w,sources,primitives)
        counts['words']+=1;counts['codes']+=codes;counts['successful_codes']+=success
        if success:successful_rounds.append(len(w))
    require(type(data['minimum_rounds']) is int and data['minimum_rounds']==min(successful_rounds)==1,'actual first nonzero measurement minimum with all free classical maps')
    return counts


def check_primary(data,spec,prior):
    require(data['spec']==spec,'frozen original evaporation source')
    n,m,k=spec['n'],spec['m'],spec['k'];_,_,states=initial_sources(spec)
    require(prior['spec']==spec,'prior physical decoder source match')
    active=list(range(n));radiation=[];expected=[];count=0
    for t in range(n+1):
        source={p:full_stabilizer_density(s) for p,s in states.items()}
        subsets=[list(I) for size in range(len(active)+1) for I in combinations(active,size)]
        old=prior['clocks'][t]['cuts']
        require(len(old)==len(subsets),'prior complete legal subsets')
        for oldcell,interior in zip(old,subsets,strict=True):
            access=sorted(set(radiation)|set(interior));a=1<<len(access)
            require(oldcell['interior']==interior and oldcell['access']==access,'physical decoder bound to actual cut')
            inputs={p:reduced(P,access,n) for p,P in source.items()}
            av=[sum((inputs[d,f] for f in range(1<<k)),sp.zeros(a))/(1<<k) for d in range(1<<m)]
            success=all(A*B==sp.zeros(a) for A,B in combinations(av,2))
            require(type(oldcell['operational']) is bool and oldcell['operational']==success,'independently reconstructed class orthogonality')
            if not success:continue
            expected.append((t,interior,access,inputs,oldcell))
        if t<n:
            for gate in spec['schedule'][t]['gates']:
                require(set(gate['wires'])<=set(active),'physical legal gates, reference/environment inaccessible')
                for s in states.values():s.gate(gate['name'],*gate['wires'])
            q=spec['schedule'][t]['emitted'];require(q in active,'legal emission');active.remove(q);radiation.append(q)
    require(len(data['cells'])==len(expected),'every successful original selected cell')
    for cell,(t,interior,access,inputs,oldcell) in zip(data['cells'],expected,strict=True):
        require(cell['time']==t and cell['interior']==interior and cell['access']==access,'original instrument time/cut binding')
        d=1<<m;a=1<<len(access)
        require(cell['outcomes']==list(range(d))+['none'],'explicit complete diary record plus unused outcome')
        require(len(cell['effects'])==d+1,'all physical projective effects')
        E=[read_matrix(Q,a,a) for Q in cell['effects']]
        old=oldcell['decoder'];require(cell['effects']==old['effects']+[old['failure']],'same original physical measurement witness')
        require(all(Q==Q.conjugate().T and Q*Q==Q for Q in E) and sum(E,sp.zeros(a))==sp.eye(a),'complete positive projective instrument, without postselection')
        require(len(cell['runs'])==len(inputs),'every original diary and unknown formation input')
        for run,((q,f),P) in zip(cell['runs'],inputs.items(),strict=True):
            require((run['diary'],run['formation'])==(q,f),'original conditioned source labels')
            B=[Q*P*Q for Q in E];probs=[sp.trace(Q) for Q in B]
            require(len(run['branches'])==d+1 and [read_matrix(Q,a,a) for Q in run['branches']]==B,'actual physical source branch update')
            require(len(run['probabilities'])==d+1 and [scalar(p) for p in run['probabilities']]==probs,'actual projective source probabilities')
            require(B[q]==P and all(Q==sp.zeros(a) for j,Q in enumerate(B) if j!=q),'source-level nondisturbance and exact diary record uniformly over formation')
            count+=1
    return dict(primary_cells=len(expected),primary_runs=count)


def check_xor(data):
    z=fixed_instruments()['z'];one=sp.eye(2)
    M=[sp.kronecker_product(row[0],one) for row in z]
    N=[sp.kronecker_product(one,row[0]) for row in z]
    require(len(data['first'])==2 and len(data['second'])==2,'two complete compatible local tests')
    require([read_matrix(Q,4,4) for Q in data['first']]==M and [read_matrix(Q,4,4) for Q in data['second']]==N,'actual disjoint physical projectors')
    require(all(A*B==B*A for A in M for B in N),'algebraic compatibility')
    for i,j in product(range(4),repeat=2):
        E=sp.zeros(4);E[i,j]=1
        require(all(update([B],update([A],E))==update([A],update([B],E)) for A in M for B in N),'joint channel compatibility on every matrix unit')
    require(len(data['rows'])==4 and data['joint_decode']==[0,1,1,0],'complete joint readout')
    probs={}
    for row,(a,b) in zip(data['rows'],product(range(2),repeat=2),strict=True):
        require(row['input']==[a,b] and row['target']==a^b,'actual two-wire source and XOR target')
        P=sp.zeros(4);P[2*a+b,2*a+b]=1
        law=[sp.trace(update([B],update([A],P))) for A in M for B in N]
        require(len(row['joint_probabilities'])==4 and [scalar(q) for q in row['joint_probabilities']]==law,'physical compatible joint outcome distribution')
        require(sum(p for p,y in zip(law,data['joint_decode'],strict=True) if y)==a^b,'physical joint record returns XOR')
        probs[a,b]=law
    for name,index in [('first_split',0),('second_split',1)]:
        require(data[name]==([[0,0],[0,1]] if index==0 else [[0,0],[1,0]]),'declared realizable individual-record split')
        p,q=map(tuple,data[name]);left=probs[p];right=probs[q]
        marginal=lambda law:[sum(law[2*a+b] for a,b in product(range(2),repeat=2) if (a,b)[index]==r) for r in range(2)]
        require(marginal(left)==marginal(right) and (p[0]^p[1])!=(q[0]^q[1]),'same individual record, different returned target')
    require(data['scope']=='Compatible two-wire classical joint-record control, not an F37 universal exclusion or a gate-depth bound.','scope of the joint countercontrol')


def check_payload(data):
    require(data['schema_version']==1,'recorded instrument schema')
    inputs=fixed_inputs();primitives=fixed_instruments()
    require(len(data['inputs'])==len(inputs),'fixed generic input coverage')
    for row,(name,P) in zip(data['inputs'],inputs.items(),strict=True):
        require(row['name']==name and read_matrix(row['density'],2,2)==P,'fixed complex physical input')
    require(len(data['instruments'])==len(primitives),'complete instrument fixtures')
    zeros=0
    for row,(name,ops) in zip(data['instruments'],primitives.items(),strict=True):
        require(row['name']==name,'fixed instrument name');zeros+=check_instrument(row,ops,inputs)
    pairs=[(a,b) for a,M in primitives.items() if M[0][0].rows==2 for b in primitives]
    require(len(data['composition'])==len(pairs),'all type-compatible ordered compositions')
    for row,(a,b) in zip(data['composition'],pairs,strict=True):
        require((row['first'],row['second'])==(a,b),'ordered physical continuation');check_composition(row,primitives[a],primitives[b],inputs)
    totals=dict(instruments=len(primitives),instrument_cases=len(inputs)*len(primitives),zero_branches=zeros,
        compositions=len(pairs),composition_cases=len(pairs)*len(inputs))
    totals.update(check_programs(data['programs']));specs=expected_specs()
    prior=json.loads((ROOT/'certificates/classical_adequacy_v1/models.json').read_text())['fixtures']
    require(len(data['primary'])==len(specs)==len(prior),'all original physical families')
    totals.update(primary_cells=0,primary_runs=0)
    for row,spec,old in zip(data['primary'],specs,prior,strict=True):
        for key,value in check_primary(row,spec,old).items():totals[key]+=value
    check_xor(data['xor']);totals['xor_sources']=4
    return totals


def main():
    base=ROOT/'certificates/recorded_instruments_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ('sources','artifacts'):
        for name,digest in manifest[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'instrument source/artifact provenance')
    data=json.loads((base/'models.json').read_text())
    print('PASS independent recorded-instrument/continuation/signed-source/program check:',json.dumps(check_payload(data),sort_keys=True),flush=True)
if __name__=='__main__':main()
