#!/usr/bin/env python3
"""Independent finite-mask coverage, entrywise gates, recursive branches and signed sources."""
import hashlib,json,sys
from itertools import product,combinations
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import read_matrix,scalar,require,expected_specs,initial_sources,full_stabilizer_density,reduced
from check_recorded_instrument_models import fixed_inputs,update

NAMES=['h','s','sdg','x','z','t','tdg']


def clean(P):return P.applyfunc(lambda z:sp.expand(sp.simplify(z)))


def fixed_atoms(n):
    return [dict(name=g,wires=[q]) for g in NAMES for q in range(n)]+[
        dict(name='cx',wires=[q,r]) for q in range(n) for r in range(n) if q!=r]


def fixed_layers(n):
    atoms=fixed_atoms(n);valid=[]
    # Check the entire power set independently of the producer's size cut.
    for mask in range(1,1<<len(atoms)):
        indices=[j for j in range(len(atoms)) if mask>>j&1]
        used=[q for j in indices for q in atoms[j]['wires']]
        if len(used)==len(set(used)):valid.append(indices)
    gates=[dict(kind='gates',gates=[atoms[j] for j in idx]) for idx in sorted(valid,key=lambda x:(len(x),x))]
    measured=[dict(kind='measure',axes=list(a)) for a in product([None,'z','x'],repeat=n) if any(a)]
    return gates+measured


def gate_matrix(n,g):
    name=g['name'];wires=g['wires']
    require(name in NAMES+['cx'],'finite primitive gate alphabet')
    require(len(wires)==(2 if name=='cx' else 1) and len(set(wires))==len(wires) and
        all(type(q) is int and 0<=q<n for q in wires),'actual finite distinct physical placement')
    if name=='cx':
        q,r=wires
        return sp.Matrix(1<<n,1<<n,lambda i,j:int(i==(j^(((j>>q)&1)<<r))))
    local={'h':sp.Matrix([[1,1],[1,-1]])/sp.sqrt(2),'s':sp.diag(1,sp.I),'sdg':sp.diag(1,-sp.I),
        'x':sp.Matrix([[0,1],[1,0]]),'z':sp.diag(1,-1),
        't':sp.diag(1,(1+sp.I)/sp.sqrt(2)),'tdg':sp.diag(1,(1-sp.I)/sp.sqrt(2))}[name]
    q=wires[0];rest=((1<<n)-1)^(1<<q)
    return sp.Matrix(1<<n,1<<n,lambda i,j:local[(i>>q)&1,(j>>q)&1] if i&rest==j&rest else 0)


def instruction(n,layer):
    if layer['kind']=='gates':
        gates=layer['gates'];require(gates,'nonempty charged gate layer')
        require(len({json.dumps(g,sort_keys=True) for g in gates})==len(gates),'set of primitive placements')
        used=[q for g in gates for q in g['wires']]
        require(len(used)==len(set(used)),'parallel layers have disjoint actual supports')
        ops=[gate_matrix(n,g) for g in gates]
        require(all(clean(A*B-B*A)==sp.zeros(1<<n) for A,B in combinations(ops,2)),'disjoint primitive layer serialization is order independent')
        U=sp.eye(1<<n)
        for A in ops:U=A*U
        return [([],clean(U))]
    require(layer['kind']=='measure' and len(layer['axes'])==n,'declared local measurement layer')
    axes=layer['axes'];require(all(a in (None,'z','x') for a in axes) and any(axes),'nonempty finite Pauli round')
    measured=[q for q,a in enumerate(axes) if a];result=[]
    for h in product(range(2),repeat=len(measured)):
        labels=dict(zip(measured,h,strict=True))
        def entry(i,j):
            factors=[]
            for q,a in enumerate(axes):
                u,v=(i>>q)&1,(j>>q)&1
                if a is None:factors.append(int(u==v))
                elif a=='z':factors.append(int(u==v==labels[q]))
                else:factors.append(sp.Rational((-1)**(labels[q]*(u+v)),2))
            return sp.prod(factors)
        result.append((list(h),sp.Matrix(1<<n,1<<n,entry)))
    require(sum((A.conjugate().T*A for _,A in result),sp.zeros(1<<n))==sp.eye(1<<n),'actual complete simultaneous local measurement')
    return result


def bill(word):
    gate=[l for l in word if l['kind']=='gates']
    return dict(depth=len(word),gate_depth=len(gate),gates=sum(len(l['gates']) for l in gate),
        t_count=sum(g['name'] in ('t','tdg') for l in gate for g in l['gates']),
        t_depth=sum(any(g['name'] in ('t','tdg') for g in l['gates']) for l in gate),
        measurement_rounds=len(word)-len(gate))


def word_semantics(n,word):
    hs=[([],sp.eye(1<<n))]
    for layer in word:hs=[(h+[r],clean(B*A)) for h,A in hs for r,B in instruction(n,layer)]
    return hs


def word_branches(n,word,P):
    # Independent state recursion instead of combined word matrices.
    branches=[P]
    for layer in word:branches=[clean(update([A],Q)) for Q in branches for _,A in instruction(n,layer)]
    return branches


def check_word_header(row,n,word):
    require(row['word']==word and row['costs']==bill(word),'same instruction word and six separate currencies')
    hs=word_semantics(n,word)
    require(row['histories']==[h for h,A in hs],'all chronological histories, including idle Unit and zero branches')
    require(len(row['operators'])==len(hs),'all whole-program operators')
    for raw,(_,A) in zip(row['operators'],hs,strict=True):require(read_matrix(raw,1<<n,1<<n)==A,'actual placed/layer chronological operator')
    return hs


def check_bound_word(row,n,word,inputs,outs,prep):
    hs=check_word_header(row,n,word);s=1<<n;require(len(row['runs'])==len(inputs),'every complex input source')
    laws=[]
    for run,(name,P) in zip(row['runs'],inputs.items(),strict=True):
        require(run['source']==name,'original one-physical-wire input binding')
        initial=prep*P*prep.conjugate().T
        require(read_matrix(run['prepared'],s,s)==initial,'actual zero ancillas appended without observing input')
        B=word_branches(n,word,initial);law=[sp.trace(Q) for Q in B];laws.append(law)
        require(len(run['branches'])==len(hs) and [read_matrix(Q,s,s) for Q in run['branches']]==B,'actual successive program branches')
        require(len(run['probabilities'])==len(hs) and [scalar(q) for q in run['probabilities']]==law,'full retained-history probability law')
        require(sum(law)==1 and all(q>=0 for q in law),'total complete program')
        require(len(run['outputs'])==len(outs),'every declared output subset, including empty/full')
        for out,wires in zip(run['outputs'],outs,strict=True):
            require(out['wires']==wires,'selected physical/ancilla output coordinates')
            size=1<<len(wires);C=[clean(reduced(Q,wires,n)) for Q in B]
            require(len(out['branches'])==len(hs) and [read_matrix(Q,size,size) for Q in out['branches']]==C,'actual selected quantum branch with all other wires traced')
            require(read_matrix(out['recorded'],size*len(hs),size*len(hs))==sp.diag(*C),'full retained classical record/selected output density')
            require([sp.trace(Q) for Q in C]==law,'output discarding preserves the classical law')
    maps=row['all_classical_maps'];require(len(maps)==1<<len(hs),'all unrestricted classical functions of the full history')
    for mask,code in enumerate(maps):
        require(type(code['mask']) is int and code['mask']==mask,'each free map exactly once')
        expected=[sum(q for j,q in enumerate(law) if mask>>j&1) for law in laws]
        require(len(code['probability_one'])==len(inputs) and [scalar(q) for q in code['probability_one']]==expected,'actual free classical postprocessor pushforward')
    require(len(row['reference_outputs'])==len(outs),'all untouched Bell reference output charts')
    for ref,wires in zip(row['reference_outputs'],outs,strict=True):
        require(ref['wires']==wires,'reference/selected output binding')
        size=1<<len(wires);blocksize=size*len(hs);R=sp.zeros(2*blocksize)
        for a,b in product(range(2),repeat=2):
            E=sp.zeros(2);E[a,b]=sp.Rational(1,2)
            B=word_branches(n,word,prep*E*prep.conjugate().T)
            C=[clean(reduced(Q,wires,n)) for Q in B]
            R[a*blocksize:(a+1)*blocksize,b*blocksize:(b+1)*blocksize]=sp.diag(*C)
        require(read_matrix(ref['density'],2*blocksize,2*blocksize)==R,'actual untouched external reference through ancilla/program/output channels')
        marginal=sp.Matrix(2,2,lambda a,b:sum(R[a*blocksize+j,b*blocksize+j] for j in range(blocksize)))
        require(marginal==sp.eye(2)/2,'complete realized program preserves external reference marginal')
    return len(maps)*len(outs)


def check_bounded(row,a,inputs):
    n=1+a;s=1<<n
    require(row['ancillas']==a and row['width']==n,'fixed physical width plus charged fresh ancillas')
    prep=sp.Matrix(s,2,lambda i,j:int(i==j));require(read_matrix(row['preparation'],s,2)==prep,'actual rectangular zero-ancilla isometry')
    require(prep.conjugate().T*prep==sp.eye(2),'preparation total completeness')
    outs=[list(I) for k in range(n+1) for I in combinations(range(n),k)]
    require(row['outputs']==outs,'complete quantum output subset class')
    layers=fixed_layers(n);require(row['layers']==layers,'complete all-placement disjoint layer language')
    words=[[]]+[[l] for l in layers];require(len(row['words'])==len(words),'all words up to depth one')
    total=0
    for data,w in zip(row['words'],words,strict=True):total+=check_bound_word(data,n,w,inputs,outs,prep)
    require(type(row['code_count']) is int and row['code_count']==total,'all ancilla/program/output/free-readout code choices')
    return dict(bounded_words=len(words),codes=total,word_source_cases=len(words)*len(inputs),reference_output_cases=len(words)*len(outs))


def entangled_inputs():
    b=sp.Matrix([1,0,0,1])/sp.sqrt(2);y=sp.Matrix([1,0,0,sp.I])/sp.sqrt(2);e=sp.zeros(4);e[1,1]=1
    B=b*b.conjugate().T
    return {'bell':B,'phase_bell':y*y.conjugate().T,'mixed_entangled':(B+e)/2}


def check_correlated(data):
    inputs=entangled_inputs();require(len(data['inputs'])==3,'entangled and mixed-entangled sources')
    for row,(name,P) in zip(data['inputs'],inputs.items(),strict=True):
        require(row['name']==name and read_matrix(row['density'],4,4)==P,'actual correlated source density')
    words=[[l] for l in fixed_layers(2) if l['kind']=='measure']+[
        [dict(kind='gates',gates=[dict(name='t',wires=[0]),dict(name='h',wires=[1])]),
         dict(kind='gates',gates=[dict(name='cx',wires=[0,1])]),dict(kind='measure',axes=['x','z'])]]
    require(len(data['cases'])==len(words),'complete entangled local-pattern and continuation cases')
    for row,w in zip(data['cases'],words,strict=True):
        hs=check_word_header(row,2,w);require(len(row['runs'])==3,'every correlated input')
        for run,(name,P) in zip(row['runs'],inputs.items(),strict=True):
            require(run['source']==name,'correlated input binding');B=word_branches(2,w,P)
            require(len(run['branches'])==len(hs) and [read_matrix(Q,4,4) for Q in run['branches']]==B,'entangled joint instrument continuation')
            require(len(run['probabilities'])==len(hs) and [scalar(q) for q in run['probabilities']]==[sp.trace(Q) for Q in B],'actual correlated joint probabilities')
            require(read_matrix(run['recorded'],4*len(hs),4*len(hs))==sp.diag(*B),'actual correlated retained quantum/classical output')
    return dict(correlated_words=len(words),correlated_source_cases=len(words)*3)


def check_terminal(row,spec):
    require(row['spec']==spec,'fixed original finite Clifford schedule')
    n,m,k=spec['n'],spec['m'],spec['k'];forward=[g for step in spec['schedule'] for g in step['gates']]
    require(row['compiled_word']==forward,'actual physical compiler word')
    inv={'h':'h','s':'sdg','sdg':'s','x':'x','z':'z','cx':'cx'}
    inverse=[dict(name=inv[g['name']],wires=g['wires']) for g in reversed(forward)]
    require(row['inverse']==inverse,'reverse chronological inverse primitives')
    word=[dict(kind='gates',gates=[g]) for g in inverse]+[dict(kind='measure',axes=['z']*n)]
    require(row['program']==word and row['costs']==bill(word),'same-language decoder and actual separate cost upper bounds')
    require(row['ancillas']==0 and row['output']==[],'zero fresh ancillas and free quantum output discard')
    hs=word_semantics(n,word)
    require(row['histories']==[h for h,A in hs] and len(row['operators'])==len(hs),'all full original-source program histories')
    for raw,(_,A) in zip(row['operators'],hs,strict=True):require(read_matrix(raw,1<<n,1<<n)==A,'actual terminal decoder operator')
    decode=[sum(h[-1][j]<<j for j in range(m)) for h,A in hs]
    require(row['decode']==decode,'single fixed diary-only readout of full final record')
    _,_,states=initial_sources(spec);active=set(range(n))
    for step in spec['schedule']:
        for g in step['gates']:
            require(set(g['wires'])<=active,'original evaporation uses only active physical wires')
            for s in states.values():s.gate(g['name'],*g['wires'])
        require(step['emitted'] in active,'legal original emission');active.remove(step['emitted'])
    require(not active and len(row['runs'])==len(states),'full emitted radiation and all original diary/formation inputs')
    for run,((d,f),s) in zip(row['runs'],states.items(),strict=True):
        require((run['diary'],run['formation'])==(d,f),'no source-dependent decoder selection')
        P=full_stabilizer_density(s);require(read_matrix(run['radiation'],1<<n,1<<n)==P,'actual signed original radiation source')
        B=word_branches(n,word,P);law=[sp.trace(Q) for Q in B]
        require(len(run['branches'])==len(hs) and [read_matrix(Q,1<<n,1<<n) for Q in run['branches']]==B,'actual terminal inverse-and-measure branches')
        require(len(run['probabilities'])==len(hs) and [scalar(q) for q in run['probabilities']]==law,'actual complete terminal joint law')
        basis=sp.zeros(1<<n);basis[d+(f<<m),d+(f<<m)]=1
        require(sum(B,sp.zeros(1<<n))==basis,'inverse returns the whole original physical basis source')
        returned=[sum(p for p,label in zip(law,decode,strict=True) if label==r) for r in range(1<<m)]
        require(len(run['returned'])==1<<m and [scalar(q) for q in run['returned']]==returned==[int(r==d) for r in range(1<<m)],'one actual physical program returns every diary independently of formation')
    return len(states)


def check_payload(data):
    require(data['schema_version']==1,'multiwire schema')
    require(data['convention']==dict(physical_width=1,ancilla_cap=1,total_instruction_depth_bound=1,
        alphabet=NAMES+['cx'],connectivity='all-to-all',gate_layers='nonempty disjoint primitive supports',
        measurement_layers='nonempty local X/Z products; idle has Unit outcome',adaptive=False,
        retain_full_history=True,classical_postprocessing='all maps, free',
        output_selection='all subsets; remaining quantum wires traced',
        basis='wire 0 least significant; chronological history with measured wires ascending'),'fixed language/ancilla/output/free-processing conventions')
    inputs=fixed_inputs();require(len(data['inputs'])==len(inputs),'every original complex input')
    for row,(name,P) in zip(data['inputs'],inputs.items(),strict=True):
        require(row['name']==name and read_matrix(row['density'],2,2)==P,'fixed one-physical-wire source')
    totals=dict(bounded_words=0,codes=0,word_source_cases=0,reference_output_cases=0)
    require(len(data['bounded'])==2,'every allowed fresh ancilla count')
    for a,row in enumerate(data['bounded']):
        for key,value in check_bounded(row,a,inputs).items():totals[key]+=value
    totals.update(check_correlated(data['correlated']));specs=expected_specs();require(len(data['terminal'])==len(specs),'all primary terminal source families')
    totals['original_terminal_inputs']=sum(check_terminal(row,spec) for row,spec in zip(data['terminal'],specs,strict=True))
    return totals


def main():
    base=ROOT/'certificates/multiwire_programs_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ('sources','artifacts'):
        for name,digest in manifest[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'multiwire provenance')
    print('PASS independent multiwire layer/ancilla/output/coverage/signed-terminal check:',
        json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
