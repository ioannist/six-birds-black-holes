#!/usr/bin/env python3
"""Independent exact word/effect tomography and signed original cut reconstruction."""
from itertools import product
from pathlib import Path
import hashlib,json,sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced
from check_multiwire_program_models import word_semantics,fixed_layers,bill,clean


def local_entry(a,i,j):
    if a==0:return int(i==j)
    if a==1:return int(i!=j)
    if a==2:return 0 if i==j else (-sp.I if i==0 else sp.I)
    return (1 if i==0 else -1) if i==j else 0


def pauli(n,labels):return sp.Matrix(1<<n,1<<n,lambda i,j:sp.prod(local_entry(a,(i>>q)&1,(j>>q)&1) for q,a in enumerate(labels)))


def effect(n,labels,b):
    def at(i,j):
        values=[]
        for q,a in enumerate(labels):
            x,y,o=(i>>q)&1,(j>>q)&1,(b>>q)&1
            values.append(int(x==y==o) if a==0 else (int(x==y)+(-1)**o*local_entry(a,x,y))/sp.Integer(2))
        return sp.prod(values)
    return sp.Matrix(1<<n,1<<n,at)


def expected_word(labels):
    n=len(labels)
    if not n:return []
    gates=[dict(name='sdg',wires=[q]) for q in range(n) if labels[q]==2]
    measure=dict(kind='measure',axes=['x' if a==1 or a==2 else 'z' for a in labels])
    return ([dict(kind='gates',gates=gates)] if gates else [])+[measure]


def signed(n,diary,gates):
    state=StabilizerState(n)
    for q in range(n):
        if (diary>>q)&1:state.gate('x',q)
    for name,wires in gates:state.gate(name,*wires)
    return full_stabilizer_density(state)


def expected_sources(n):
    out=[]
    if n==0:out=[('empty',sp.eye(1),dict(kind='empty'))]
    if n==1:
        out=[('y'+str(d),signed(1,d,[('h',[0]),('s',[0])]),dict(kind='original_y',diary=d,gates=[dict(name='h',wires=[0]),dict(name='s',wires=[0])])) for d in range(2)]
        out += [('zero',sp.diag(1,0),dict(kind='basis')),
            ('complex_mixed',sp.Matrix([[sp.Rational(2,3),sp.Rational(1,6)+sp.I/9],[sp.Rational(1,6)-sp.I/9,sp.Rational(1,3)]]),dict(kind='positive_mixed_control'))]
    if n==2:
        out=[('bell'+str(d),signed(2,d,[('h',[0]),('cx',[0,1])]),dict(kind='original_bell',diary=d)) for d in range(2)]
        v=sp.Matrix([1,sp.I,0,1]);out.append(('complex_entangled',v*v.conjugate().T/3,dict(kind='positive_gram_control')))
    if n==3:
        out=[('phase'+str(d),signed(3,d,[('h',[0]),('cx',[0,1])]),dict(kind='original_phase',diary=d)) for d in range(2)]
        out.append(('ghz',signed(3,0,[('h',[0]),('cx',[0,1]),('cx',[1,2])]),dict(kind='original_ghz')))
    return out


def check_cells(rows):
    require(len(rows)==4,'empty through three-wire tomography instances')
    counts=dict(programs=0,branches=0,source_program_cases=0,probabilities=0,reconstructed_sources=0)
    for row,n in zip(rows,range(4),strict=True):
        require(row['wires']==n,'actual wire count and dimension')
        sources=expected_sources(n);dim=1<<n
        require(len(row['sources'])==len(sources),'all declared exact source controls')
        for raw,(name,P,source) in zip(row['sources'],sources,strict=True):
            require(raw['name']==name and raw['source']==source and read_matrix(raw['density'],dim,dim)==P,'original signed or explicit positive Gram input')
            require(sp.trace(P)==1 and P==P.conjugate().T and P.is_positive_semidefinite is True,'actual normalized positive source')
        labels=list(product(range(4),repeat=n));require(len(row['tests'])==len(labels),'complete local Pauli label family')
        reconstructed=[sp.zeros(dim) for _ in sources]
        for raw,s in zip(row['tests'],labels,strict=True):
            word=expected_word(s);P=pauli(n,s)
            require(raw['labels']==list(s) and raw['word']==word and raw['costs']==bill(word),'same actual finite program and resource bill')
            require(raw['costs']['depth']<=2 and raw['costs']['t_count']==raw['costs']['t_depth']==0,'two instructions per nonempty test; no T resource')
            require(read_matrix(raw['pauli'],dim,dim)==P and P==P.conjugate().T,'actual Hermitian I/X/Y/Z tensor with the Y sign retained')
            ops=word_semantics(n,word);require(len(raw['branches'])==len(ops)==dim,'full unconditional chronological history coverage')
            total=sp.zeros(dim);weighted=sp.zeros(dim);effects=[]
            for branch,(history,A) in zip(raw['branches'],ops,strict=True):
                b=sum(x<<q for q,x in enumerate(history[-1])) if n else 0
                weight=(-1)**sum((b>>q)&1 for q,a in enumerate(s) if a!=0)
                E=effect(n,s,b)
                require(branch['history']==history and branch['outcome']==b and branch['sign']==weight,'actual history/output chart and free signed readout')
                require(read_matrix(branch['operator'],dim,dim)==A,'actual placed Sdg/product-measurement word operator')
                require(read_matrix(branch['effect'],dim,dim)==E==clean(A.conjugate().T*A),'physical program returns the declared tomography effect')
                total+=E;weighted+=weight*E;effects.append((E,weight))
            require(total==sp.eye(dim) and weighted==P,'total POVM and exact signed spectral reconstruction')
            require(len(raw['runs'])==len(sources),'every fixed source/program cell')
            for j,(run,(name,ρ,_)) in enumerate(zip(raw['runs'],sources,strict=True)):
                require(run['source']==name and len(run['probabilities'])==dim,'actual source binding and complete probability law')
                probabilities=[sp.simplify(sp.trace(E*ρ)) for E,weight in effects]
                require([scalar(x) for x in run['probabilities']]==probabilities and sum(probabilities)==1 and all(x>=0 for x in probabilities),'actual complete Born law')
                expectation=sp.simplify(sum(p*weight for p,(E,weight) in zip(probabilities,effects,strict=True)))
                require(scalar(run['pauli_expectation'])==expectation==sp.simplify(sp.trace(P*ρ)),'coefficient returned from actual measurement laws')
                reconstructed[j]+=expectation*P/dim
                counts['probabilities']+=dim
            counts['programs']+=1;counts['branches']+=dim;counts['source_program_cases']+=len(sources)
        require(len(row['reconstructed'])==len(sources),'every source reconstructed')
        for raw,actual,(_,source,_) in zip(row['reconstructed'],reconstructed,sources,strict=True):
            require(read_matrix(raw,dim,dim)==clean(actual)==source,'full complex density returned; not merely diagonal or scalar agreement')
        counts['reconstructed_sources']+=len(sources)
    return counts


def check_low_grade(row):
    require(row['ancilla_cap']==0 and row['depth']==1 and row['output_subsets']==[[],[0]],'fixed low-grade language scope')
    require(row['scope']=='Complete one-wire cap-zero depth-one classical code laws with every free binary map; no one-shot density reconstruction claim.','no quantum state-tomography or larger-cap lower-bound inference')
    words=[[]]+[[g] for g in fixed_layers(1)];expected=[]
    for wi,w in enumerate(words):
        ops=word_semantics(1,w)
        for output in [[],[0]]:
            for decode in product([False,True],repeat=len(ops)):expected.append((wi,w,ops,output,list(decode)))
    require(len(row['codes'])==len(expected)==48,'complete zero/one-instruction code class, including every output subset and all free binary maps')
    sources=[x[1] for x in expected_sources(1)[:2]]
    for raw,(wi,w,ops,output,decode) in zip(row['codes'],expected,strict=True):
        require((raw['word_index'],raw['word'],raw['output'],raw['decode'])==(wi,w,output,decode),'exact below-grade code binding')
        laws=[]
        for P in sources:
            branches=[clean(A*P*A.conjugate().T) for h,A in ops]
            # Actual quantum output trace precedes the final scalar probability.
            probabilities=[sp.trace(reduced(B,output,1)) for B in branches]
            laws.append([sp.simplify(sum(p for p,d in zip(probabilities,decode,strict=True) if d==b)) for b in [False,True]])
        require([[scalar(x) for x in law] for law in raw['laws']]==laws and laws[0]==laws[1],'all below-grade laws hide the Y sign despite free postprocessing')
    return len(expected)


def check_native(rows):
    require(len(rows)==2,'both inputs of one original schedule')
    laws=[]
    for row,d in zip(rows,range(2),strict=True):
        spec=dict(n=3,m=1,k=0,emission_order=[1,2,0],gates=[dict(name='h',wires=[0]),dict(name='cx',wires=[0,1])])
        require(row['diary']==d and row['spec']==spec and len(row['cuts'])==4,'one actual fixed legal schedule, original diary and all cuts')
        state=StabilizerState(3)
        if d:state.gate('x',0)
        active=set(range(3));radiation=[];cut_laws=[]
        for t,cut in enumerate(row['cuts']):
            if t:
                if t==1:
                    for g in spec['gates']:
                        require(set(g['wires'])<=active,'only active original physical wires are gated')
                        state.gate(g['name'],*g['wires'])
                q=spec['emission_order'][t-1];require(q in active,'original legal emission');active.remove(q);radiation.append(q)
            order=sorted(radiation,reverse=True);full=full_stabilizer_density(state)
            require((cut['time'],cut['emitted'],cut['radiation_order'])==(t,list(radiation),order),'actual clock/radiation wire chart')
            require(read_matrix(cut['whole'],8,8)==reduced(full,[2,1,0],3),'actual original whole source at this cut')
            returned=reduced(full,order,3)
            require(read_matrix(cut['radiation'],1<<t,1<<t)==returned,'actual current radiation marginal')
            cut_laws.append(returned)
        laws.append(cut_laws)
    require(laws[0][2]==laws[1][2] and laws[0][3]!=laws[1][3],'current full density equality does not determine later emitted radiation')
    require(rows[0]['cuts'][1]['whole']==rows[0]['cuts'][3]['whole'] and rows[1]['cuts'][1]['whole']==rows[1]['cuts'][3]['whole'],'predictive split is newly visible access, not a later illegal gate')
    return 8


def check_after_semantic(row):
    require(row['scope']=='Exact original-source conditional-leakage control after classical semantic recovery. No C.5 applicability or full Lean adapter claimed.','joint-probe target and formal scope')
    gates=[dict(name='cx',wires=[0,2]),dict(name='h',wires=[0]),dict(name='cx',wires=[0,1]),dict(name='cx',wires=[0,2])]
    gates += [dict(name=g,wires=[q]) for q in range(3) for g in ['h','s','h']]+[dict(name='x',wires=[0])]
    require(row['spec']==dict(n=3,m=1,k=0,gates=gates,emission_order=[1,2,0],matrix_order=[0,1,2]),'fixed fourteen-gate primary source and legal emission order')
    require(len(row['sources'])==2,'both original diary values')
    source=[];radiation=[];Y=sp.Matrix(2,2,lambda i,j:local_entry(2,i,j));YY=sp.kronecker_product(Y,Y)
    X=sp.Matrix([[0,1],[1,0]]);XXX=sp.kronecker_product(X,X,X)
    for raw,d in zip(row['sources'],range(2),strict=True):
        P=signed(3,d,[(g['name'],g['wires']) for g in gates]);R=reduced(P,[1,2],3);A=reduced(P,[0],3);AB=reduced(P,[0,1],3)
        require(raw['diary']==d and read_matrix(raw['whole'],8,8)==P,'actual original pure evolved source')
        require(read_matrix(raw['exterior'],4,4)==R==(sp.eye(4)+(-1)**d*YY)/4,'original exterior target has orthogonal YY sectors')
        require(read_matrix(raw['infall'],2,2)==A==sp.eye(2)/2,'same infalling physical marginal for both diaries')
        require(read_matrix(raw['ab'],4,4)==AB==(sp.eye(4)-YY)/4,'same AB law is not a constructed Bell-measurement record')
        require(sp.trace(P*P)==1 and sp.trace(P*XXX)==(-1)**d,'actual pure source with joint XXX phase readout')
        source.append(P);radiation.append(R)
    require(radiation[0]*radiation[1]==sp.zeros(4),'classical semantic recovery is possible before invoking a depth limit')
    below=row['below_grade'];require((below['depth'],below['ancilla_cap'],below['physical_wires'])==(1,0,2),'exact exterior grade and cap')
    words=[[]]+[[l] for l in fixed_layers(2)];require(len(below['words'])==len(words)==74,'complete two-wire one-instruction language')
    codes=0
    for raw,w in zip(below['words'],words,strict=True):
        ops=word_semantics(2,w);require(raw['word']==w and raw['costs']==bill(w) and raw['histories']==[h for h,A in ops],'all admissible bounded word histories and resources')
        laws=[[sp.simplify(sp.trace(A*P*A.conjugate().T)) for h,A in ops] for P in radiation]
        require([[scalar(x) for x in law] for law in raw['laws']]==laws and laws[0]==laws[1],'every full exterior record law hides the partner bit at this grade')
        codes+=4*(2**len(ops))
    require(codes==below['complete_codes']==848,'all free binary functions and all four physical output subsets accounted')
    require(len(row['decoders'])==2,'separate exterior existence and compatible joint witness')
    joint_probs=None
    for raw,(name,labels,states) in zip(row['decoders'],[('exterior_yy',[2,2],radiation),('joint_xxx',[1,1,1],source)],strict=True):
        w=expected_word(labels);ops=word_semantics(len(labels),w)
        require(raw['name']==name and raw['word']==w and raw['costs']==bill(w) and raw['histories']==[h for h,A in ops],'actual same-language uniform decoder and source bill')
        require(raw['costs']['depth']==(2 if name=='exterior_yy' else 1),'paid exterior versus joint instruction depth')
        require(len(raw['runs'])==2,'one program for both unknown diaries')
        probabilities=[]
        for run,d,P in zip(raw['runs'],range(2),states,strict=True):
            ps=[sp.simplify(sp.trace(A*P*A.conjugate().T)) for h,A in ops]
            require(run['diary']==d and [scalar(x) for x in run['probabilities']]==ps,'actual signed-source program probability law')
            outcomes=[sum(x<<q for q,x in enumerate(h[-1])) for h,A in ops]
            parity=[sum(p for b,p in zip(outcomes,ps,strict=True) if b.bit_count()%2==j) for j in range(2)]
            require([scalar(x) for x in run['parity_law']]==parity==[int(j==d) for j in range(2)],'free joint parity returns the original target exactly')
            probabilities.append(dict(zip(outcomes,ps,strict=True)))
        if name=='joint_xxx':joint_probs=probabilities
    # Uniform input prior: d remains fair conditioned on exterior X outcomes,
    # and is deterministic conditioned on the full compatible joint record.
    for r in range(4):
        masses=[sum(joint_probs[d][a+(r<<1)]/2 for a in range(2)) for d in range(2)]
        require(masses==[sp.Rational(1,8)]*2,'exterior-only conditional diary entropy is one bit')
        for a in range(2):
            masses=[joint_probs[d][a+(r<<1)]/2 for d in range(2)]
            require(masses==[sp.Rational(1,8) if d==(a^(r.bit_count()%2)) else 0 for d in range(2)],'joint conditional diary entropy is zero')
    require((row['conditional_information_bits'],row['exterior_diary_entropy_bits'],row['joint_diary_entropy_bits'])==('1','1','0'),'conditional leakage is one full bit, not bounded by marginal independence')
    return dict(after_semantic_sources=2,after_semantic_exterior_words=74,after_semantic_exterior_codes=848,
        paid_exterior_depth=2,compatible_joint_depth=1,conditional_leakage_bits='1',after_semantic_full_lean_adapter=False)


def check_payload(data):
    require(data['schema_version']==1,'tomography certificate schema')
    require(data['convention']==dict(matrix_order='wire 0 least significant; labels and measurement outcomes in increasing wire order',
        tests='all I/X/Y/Z strings; I uses a Z outcome with sign +1',
        preparation='one disjoint Sdg layer on Y wires, then local X/Z round; empty register uses empty word',
        interpretation='exact experiment-law equivalence and per-test depth, not finite-shot or one-copy density reconstruction',
        predictive_scope='same-register programs; later evaporation adds access and can separate equal current densities'),'measurement, coordinate and operational scope conventions')
    counts=check_cells(data['tomography']);counts['below_grade_codes']=check_low_grade(data['low_grade']);counts['native_cuts']=check_native(data['native_cuts'])
    y=next(t for t in data['tomography'][1]['tests'] if t['labels']==[2])
    require([scalar(x) for x in y['runs'][0]['probabilities']]==[1,0] and [scalar(x) for x in y['runs'][1]['probabilities']]==[0,1],'one same actual depth-two Y readout separates the below-grade source pair')
    counts.update(check_after_semantic(data['after_semantic_joint']))
    counts.update(same_register_law_quotient=True,finite_sample_reconstruction=False,predictive_saturation=False,universal_joint_f37=False)
    return counts


def main():
    base=ROOT/'certificates/tomography_v1';m=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for name,h in m[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,'tomography provenance')
    print('PASS independent fixed-program/Pauli-law/reconstruction/signed-cut check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
