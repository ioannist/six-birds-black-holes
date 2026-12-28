#!/usr/bin/env python3
"""Independent positive-input effects, original Kraus maps and signed-source Choi return."""
import hashlib,json,sys
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced
from check_multiwire_program_models import gate_matrix,bill,clean
from check_tomography_models import pauli,effect,expected_word
from check_exterior_models import actual_effects


def expected_specs():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def fixture(name,n,m,k,schedule):return dict(name=name,n=n,m=m,k=k,schedule=schedule)
    return [fixture('empty',0,0,0,[]),fixture('native_idle',2,1,1,[step(0),step(1)]),
      fixture('native_cnot',2,1,1,[step(0,('cx',0,1)),step(1)]),
      fixture('one_y',1,1,0,[step(0,('h',0),('s',0))]),
      fixture('two_diary',2,2,0,[step(1,('cx',0,1),('s',0)),step(0,('h',0))])]


def input_word(axes,bits):
    out=[]
    for q in range(len(axes)):
        for name in (['x'] if bits[q] else [])+(['h'] if axes[q]!=2 else [])+(['s'] if axes[q]==1 else []):
            out.append(dict(name=name,wires=[q]))
    return out


def source_choi(spec,t):
    n,m,k=spec['n'],spec['m'],spec['k']
    if not n:return sp.eye(1)
    st=StabilizerState(n+m+k)
    for q in range(m):st.gate('h',q);st.gate('cx',q,n+q)
    for q in range(k):st.gate('h',m+q);st.gate('cx',m+q,n+m+q)
    for step in spec['schedule'][:t]:
        for g in step['gates']:st.gate(g['name'],*g['wires'])
    wires=[s['emitted'] for s in spec['schedule'][:t]]+list(range(n,n+m))
    return reduced(full_stabilizer_density(st),wires,n+m+k)


def original_ops(spec,t):
    n,m,k=spec['n'],spec['m'],spec['k'];d,a=1<<m,1<<t
    U=sp.eye(1<<n)
    for step in spec['schedule'][:t]:
        for g in step['gates']:U=gate_matrix(n,g)*U
    U=clean(U);radiation=[s['emitted'] for s in spec['schedule'][:t]]
    hole=[q for q in range(n) if q not in radiation]
    def pack(x,y):return sum(((x>>i)&1)<<q for i,q in enumerate(radiation))+sum(((y>>i)&1)<<q for i,q in enumerate(hole))
    ops=[sp.Matrix(a,d,lambda x,r:U[pack(x,h),r+(f<<m)]/sp.sqrt(1<<k))
        for f in range(1<<k) for h in range(1<<(n-t))]
    require(clean(sum((K.conjugate().T*K for K in ops),sp.zeros(d)))==sp.eye(d),'actual original append/hidden-formation/evolution/discard completeness')
    return ops


def apply_ops(ops,P):return clean(sum((K*P*K.conjugate().T for K in ops),sp.zeros(ops[0].rows)))


def check_output_tests(rows,output,t,counts):
    labels=list(product(range(4),repeat=t));require(len(rows)==len(labels),'complete admitted output test family')
    reconstructed=sp.zeros(1<<t)
    for row,ls in zip(rows,labels,strict=True):
        require(row['labels']==list(ls) and row['word']==expected_word(ls) and row['costs']==bill(expected_word(ls)),'actual output test and separate quantum bill')
        require(len(row['probabilities'])==1<<t,'complete experiment outcome law')
        probabilities=[sp.simplify(sp.trace(E*output)) for E in actual_effects(ls)]
        require([scalar(v) for v in row['probabilities']]==probabilities,'actual independently contracted positive-output law')
        require(sum(probabilities)==1 and all(p.is_real and p>=0 for p in probabilities),'normalized nonnegative law')
        expectation=sum((-1)**sum(b for s,b in zip(ls,bits,strict=True) if s!=0)*p
            for bits,p in zip(product(range(2),repeat=t),probabilities,strict=True))
        require(scalar(row['expectation'])==expectation==sp.simplify(sp.trace(pauli(t,ls)*output)),'full complex Pauli trace return')
        reconstructed+=expectation*pauli(t,ls)/(1<<t)
        counts['output_test_laws']+=1;counts['probabilities']+=len(probabilities)
    require(clean(reconstructed)==output,'output density reconstructed from actual laws')
    return clean(reconstructed)


def empty_counts():return dict(fixtures=0,cuts=0,preparations=0,preparation_gates=0,kraus_operators=0,
    output_test_laws=0,probabilities=0,pauli_responses=0,matrix_unit_responses=0,source_choi_returns=0)


def check_cut(cut,spec,t):
    counts=empty_counts();n,m,k=spec['n'],spec['m'],spec['k'];d,a=1<<m,1<<t
    require(cut['clock']==t and cut['radiation']==[s['emitted'] for s in spec['schedule'][:t]],'actual source cut and radiation coordinate chart')
    ops=original_ops(spec,t);counts['kraus_operators']=len(ops)
    settings=[(axes,bits) for axes in product(range(3),repeat=m) for bits in product(range(2),repeat=m)]
    require(len(cut['queries'])==len(settings),'all independently admitted positive input settings')
    outputs={}
    for row,(axes,bits) in zip(cut['queries'],settings,strict=True):
        word=input_word(axes,bits);packed=sum(b<<q for q,b in enumerate(bits));labels=[s+1 for s in axes]
        input_=effect(m,labels,packed)
        require(row['axes']==list(axes) and row['bits']==list(bits) and row['preparation_word']==word,'actual axis/sign and X-H-S preparation word')
        require(row['preparation_gates']==len(word)<=3*m,'separate explicit preparation gate bill')
        if m:
            st=StabilizerState(m)
            for g in word:st.gate(g['name'],*g['wires'])
            require(full_stabilizer_density(st)==input_,'actual signed preparation realizes the positive projector')
        require(sp.trace(input_)==1 and input_*input_==input_ and input_==input_.conjugate().T,'positive rank-one normalized logical input')
        require(read_matrix(row['input'],d,d)==input_,'actual prepared input density')
        output=apply_ops(ops,input_)
        require(read_matrix(row['output'],a,a)==output,'actual hidden-formation channel output')
        found=check_output_tests(row['tests'],output,t,counts)
        require(read_matrix(row['reconstructed_output'],a,a)==found,'full output-law reconstruction')
        outputs[axes,bits]=found;counts['preparations']+=1;counts['preparation_gates']+=len(word)
    labels=list(product(range(4),repeat=m));require(len(cut['pauli_responses'])==len(labels),'complete complex logical operator family')
    responses={}
    for raw,ls in zip(cut['pauli_responses'],labels,strict=True):
        axes=tuple(2 if s in [0,3] else s-1 for s in ls)
        response=sum(((-1)**sum(b for s,b in zip(ls,bits,strict=True) if s!=0)*outputs[axes,bits]
            for bits in product(range(2),repeat=m)),sp.zeros(a))
        response=clean(response)
        require(raw['labels']==list(ls) and read_matrix(raw['response'],a,a)==response==apply_ops(ops,pauli(m,ls)),'signed positive-input span returns actual logical Pauli response')
        responses[ls]=response;counts['pauli_responses']+=1
    require(len(cut['matrix_units'])==d*d,'every diagonal and complex off-diagonal input')
    choi=sp.zeros(d*a)
    for raw,(r,s) in zip(cut['matrix_units'],product(range(d),repeat=2),strict=True):
        E=sp.zeros(d);E[r,s]=1
        response=clean(sum((sp.trace(pauli(m,ls)*E)*Q/d for ls,Q in responses.items()),sp.zeros(a)))
        require(raw['row']==r and raw['column']==s and read_matrix(raw['response'],a,a)==response==apply_ops(ops,E),'actual matrix-unit response with transpose/Y conventions retained')
        choi[r*a:(r+1)*a,s*a:(s+1)*a]=response/d;counts['matrix_unit_responses']+=1
    source=source_choi(spec,t)
    require(read_matrix(cut['original_choi'],d*a,d*a)==source==choi,'prepared-output laws return the actual original Ref/access source')
    require(read_matrix(cut['reconstructed_choi'],d*a,d*a)==choi,'all Choi blocks reconstructed with original normalization')
    counts['source_choi_returns']=1;counts['cuts']=1
    return counts,(outputs,choi)


def check_fixture(fixture,spec):
    require(fixture['spec']==spec and len(fixture['cuts'])==spec['n']+1,'fixed actual source and all cuts')
    active=set(range(spec['n']))
    for step in spec['schedule']:
        require(step['emitted'] in active,'actual active emission')
        for g in step['gates']:require(set(g['wires'])<=active,'no emitted or external wire in a source gate')
        active.remove(step['emitted'])
    require(not active,'terminal source coverage')
    counts=empty_counts();decoded=[]
    for raw,t in zip(fixture['cuts'],range(spec['n']+1),strict=True):
        found,values=check_cut(raw,spec,t)
        for key,value in found.items():counts[key]+=value
        decoded.append(values)
    counts['fixtures']=1
    return counts,decoded


def check_payload(data):
    require(data['schema_version']==1,'process schema')
    require(data['scope']==dict(actual_positive_preparations=True,preparation_bill_separate=True,output_test_depth=2,
        probability_laws=True,reference_measured=False,formation_label_visible=False,
        environment_dilation_reconstructed=False,unknown_diary_preparation_oracle=False,
        semiclassical_formed_layer=False,gravitational_closure=False),'process law/preparation/reference/dilation boundaries')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'complete original process fixture class')
    counts=empty_counts();decoded={}
    for fixture,spec in zip(data['fixtures'],specs,strict=True):
        found,values=check_fixture(fixture,spec)
        for key,value in found.items():counts[key]+=value
        decoded[spec['name']]=values
    require(data['strictness']==dict(idle='native_idle',dephasing='native_cnot',clock=1,
        basis_responses_equal=True,x_y_responses_different=True,
        scope='Two declared original channel sources; not nonclosure under one fixed known schedule.'),'exact native process strictness scope')
    idle,cz=decoded['native_idle'][1],decoded['native_cnot'][1]
    require(idle[1]!=cz[1],'original source Choi states differ')
    for bits in [(0,),(1,)]:
        require(idle[0][(2,),bits]==cz[0][(2,),bits],'all original computational basis responses agree')
        for axis in [(0,),(1,)]:require(idle[0][axis,bits]!=cz[0][axis,bits],'actual X/Y preparations see the missing coherence')
    counts.update(native_basis_blindness=True,native_process_strictness=True,original_hidden_formation=True,
        inaccessible_reference_unmeasured=True,semiclassical_formed_layer=False)
    return counts


def main():
    base=ROOT/'certificates/process_v1';manifest=json.loads((base/'manifest.json').read_text())
    for section in ['sources','artifacts']:
        for name,digest in manifest[section].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'process manifest '+name)
    result=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS independent positive-preparation/original-channel/process-law/Choi check: '+json.dumps(result,sort_keys=True),flush=True)
if __name__=='__main__':main()
