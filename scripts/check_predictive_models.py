#!/usr/bin/env python3
"""Independent signed-source/matrix-law check of remaining legal schedules."""
import hashlib,json,sys
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced
from check_multiwire_program_models import gate_matrix,word_semantics,bill,clean
from check_tomography_models import expected_word,pauli


def expected_specs():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def primary(d):return dict(kind='primary',diary=d)
    return [dict(name='empty',n=0,e=0,m=0,k=0,purify_formation=False,schedule=[],sources=[dict(kind='empty')]),
      dict(name='native_phase',n=3,e=0,m=1,k=0,purify_formation=False,
        schedule=[step(1,('h',0),('cx',0,1)),step(2),step(0)],sources=[primary(0),primary(1)]),
      dict(name='correlated_formation',n=2,e=1,m=1,k=1,purify_formation=True,
        schedule=[step(1,('h',0),('cx',0,1)),step(0,('h',0),('s',0))],sources=[primary(0),primary(1)]),
      dict(name='environment_control',n=1,e=1,m=0,k=0,purify_formation=False,
        schedule=[step(0,('h',0),('s',0))],sources=[dict(kind='bell_environment'),dict(kind='dephased_environment')]),
      dict(name='visible_idle',n=1,e=0,m=1,k=0,purify_formation=False,schedule=[step(0)],sources=[primary(0)]),
      dict(name='visible_h',n=1,e=0,m=1,k=0,purify_formation=False,schedule=[step(0,('h',0))],sources=[primary(0)]),
      dict(name='complex_mixed',n=2,e=1,m=0,k=0,purify_formation=False,
        schedule=[step(0,('h',0),('cx',0,1)),step(1,('sdg',1),('h',1),('s',1))],sources=[dict(kind='complex_gram')])]


def source_density(spec,source):
    n,e=spec['n'],spec['e'];kind=source['kind']
    if kind=='empty':return sp.eye(1)
    if kind=='dephased_environment':return sp.diag(sp.Rational(1,2),0,0,sp.Rational(1,2))
    if kind=='complex_gram':
        v=sp.Matrix([1,sp.I,0,1,0,0,0,1]);w=sp.Matrix([0,1,1,sp.I,1,0,0,0])
        require((v.conjugate().T*v)[0]==4 and (w.conjugate().T*w)[0]==4,'normalized positive Gram ingredients')
        return clean((v*v.conjugate().T)/6+(w*w.conjugate().T)/12)
    state=StabilizerState(n+e)
    if kind=='bell_environment':state.gate('h',0);state.gate('cx',0,1)
    else:
        require(kind=='primary','declared original source or explicit channel control')
        for q in range(spec['m']):
            if source['diary']>>q&1:state.gate('x',q)
        if spec['purify_formation']:
            for q in range(spec['k']):state.gate('h',spec['m']+q);state.gate('cx',spec['m']+q,n+q)
    return full_stabilizer_density(state)


def fixed_word(n,word):
    U=sp.eye(1<<n)
    for g in word:U=gate_matrix(n,g)*U
    return clean(U)


def check_terminal_tests(rows,n,P,counts):
    labels=list(product(range(4),repeat=n));require(len(rows)==len(labels),'all terminal tensor Pauli tests')
    reconstructed=sp.zeros(1<<n)
    for row,s in zip(rows,labels,strict=True):
        word=expected_word(s);ops=word_semantics(n,word)
        require(row['labels']==list(s) and row['word']==word and row['costs']==bill(word),'actual same-language terminal word and per-test bill')
        require(len(row['probabilities'])==len(ops),'complete terminal history family')
        coefficient=0;mass=0
        for raw,(history,K) in zip(row['probabilities'],ops,strict=True):
            p=sp.simplify(sp.trace(K*P*K.conjugate().T));require(p.is_real and p>=0,'real nonnegative Born probability')
            require(scalar(raw)==p,'actual independently interpreted terminal probability')
            outcome=history[-1] if n else []
            parity=sum(b for a,b in zip(s,outcome,strict=True) if a!=0)
            coefficient+=(-1)**parity*p;mass+=p;counts['probabilities']+=1
        coefficient=sp.simplify(coefficient)
        require(mass==1 and scalar(row['expectation'])==coefficient,'complete law and signed expectation')
        require(coefficient==sp.simplify(sp.trace(pauli(n,s)*P)),'coefficient returns full complex Pauli trace')
        reconstructed+=coefficient*pauli(n,s)/(1<<n);counts['terminal_tests']+=1
    return clean(reconstructed)


def check_fixture(fixture,spec):
    counts=dict(fixtures=0,sources=0,cuts=0,advances=0,terminal_tests=0,probabilities=0,nonproduct_environment_sources=0)
    require(fixture['spec']==spec,'independently frozen legal schedule/source specification')
    n,e=spec['n'],spec['e'];total=n+e;dim=1<<n;full_dim=1<<total
    order=[s['emitted'] for s in spec['schedule']]
    require(sorted(order)==list(range(n)),'one emission per physical wire')
    active=set(range(n))
    for step in spec['schedule']:
        require(step['emitted'] in active,'actual active emission')
        for g in step['gates']:require(set(g['wires'])<=active,'source gate never touches old radiation or E')
        active.remove(step['emitted'])
    C=sp.Matrix(dim,dim,lambda i,j:int(j==sum(((i>>q)&1)<<a for a,q in enumerate(order))))
    require(read_matrix(fixture['terminal_chart'],dim,dim)==C and C.T*C==sp.eye(dim),'actual terminal radiation-to-physical wire chart')
    require(len(fixture['sources'])==len(spec['sources']),'all declared source inputs')
    source_rows=[]
    for row,source in zip(fixture['sources'],spec['sources'],strict=True):
        require(row['source']==source,'original input or explicit positive channel-control recipe')
        P=source_density(spec,source);require(read_matrix(row['initial_joint'],full_dim,full_dim)==P,'independent original signed or Gram joint state')
        require(sp.trace(P)==1 and P==P.conjugate().T,'normalized Hermitian source')
        if e and P!=sp.kronecker_product(reduced(P,list(range(n,total)),total),reduced(P,list(range(n)),total)):
            counts['nonproduct_environment_sources']+=1
        states=[P]
        for step in spec['schedule']:
            current=states[-1]
            for g in step['gates']:
                G=gate_matrix(total,g);current=clean(G*current*G.conjugate().T)
            states.append(current)
        states.append(states[-1]);terminal=reduced(states[n],list(range(n)),total)
        raw_terminal=reduced(states[n],order,total)
        require(read_matrix(row['terminal_raw_radiation'],dim,dim)==raw_terminal and clean(C*raw_terminal*C.T)==terminal,'native terminal cut/source return')
        require(read_matrix(row['terminal_physical'],dim,dim)==terminal,'terminal physical density')
        reconstructed=check_terminal_tests(row['tests'],n,terminal,counts)
        require(reconstructed==terminal and read_matrix(row['reconstructed_terminal'],dim,dim)==reconstructed,'full exact terminal tomography')
        require(len(row['cuts'])==n+2,'every cut and post-terminal boundary')
        for cut,t in zip(row['cuts'],range(n+2),strict=True):
            prefix=[g for s in spec['schedule'][:t] for g in s['gates']];U=fixed_word(n,prefix)
            require(cut['clock']==t and cut['prefix']==prefix and read_matrix(cut['prefix_unitary'],dim,dim)==U,'actual chronological compiled prefix')
            require(clean(U.conjugate().T*U)==sp.eye(dim),'actual prefix unitary')
            physical=reduced(states[t],list(range(n)),total);radiation=order[:t]
            R=reduced(states[t],radiation,total)
            require(read_matrix(cut['joint'],full_dim,full_dim)==states[t] and read_matrix(cut['physical'],dim,dim)==physical,'correlated joint/current physical source return')
            require(cut['radiation_wires']==radiation and read_matrix(cut['radiation'],1<<len(radiation),1<<len(radiation))==R,'actual moving radiation cut')
            require(reduced(physical,radiation,n)==R,'general double-partial-trace retention identity')
            require(len(cut['advances'])==n+3,'all declared later steps and frozen overshoots')
            for advance,r in zip(cut['advances'],range(n+3),strict=True):
                suffix=[g for s in spec['schedule'][t:t+r] for g in s['gates']];V=fixed_word(n,suffix)
                end=min(t+r,n+1);whole=sp.kronecker_product(sp.eye(1<<e),V)
                require(advance['rounds']==r and advance['word']==suffix,'actual remaining source word and clock')
                require(read_matrix(advance['unitary'],dim,dim)==V and clean(V.conjugate().T*V)==sp.eye(dim),'unitary remaining source circuit')
                prefix_end=[g for s in spec['schedule'][:t+r] for g in s['gates']]
                require(clean(V*U)==fixed_word(n,prefix_end),'prefix/suffix circuit append')
                require(clean(whole*states[t]*whole.conjugate().T)==states[end] and read_matrix(advance['joint_return'],full_dim,full_dim)==states[end],'full original joint-source future return including E')
                counts['advances']+=1
            suffix=[g for s in spec['schedule'][t:n] for g in s['gates']];V=fixed_word(n,suffix)
            back=clean(V.conjugate().T*reconstructed*V)
            require(read_matrix(cut['reconstructed_current'],dim,dim)==back and back==physical,'terminal laws reconstruct exactly the retained physical density')
            counts['cuts']+=1
        source_rows.append((P,terminal,row['cuts']));counts['sources']+=1
    counts['fixtures']+=1
    return counts,source_rows


def check_payload(data):
    require(data['schema_version']==1,'predictive schema')
    require(data['scope']==dict(probability_laws=True,finite_sample_state_oracle=False,fixed_known_schedule=True,
        external_correlations_reconstructed=False,semiclassical_formed_layer=False,continuation_cost_separate=True),'law/sample, schedule, reference and cost boundaries')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'complete original and negative-control fixture family')
    counts=dict(fixtures=0,sources=0,cuts=0,advances=0,terminal_tests=0,probabilities=0,nonproduct_environment_sources=0)
    decoded={}
    for fixture,spec in zip(data['fixtures'],specs,strict=True):
        found,source_rows=check_fixture(fixture,spec)
        for key,value in found.items():counts[key]+=value
        decoded[spec['name']]=source_rows
    require(data['controls']==dict(strict_current_cut=dict(fixture='native_phase',clock=2),unknown_schedule=['visible_idle','visible_h'],joint_invisible=dict(fixture='environment_control')),'all declared strictness and false-target controls')
    a,b=decoded['native_phase'];require(a[2][2]['radiation']==b[2][2]['radiation'] and a[2][2]['physical']!=b[2][2]['physical'] and a[1]!=b[1],'native strict current/retained/future split')
    a=decoded['visible_idle'][0];b=decoded['visible_h'][0]
    require(a[2][0]['physical']==b[2][0]['physical'] and a[1]!=b[1],'known-schedule hypothesis cannot be deleted')
    a,b=decoded['environment_control'];require(a[0]!=b[0] and a[1]==b[1],'complete physical future laws do not reconstruct external joint correlations')
    counts.update(known_schedule_control=True,joint_correlation_control=True,native_strictness=True,finite_sample_state_oracle=False,semiclassical_formed_layer=False)
    return counts


def main():
    base=ROOT/'certificates/predictive_v1';receipt=json.loads((base/'manifest.json').read_text())
    for section in ['sources','artifacts']:
        for name,digest in receipt[section].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'predictive manifest '+name)
    result=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS independent remaining-word/correlated-source/future-law/retention check: '+json.dumps(result,sort_keys=True),flush=True)
if __name__=='__main__':main()
