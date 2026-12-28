#!/usr/bin/env python3
"""Independent signed sources, row-contracted channels and complete quantum codes."""
import hashlib,json,sys
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import (read_matrix,scalar,require,StabilizerState,full_stabilizer_density,
    reduced,expected_specs,initial_sources,bell_target)
from check_multiwire_program_models import fixed_layers,word_semantics,word_branches,bill,clean


def fixed_sources():
    out={}
    for name,gates in [('idle',[]),('h',[dict(name='h',wires=[0])]),('s',[dict(name='s',wires=[0])])]:
        state=StabilizerState(2);state.gate('h',0);state.gate('cx',0,1)
        for g in gates:state.gate(g['name'],*g['wires'])
        out[name]=(dict(n=1,m=1,k=0,schedule=[dict(gates=gates,emitted=0)]),full_stabilizer_density(state))
    return out


def expected_codes():
    return [(a,j,w,q) for a in range(2)
        for j,w in enumerate([[]]+[[l] for l in fixed_layers(1+a)]) for q in range(1+a)]


def quantum_ops(n,word,q):
    hs=word_semantics(n,word);rest=[i for i in range(n) if i!=q];out=[]
    for _,A in hs:
        for b in range(1<<len(rest)):
            def embed(r):return (r<<q)+sum(((b>>j)&1)<<wire for j,wire in enumerate(rest))
            # Fresh ancillas zero: the input columns are the physical bit 0/1.
            out.append(sp.Matrix(2,2,lambda r,j:A[embed(r),j]))
    return hs,[clean(A) for A in out]


def quantum_return(n,word,q,P):
    # Recursive physical updates and output partial traces on all Ref blocks;
    # does not use the producer's composed Kraus operators.
    size=1<<n;out=sp.zeros(4)
    for r,s in product(range(2),repeat=2):
        block=sp.zeros(size);block[:2,:2]=P[r*2:r*2+2,s*2:s*2+2]
        B=word_branches(n,word,block);total=sum(B,sp.zeros(size))
        out[r*2:r*2+2,s*2:s*2+2]=reduced(total,[q],n)
    return clean(out)


def bell_fidelity(P,d=2):return sp.simplify(sp.trace(bell_target(d)*P))


def check_code(row,expected,sources):
    a,j,word,q=expected;n=1+a
    require(row['id']==f'a{a}/w{j}/q{q}' and row['ancillas']==a and row['width']==n,'actual quantum code identity and ancilla resource')
    require(row['word']==word and row['costs']==bill(word),'same finite instruction language and six currencies')
    require(row['output']==[q] and row['wire_chart']=='singleton wire value unchanged','all and only one logical output wire; no free basis permutation')
    require(row['classical_readout']=='Unit; discarded','unconditional quantum output, no postselection or adaptive feedback')
    hs,ops=quantum_ops(n,word,q)
    require(row['histories']==[h for h,A in hs] and len(row['kraus'])==len(ops),'all measurement outcomes and output-discard private branches')
    for raw,A in zip(row['kraus'],ops,strict=True):require(read_matrix(raw,2,2)==A,'actual complete realized quantum Kraus operator')
    require(clean(sum((A.conjugate().T*A for A in ops),sp.zeros(2)))==sp.eye(2),'total coherent code channel completeness')
    require(len(row['runs'])==len(sources),'every actual referenced original source')
    results=[]
    for run,(name,(_,P)) in zip(row['runs'],sources.items(),strict=True):
        require(run['source']==name,'original one-step source binding')
        Q=quantum_return(n,word,q,P);F=bell_fidelity(Q);exact=Q==bell_target(2)
        require(read_matrix(run['output'],4,4)==Q,'full referenced quantum output, including off-diagonal blocks')
        require(sp.simplify(scalar(run['squared_bell_fidelity'])-F)==0,'actual squared Bell overlap')
        require(type(run['exact']) is bool and run['exact']==exact==(F==1),'exact success means full Bell density equality')
        require(Q==Q.conjugate().T and sp.trace(Q)==1 and 0<=F<=1,'normalized quantum output and probability-scale fidelity')
        results.append((F,exact))
    return results


def check_profiles(rows,codes,results,sources):
    expected=[(name,cap,d) for name in sources for cap,d in product(range(2),repeat=2)]
    require(len(rows)==len(expected),'every source/ancilla/depth budget cell')
    epsilons=[sp.Rational(0),sp.Rational(1,4),sp.Rational(1,2),sp.Rational(3,4),sp.Rational(1)]
    for row,(name,cap,d) in zip(rows,expected,strict=True):
        require((row['source'],row['ancilla_cap'],row['depth'])==(name,cap,d),'exact resource profile binding')
        si=list(sources).index(name)
        idx=[j for j,c in enumerate(codes) if c['ancillas']<=cap and len(c['word'])<=d]
        require(row['code_indices']==idx,'complete same-language below-budget candidate class')
        fs=[results[j][si][0] for j in idx];best=max(fs)
        require(sp.simplify(scalar(row['maximum_fidelity'])-best)==0,'true exhaustive finite quantum optimum')
        require(row['witness'] in idx and results[row['witness']][si][0]==best,'successful maximizing code in the declared budget')
        require(type(row['exact']) is bool and row['exact']==any(results[j][si][1] for j in idx),'exact boundary separate from approximate optimum')
        require(len(row['tolerances'])==len(epsilons),'all declared tolerance readouts')
        for proof,e in zip(row['tolerances'],epsilons,strict=True):
            require(proof['infidelity']==str(e) and type(proof['success']) is bool and proof['success']==bool(1-e<=best),'exact infidelity comparison with the actual bounded optimum')
    table={(r['source'],r['ancilla_cap'],r['depth']):r for r in rows}
    require(scalar(table['h',0,0]['maximum_fidelity'])==0 and scalar(table['h',1,0]['maximum_fidelity'])==sp.Rational(1,4),'old fixed-output lower exclusion changes with fresh output choice')
    require(scalar(table['h',1,1]['maximum_fidelity'])==1 and not table['h',1,0]['exact'],'first exact nonzero quantum boundary')
    require(scalar(table['s',1,0]['maximum_fidelity'])==sp.Rational(1,2) and scalar(table['idle',1,0]['maximum_fidelity'])==1,'phase and idle controls')


def terminal_ops(n,m,word):
    hs=word_semantics(n,word);require(len(hs)==1,'gate-only inverse program has one Unit history')
    U=hs[0][1]
    return hs,U,[sp.Matrix(1<<m,1<<n,lambda r,j:U[r+(b<<m),j]) for b in range(1<<(n-m))]


def check_terminal(row,spec):
    require(row['spec']==spec,'fixed original primary finite Clifford source')
    n,m,k=spec['n'],spec['m'],spec['k'];forward=[g for step in spec['schedule'] for g in step['gates']]
    inv=dict(h='h',s='sdg',sdg='s',x='x',z='z',cx='cx')
    inverse=[dict(name=inv[g['name']],wires=g['wires']) for g in reversed(forward)]
    word=[dict(kind='gates',gates=[g]) for g in inverse]
    require(row['compiled_word']==forward and row['inverse']==inverse and row['program']==word,'actual source compiler and reverse chronological inverse')
    G=len(forward)
    require(row['costs']==dict(depth=G,gate_depth=G,gates=G,t_count=0,t_depth=0,measurement_rounds=0),'same-language coherent constructive upper bound')
    require(row['ancillas']==0 and row['physical_output']==list(range(m)) and row['logical_wire_order']==list(range(m)),'exact named diary quantum outputs; no uncharged target basis change')
    refs=list(range(n,n+m));ef=list(range(n+m,n+m+k));total=n+m+k
    require(row['reference']==refs and row['formation_environment']==ef,'whole external Ref and E_F bookkeeping')
    hs,U,ops=terminal_ops(n,m,word)
    require(row['histories']==[h for h,A in hs] and read_matrix(row['inverse_operator'],1<<n,1<<n)==U,'actual gate-only program operator and full history')
    require(len(row['kraus'])==len(ops),'all physical output-trace branches')
    for raw,A in zip(row['kraus'],ops,strict=True):require(read_matrix(raw,1<<m,1<<n)==A,'actual unconditional compiled quantum decoder operator')
    require(clean(sum((A.conjugate().T*A for A in ops),sp.zeros(1<<n)))==sp.eye(1<<n),'complete radiation-to-diary quantum channel')
    state,conditioned,_=initial_sources(spec);initial=full_stabilizer_density(state);active=set(range(n))
    for step in spec['schedule']:
        for g in step['gates']:
            require(set(g['wires'])<=active,'physical-only original evaporation gates; Ref/E_F excluded')
            state.gate(g['name'],*g['wires'])
            for s in conditioned.values():s.gate(g['name'],*g['wires'])
        require(step['emitted'] in active,'legal original emission');active.remove(step['emitted'])
    full=full_stabilizer_density(state)
    require(read_matrix(row['initial_purified'],1<<total,1<<total)==initial,'actual original full purified preparation')
    require(read_matrix(row['original_purified'],1<<total,1<<total)==full,'actual signed original evolved purification')
    conditioned_sources={f:full_stabilizer_density(s) for f,s in conditioned.items()}
    # Inverse update on the original signed source, preserving every external wire.
    for g in inverse:
        require(all(q<n for q in g['wires']),'decoder touches radiation only')
        state.gate(g['name'],*g['wires'])
        for s in conditioned.values():s.gate(g['name'],*g['wires'])
    restored=full_stabilizer_density(state)
    require(read_matrix(row['restored'],1<<total,1<<total)==restored==initial,'whole original Ref/E_F/physical density restored, not only a marginal')
    kept=list(range(m))+refs+ef;output_env=reduced(restored,kept,total)
    expected=sp.kronecker_product(sp.eye(1<<k)/(1<<k),bell_target(1<<m))
    require(read_matrix(row['reference_environment_output'],1<<(2*m+k),1<<(2*m+k))==output_env==expected,'actual diary output with external E_F retained and correctly ordered')
    output=reduced(restored,list(range(m))+refs,total)
    require(read_matrix(row['reference_output'],1<<(2*m),1<<(2*m))==output==bell_target(1<<m),'full original purified source returns the Bell target')
    require(scalar(row['fidelity'])==bell_fidelity(output,1<<m)==1,'actual purified Bell fidelity')
    require(len(row['conditioned'])==1<<k,'every original conditioned formation input')
    for f,run in enumerate(row['conditioned']):
        require(type(run['formation']) is int and run['formation']==f,'fixed code independent of unknown formation')
        require(read_matrix(run['source'],1<<(n+m),1<<(n+m))==conditioned_sources[f],'signed original conditioned referenced source')
        Q=reduced(full_stabilizer_density(conditioned[f]),list(range(m))+refs,n+m)
        require(read_matrix(run['output'],1<<(2*m),1<<(2*m))==Q==bell_target(1<<m) and scalar(run['fidelity'])==1,'same actual code returns every conditioned Bell target')
    return 1<<k


def check_controls(data,sources):
    P=sources['h'][1];X=sp.Matrix([[0,1],[1,0]]);A=sp.kronecker_product(sp.eye(2),X)
    returned=clean(A*P*A.conjugate().T)
    b=data['basis_flip'];require(b['scope']=='X is a charged gate, not an output-wire chart.' and b['actual_gate_cost']==1,'uncharged basis flip is outside the declared zero-code class')
    require(read_matrix(b['output'],4,4)==returned and scalar(b['fidelity'])==bell_fidelity(returned)==sp.Rational(1,2),'actual target gain under the forbidden free-basis adapter')
    I=sp.eye(2);M=clean(sum((sp.kronecker_product(I,E)*P*sp.kronecker_product(I,E) for E in [(I+X)/2,(I-X)/2]),sp.zeros(4)))
    c=data['classical_x_measurement']
    require(c['scope']=='An X diary readout is not a coherent Bell decoder.','classical/coherent target distinction')
    require(read_matrix(c['output'],4,4)==M and scalar(c['fidelity'])==bell_fidelity(M)==sp.Rational(1,4) and c['exact'] is False,'actual discarded-record measurement breaks coherent return')


def check_payload(data):
    require(data['schema_version']==1,'quantum code schema')
    require(data['convention']==dict(physical_wires=1,logical_wires=1,ancilla_cap=1,total_depth_bound=1,
        fixed_in_advance=True,outputs='all singleton wires',charts='wire bijections only; bit values fixed',
        classical_history='unconditionally forgotten; no postselection or conditional gates',
        fidelity='squared Bell fidelity on the full referenced output',
        basis='physical least significant; reference then formation environment'),'coherent target and exact language/output conventions')
    sources=fixed_sources();require(len(data['sources'])==len(sources),'all original one-step coherent sources')
    for row,(name,(spec,P)) in zip(data['sources'],sources.items(),strict=True):
        require(row['name']==name and row['spec']==spec and read_matrix(row['density'],4,4)==P,'actual signed original Ref/radiation source')
    expected=expected_codes();require(len(data['codes'])==len(expected)==158,'complete bounded quantum codes, including ancillas and every allowed output')
    results=[check_code(c,e,sources) for c,e in zip(data['codes'],expected,strict=True)]
    check_profiles(data['profiles'],data['codes'],results,sources)
    specs=expected_specs();require(len(data['terminal'])==len(specs),'all original purified terminal families')
    count=sum(check_terminal(c,spec) for c,spec in zip(data['terminal'],specs,strict=True))
    check_controls(data['controls'],sources)
    return dict(codes=len(expected),referenced_code_outputs=len(expected)*len(sources),exact_profiles=len(data['profiles']),
        tolerance_comparisons=sum(len(r['tolerances']) for r in data['profiles']),zero_codes=sum(not c['word'] for c in data['codes']),
        original_terminal_sources=len(specs),conditioned_terminal_sources=count,old_zero_fidelity='0',enlarged_zero_optimum='1/4',
        enlarged_zero_infidelity_threshold='3/4',original_purification_and_whole_ef=True)


def main():
    base=ROOT/'certificates/quantum_codes_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ('sources','artifacts'):
        for name,digest in manifest[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'quantum-code provenance')
    print('PASS independent quantum-code/reference/coverage/optimum/signed-terminal check:',
        json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
