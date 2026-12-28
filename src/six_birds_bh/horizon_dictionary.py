"""Finite T1 horizon catalogs returned from one common legal one-hot circuit.

Shannon entropy, average log fiber volume and radiation Renyi-2 entropy have
separate definitions. Exact logarithms are canonical rational sums of log(prime).
"""
from collections import defaultdict
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import scalar


def sparse(A):
    return dict(shape=[A.rows,A.cols],entries=[[i,j,scalar(A[i,j])]
        for i in range(A.rows) for j in range(A.cols) if A[i,j]!=0])


def logs(terms):
    coefficients=defaultdict(lambda:sp.Rational(0))
    for coefficient,value in terms:
        value=sp.Rational(value)
        if value<=0:raise ValueError('log argument must be positive')
        for p,e in sp.factorint(value.p).items():coefficients[int(p)]+=coefficient*e
        for p,e in sp.factorint(value.q).items():coefficients[int(p)]-=coefficient*e
    return [[p,str(v)] for p,v in sorted(coefficients.items()) if v]


def entropy(probabilities):return logs([(-p,p) for p in probabilities if p])
def volume(counts,sector):return logs([(sp.Rational(1,len(sector)),counts[s]) for s in sector])
def partitions(values):
    classes=[]
    for h,value in enumerate(values):
        for group in classes:
            if values[group[0]]==value:group.append(h);break
        else:classes.append([h])
    return classes


def specifications():
    return [dict(name='uneven_1_3',sector=[0,1,1,1],sector_count=2),
        dict(name='singleton_fibers',sector=[0,1],sector_count=2)]


def gate(name,*wires):return dict(name=name,wires=list(wires))


def schedule(sector,sectors):
    K=len(sector);order=list(range(K,K+sectors))+list(range(K))
    word=[gate('cx',h,K+s) for h,s in enumerate(sector)]
    return dict(n=K+sectors,m=K,k=0,purify_formation=False,quantum_diary=False,
        emission_order=order,schedule=[dict(emitted=q,gates=word if t==0 else []) for t,q in enumerate(order)])


def catalog_case(meta):
    sector=meta['sector'];S=meta['sector_count'];K=len(sector);s=schedule(sector,S);n=s['n']
    rows=[];current=[];terminal=[]
    for h in range(K):
        st=initial_state(DenseState,n=n,m=K,k=0,diary=1<<h)
        P=st.density(range(n));zero=st.density([]);active=set(range(n));current_density=None
        for t,step in enumerate(s['schedule']):
            if step['emitted'] not in active:raise AssertionError('emission repeated')
            for g in step['gates']:
                if not set(g['wires'])<=active:raise AssertionError('gate on old radiation')
                st.gate(g['name'],*g['wires'])
            active.remove(step['emitted'])
            if t+1==S:current_density=st.density(s['emission_order'][:S])
        Q=st.density(range(n));T=st.density(s['emission_order'])
        probs=[T[j,j] for j in range(1<<n)]
        rows.append(dict(label=h,diary=1<<h,initial=sparse(P),prepared=sparse(Q),
            current=sparse(current_density),terminal_density=sparse(T),terminal_Z=[str(p) for p in probs],
            zero_cut=sparse(zero)))
        current.append(current_density);terminal.append(probs)
    # Logical code |h> -> |h,sector(h)> and its actual one-hot physical embedding.
    V=sp.zeros(K*S,K);J=sp.zeros(1<<n,K*S)
    for h in range(K):V[h+K*sector[h],h]=1
    for h,t in product(range(K),range(S)):J[(1<<h)|(1<<(K+t)),h+K*t]=1
    assert V.conjugate().T*V==sp.eye(K) and J.conjugate().T*J==sp.eye(K*S)
    physical=J*V
    if any(rows[h]['prepared']!=sparse(physical[:,h]*physical[:,h].T) for h in range(K)):
        raise AssertionError('actual legal source equals encoded horizon catalog')
    compressions=[]
    for u,v in product(range(1<<S),repeat=2):
        A=sp.zeros(1<<S);A[u,v]=1
        C=sp.kronecker_product(A,sp.eye(1<<K))
        compressions.append(dict(exterior_row=u,exterior_column=v,logical=sparse(physical.T*C*physical)))
    decode=[]
    for outcome in range(1<<n):
        diary_mask=outcome>>S
        decode.append(next((h for h in range(K) if diary_mask==1<<h),0))
    decoded=[[sum(p for outcome,p in enumerate(probabilities) if decode[outcome]==h)
        for h in range(K)] for probabilities in terminal]
    assert decoded==[list(sp.eye(K)[h,:]) for h in range(K)]
    counts=[sector.count(t) for t in range(S)];prior=[sp.Rational(1,K)]*K
    p=[sp.Rational(d,K) for d in counts];mean=sum(current,sp.zeros(1<<S))/K
    purity=sp.trace(mean*mean);vol=volume(counts,sector)
    # Identity at the SAME cut performs no further emission or physical access.
    identity=partitions(current);future=partitions(terminal);now=partitions(current)
    witnesses=[[h,j] for h in range(K) for j in range(h+1,K) if current[h]==current[j] and terminal[h]!=terminal[j]]
    stats=dict(prior=list(map(str,prior)),sector_probabilities=list(map(str,p)),current_mean=sparse(mean),
        catalog_shannon=entropy(prior),current_shannon=entropy(p),hidden_conditional_shannon=vol,
        current_fiber_volume=vol,predictive_fiber_volume=[],mixing=vol,
        declared_area_expectation=vol,radiation_purity=str(purity),radiation_renyi2_nats=logs([(-1,purity)]),
        current_spectrum=sorted(map(str,[mean[i,i] for i in range(1<<S)])))
    controls=dict(identity_only=dict(cut=S,continuations=['identity at fixed cut'],partition=identity,
            separates_catalog=all(len(g)==1 for g in identity)),
        zero_resolution=dict(cut=0,radiation_wires=[],partition=[list(range(K))],current_shannon=[],
            fiber_volume=logs([(1,K)])),
        singleton_fibers=all(d==1 for d in counts))
    if K==4:
        mu=list(map(sp.Rational,['1/4','1/2','1/8','1/8']))
        nonuniform_mean=sum((mu[h]*current[h] for h in range(K)),sp.zeros(1<<S))
        jointH=entropy(mu);condterms=[(-mu[h],mu[h]/p[sector[h]]) for h in range(K)]
        actual_cond=logs(condterms)
        controls['nonuniform_within_fiber']=dict(prior=list(map(str,mu)),
            current_mean=sparse(nonuniform_mean),sector_probabilities=list(map(str,p)),
            catalog_shannon=jointH,current_shannon=entropy(p),actual_conditional_shannon=actual_cond,
            weighted_log_fiber=vol,uniform_logfiber_formula_gap=logs([(sp.Rational(v),p) for p,v in entropy(p)+vol]+
                [(-sp.Rational(v),p) for p,v in jointH]),
            uniform_conditional_on_each_sector=False)
    return dict(name=meta['name'],spec=s,sector=sector,sector_count=S,current_cut=S,current_radiation=s['emission_order'][:S],
        current_hole=s['emission_order'][S:],catalog=rows,
        code=dict(logical_dimension=K,sector_dimensions=counts,exterior_sector_dimension=S,
            sector_encoding=sparse(V),one_hot_embedding=sparse(J),physical_encoding=sparse(physical),
            full_exterior_matrix_unit_compressions=compressions),
        current_partition=now,predictive_partition=future,forget_map=sector,
        same_current_different_future=witnesses,
        terminal_readout=dict(wires=s['emission_order'],axes=['z']*n,record='actual measured bits only',
            decode=decode,decoded_laws=[[str(p) for p in row] for row in decoded],
            resources=dict(gate_depth=0,measurement_rounds=1,instruction_depth=1,ancillas=0,
                measured_qubits=n,free_classical_processing=True)),
        statistics=stats,controls=controls)


def coherence_control():
    rows=[]
    s=dict(n=2,m=1,k=0,emission_order=[1,0],schedule=[dict(emitted=1,gates=[gate('h',0),gate('cx',0,1)]),dict(emitted=0,gates=[])])
    for d in range(2):
        st=initial_state(DenseState,n=2,m=1,k=0,diary=d)
        for step in s['schedule']:
            for g in step['gates']:st.gate(g['name'],*g['wires'])
        P=st.density([0,1]);R=st.density([1])
        st.gate('cx',0,1);st.gate('h',0)
        probs=[st.density([0,1])[i,i] for i in range(4)]
        rows.append(dict(diary=d,full=sparse(P),current=sparse(R),terminal_decoded_Z=list(map(str,probs))))
    return dict(spec=s,sector_dimensions=[1,1],catalog_scope='intersector coherent preparations, outside H1',
        rows=rows,current_equal=True,full_states_distinct=True,
        terminal_decoder=[gate('cx',0,1),gate('h',0)],
        dimension_only_full_density_claim=False)


def reached_image_control():
    joint=[[h,h] for h in range(2)]
    product_image=[[a,b] for a in range(2) for b in range(2)]
    return dict(joint_image=joint,cartesian_product=product_image,
        missing_pairs=[pair for pair in product_image if pair not in joint],is_cartesian_product=False)


def build_models():
    return dict(version=1,fixtures=[catalog_case(s) for s in specifications()],
        intersector_coherence=coherence_control(),reached_image_control=reached_image_control(),scope=dict(
            original_legal_preparations=True,common_source_independent_schedule=True,
            current_access='only emitted sector wires at sector cut',
            predictive_access='fixed legal remaining schedule then actual terminal Z law',
            equivalence='complete exact experimental laws; no single-sample density oracle',
            catalog='sector-diagonal one-hot computational basis catalog',
            prior='uniform catalog for unweighted fiber-volume/Shannon equality',
            exterior_algebra='actual full exterior algebra compressed to sector-constant logical diagonals',
            entropy_units='nats; exact rational linear combinations of prime logarithms',
            declared_area='log fiber dimension only',
            reached_image='actual constrained image; no automatic Cartesian-product identification',
            full_density_dimension_criterion=False,physical_area_law=False,hawking_temperature=False,
            full_T1_all_models_exhausted=False,semiclassical_formed_layer=False,gravitational_closure=False))
