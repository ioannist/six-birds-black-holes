#!/usr/bin/env python3
"""Independent signed source replay, code compression and rational-log audit.

The producer and DenseState are never imported. Original preparations are
replayed with signed stabilizers; current and terminal laws are partial traces.
Log coefficients use Fraction and integer trial division, independently of
SymPy's factorization used by the producer.
"""
import hashlib,json,sys
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_history_models import signed,lift,g
from check_coherent_models import reduced,require
from check_multiwire_program_models import gate_matrix,clean


def pack(x):
    x=sp.expand(x);a,b=sp.re(x),sp.im(x)
    require(a.is_Rational and b.is_Rational,'rational complex entries in these fixed fixtures')
    return [str(a),'0',str(b),'0']


def sparse(A):
    return dict(shape=[A.rows,A.cols],entries=[[i,j,pack(A[i,j])]
        for i in range(A.rows) for j in range(A.cols) if A[i,j]])


def prime_powers(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=out.get(n,0)+1
    return out


def logsum(terms):
    out=defaultdict(Fraction)
    for coefficient,argument in terms:
        coefficient,argument=Fraction(str(coefficient)),Fraction(str(argument))
        require(argument>0,'positive logarithm arguments')
        for p,e in prime_powers(argument.numerator).items():out[p]+=coefficient*e
        for p,e in prime_powers(argument.denominator).items():out[p]-=coefficient*e
    return [[p,str(v)] for p,v in sorted(out.items()) if v]


def H(probabilities):return logsum([(-Fraction(str(p)),p) for p in probabilities if p])
def part(values):
    return [[j for j,v in enumerate(values) if v==value] for i,value in enumerate(values)
        if value not in values[:i]]


def same(actual,expected,label):
    require(type(actual) is type(expected),label+' type')
    if type(expected) is dict:
        require(actual.keys()==expected.keys(),label+' fields')
        for k,v in expected.items():same(actual[k],v,label+'.'+k)
    elif type(expected) is list:
        require(len(actual)==len(expected),label+' coverage')
        for i,v in enumerate(expected):same(actual[i],v,label+'['+str(i)+']')
    else:require(actual==expected,label+' independently recomputed value')


def expected_spec(sector,S):
    K=len(sector);order=[K+i for i in range(S)]+list(range(K))
    return dict(n=K+S,m=K,k=0,purify_formation=False,quantum_diary=False,emission_order=order,
        schedule=[dict(emitted=q,gates=[g('cx',h,K+sector[h]) for h in range(K)] if t==0 else [])
            for t,q in enumerate(order)])


def replay(s,d,do_gates=True):
    return signed(dict(s,name='independent_horizon_source',diary=d,
        schedule=[dict(emitted=r['emitted'],gates=r['gates'] if do_gates else []) for r in s['schedule']]))


@lru_cache(maxsize=2)
def reconstruct(index):
    sector,S=([0,1,1,1],2) if index==0 else ([0,1],2)
    s=expected_spec(sector,S);K=len(sector);n=s['n'];rows=[];current=[];terminal=[]
    for h in range(K):
        P=replay(s,1<<h,False);Q=replay(s,1<<h)
        initial_index=1<<h;prepared_index=initial_index|(1<<(K+sector[h]))
        require(P[initial_index,initial_index]==1 and Q[prepared_index,prepared_index]==1,
            'original legal common copy word prepares actual one-hot sector source')
        R=reduced(Q,list(range(K,K+S)),n);T=reduced(Q,s['emission_order'],n)
        probabilities=[T[j,j] for j in range(1<<n)]
        require(all(v in [0,1] for v in probabilities) and sum(probabilities)==1,'actual complete terminal Z instrument law')
        rows.append(dict(label=h,diary=1<<h,initial=sparse(P),prepared=sparse(Q),
            current=sparse(R),terminal_density=sparse(T),terminal_Z=list(map(str,probabilities)),zero_cut=sparse(reduced(P,[],n))))
        current.append(R);terminal.append(probabilities)
    V=sp.zeros(K*S,K);J=sp.zeros(1<<n,K*S)
    for h in range(K):V[h+K*sector[h],h]=1
    for abstract in range(K*S):J[(1<<(abstract%K))|(1<<(K+abstract//K)),abstract]=1
    physical=J*V
    require(V.conjugate().T*V==sp.eye(K) and J.conjugate().T*J==sp.eye(K*S),'actual sector and physical code isometries')
    for h,row in enumerate(rows):
        require(row['prepared']==sparse(physical[:,h]*physical[:,h].conjugate().T),'actual source/code catalog diagram')
    compressions=[]
    for u,v in product(range(1<<S),repeat=2):
        M=sp.zeros(1<<S);M[u,v]=1
        C=physical.conjugate().T*lift(M,list(range(K,K+S)),n)*physical
        expected=sp.diag(*[int(u==v==1<<sector[h]) for h in range(K)])
        require(C==expected,'compression of every actual full exterior matrix unit')
        compressions.append(dict(exterior_row=u,exterior_column=v,logical=sparse(C)))
    decode=[]
    for bits in range(1<<n):
        diary=bits>>S
        selected=[h for h in range(K) if diary==2**h]
        decode.append(selected[0] if selected else 0)
    decoded=[[sum(probabilities[b] for b in range(1<<n) if decode[b]==h)
        for h in range(K)] for probabilities in terminal]
    require(decoded==[[int(h==j) for j in range(K)] for h in range(K)],'one actual source-independent terminal decoder, no source-index record')
    counts=[sum(int(q==t) for q in sector) for t in range(S)]
    prior=[sp.Rational(1,K)]*K;p=[sp.Rational(count,K) for count in counts]
    mean=sum(current,sp.zeros(1<<S))/K
    require([mean[1<<t,1<<t] for t in range(S)]==p,'actual moving-cut sector ensemble')
    vol=logsum([(Fraction(1,K),counts[q]) for q in sector]);purity=sp.trace(mean*mean)
    statistics=dict(prior=list(map(str,prior)),sector_probabilities=list(map(str,p)),current_mean=sparse(mean),
        catalog_shannon=H(prior),current_shannon=H(p),hidden_conditional_shannon=vol,
        current_fiber_volume=vol,predictive_fiber_volume=[],mixing=vol,declared_area_expectation=vol,
        radiation_purity=str(purity),radiation_renyi2_nats=logsum([(-1,purity)]),
        current_spectrum=sorted(map(str,[mean[i,i] for i in range(1<<S)])))
    require(statistics['catalog_shannon']==logsum([(1,K)]),'uniform catalog Shannon entropy')
    # Compare exact prime-log coefficients, without numeric logarithm fitting.
    rhs=defaultdict(Fraction)
    for prime,value in statistics['current_shannon']+vol:rhs[prime]+=Fraction(value)
    require([[prime,str(value)] for prime,value in sorted(rhs.items()) if value]==statistics['catalog_shannon'],
        'actual uniform Shannon/fiber chain rule')
    require(part(current)==[[h for h in range(K) if sector[h]==t] for t in range(S)] and
        part(terminal)==[[h] for h in range(K)],'actual current and predictive law quotients')
    controls=dict(identity_only=dict(cut=S,continuations=['identity at fixed cut'],partition=part(current),
            separates_catalog=all(len(group)==1 for group in part(current))),
        zero_resolution=dict(cut=0,radiation_wires=[],partition=[list(range(K))],current_shannon=[],fiber_volume=logsum([(1,K)])),
        singleton_fibers=all(count==1 for count in counts))
    if K==4:
        mu=[sp.Rational(1,4),sp.Rational(1,2),sp.Rational(1,8),sp.Rational(1,8)]
        weighted=sum((mu[h]*current[h] for h in range(K)),sp.zeros(1<<S))
        require(weighted==mean,'nonuniform within-fiber control retains original current density')
        conditional=logsum([(-mu[h],mu[h]/p[sector[h]]) for h in range(K)])
        require(conditional!=vol,'conditional uniformity is substantive')
        controls['nonuniform_within_fiber']=dict(prior=list(map(str,mu)),current_mean=sparse(weighted),
            sector_probabilities=list(map(str,p)),catalog_shannon=H(mu),current_shannon=H(p),
            actual_conditional_shannon=conditional,weighted_log_fiber=vol,
            uniform_logfiber_formula_gap=logsum([(Fraction(v),prime) for prime,v in H(p)+vol]+
                [(-Fraction(v),prime) for prime,v in H(mu)]),uniform_conditional_on_each_sector=False)
        require(controls['nonuniform_within_fiber']['uniform_logfiber_formula_gap']==[[2,'1/4']],
            'computed nonuniform conditional entropy gap')
        require(statistics['current_shannon']!=vol!=statistics['radiation_renyi2_nats'] and
            statistics['current_shannon']!=statistics['radiation_renyi2_nats'],'three distinct finite entropy readouts')
    return dict(name='uneven_1_3' if index==0 else 'singleton_fibers',spec=s,sector=sector,sector_count=S,current_cut=S,current_radiation=s['emission_order'][:S],
        current_hole=s['emission_order'][S:],catalog=rows,
        code=dict(logical_dimension=K,sector_dimensions=counts,exterior_sector_dimension=S,
            sector_encoding=sparse(V),one_hot_embedding=sparse(J),physical_encoding=sparse(physical),
            full_exterior_matrix_unit_compressions=compressions),
        current_partition=part(current),predictive_partition=part(terminal),forget_map=sector,
        same_current_different_future=[[h,j] for h in range(K) for j in range(h+1,K)
            if current[h]==current[j] and terminal[h]!=terminal[j]],
        terminal_readout=dict(wires=s['emission_order'],axes=['z']*n,record='actual measured bits only',decode=decode,
            decoded_laws=[list(map(str,row)) for row in decoded],resources=dict(gate_depth=0,measurement_rounds=1,
                instruction_depth=1,ancillas=0,measured_qubits=n,free_classical_processing=True)),
        statistics=statistics,controls=controls)


@lru_cache(maxsize=1)
def coherence():
    s=dict(n=2,m=1,k=0,emission_order=[1,0],schedule=[dict(emitted=1,gates=[g('h',0),g('cx',0,1)]),dict(emitted=0,gates=[])])
    rows=[];full=[];local=[]
    inverse=gate_matrix(2,g('h',0))*gate_matrix(2,g('cx',0,1))
    for d in range(2):
        P=signed(dict(s,name='independent_phase_source',diary=d,purify_formation=False,quantum_diary=False))
        R=reduced(P,[1],2);decoded=clean(inverse*P*inverse.conjugate().T)
        require(R==sp.eye(2)/2 and decoded[d,d]==1,'actual original intersector coherent control and terminal inverse')
        rows.append(dict(diary=d,full=sparse(P),current=sparse(R),terminal_decoded_Z=[str(decoded[j,j]) for j in range(4)]))
        full.append(P);local.append(R)
    require(full[0]!=full[1] and local[0]==local[1],'dimension-one sectors can hide phase outside H1')
    return dict(spec=s,sector_dimensions=[1,1],catalog_scope='intersector coherent preparations, outside H1',rows=rows,
        current_equal=True,full_states_distinct=True,terminal_decoder=[g('cx',0,1),g('h',0)],dimension_only_full_density_claim=False)


SCOPE=dict(original_legal_preparations=True,common_source_independent_schedule=True,
    current_access='only emitted sector wires at sector cut',
    predictive_access='fixed legal remaining schedule then actual terminal Z law',
    equivalence='complete exact experimental laws; no single-sample density oracle',
    catalog='sector-diagonal one-hot computational basis catalog',
    prior='uniform catalog for unweighted fiber-volume/Shannon equality',
    exterior_algebra='actual full exterior algebra compressed to sector-constant logical diagonals',
    entropy_units='nats; exact rational linear combinations of prime logarithms',declared_area='log fiber dimension only',
    reached_image='actual constrained image; no automatic Cartesian-product identification',
    full_density_dimension_criterion=False,physical_area_law=False,hawking_temperature=False,
    full_T1_all_models_exhausted=False,semiclassical_formed_layer=False,gravitational_closure=False)


def check_fixture(row,index):same(row,reconstruct(index),'horizon fixture '+str(index))
def check_payload(data):
    require(type(data) is dict and data.keys()=={'version','fixtures','intersector_coherence','reached_image_control','scope'},'horizon payload fields')
    same(data['version'],1,'version');same(data['scope'],SCOPE,'exact finite T1 scope')
    require(len(data['fixtures'])==2,'both declared nonempty horizon catalogs')
    for i,row in enumerate(data['fixtures']):check_fixture(row,i)
    same(data['intersector_coherence'],coherence(),'actual non-H1 phase control')
    reached=sorted({(h,h) for h in [0,1]})
    product_image=sorted(product({a for a,b in reached},{b for a,b in reached}))
    require(len(reached)<len(product_image),'reached-image rectangularity is substantive')
    same(data['reached_image_control'],dict(joint_image=[list(x) for x in reached],
        cartesian_product=[list(x) for x in product_image],
        missing_pairs=[list(x) for x in product_image if x not in reached],is_cartesian_product=False),
        'nonrectangular constrained catalog control')
    return dict(fixtures=2,original_sources=6,common_legal_schedules=2,actual_code_catalog_returns=6,
        exterior_matrix_unit_compressions=32,terminal_Z_laws=6,current_predictive_split_pairs=3,
        identity_only_controls=2,zero_resolution_controls=2,nonuniform_prior_controls=1,
        coherent_phase_sources=2,nonrectangular_reach_controls=1,physical_area_law=False,gravitational_closure=False)


def main():
    base=ROOT/'certificates/horizon_dictionary_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for path,digest in manifest[group].items():require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'horizon provenance '+path)
    print('PASS independent actual horizon source/code/quotient/entropy check: '+json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
