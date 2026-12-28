#!/usr/bin/env python3
"""Independent exhaustive rational state-path and finite-observation checker.

No producer is imported. The lift is rebuilt from its block-kernel formula;
all state-path tuples (including zero-mass tuples) are exhausted to extract
positive support. Set partitions are constructed as blocks, independently of
the producer's restricted-growth recursion. Observation laws use integer
multiplicity counts, then exact rational normalization and canonical hashing.
"""
import hashlib,json,sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SCOPE=dict(state_order='z=2*x+phase; x=0,1,2,3; phase=false,true',
    scan='one autonomous fair random-scan process: false coin updates state, true coin flips clock',
    P3='conditional ordered histories and phase-kernel noncommutation; no stationary one-time law separation',
    P6='literal path reversal with the SAME kernel and initial law; coordinatewise recordings',
    observations='coordinatewise path recordings; no Markov lumpability assumption or reverse schedule substitution',
    horizon_bound=5,partition_coverage='all 4140 finite partitions of eight states, up to output relabeling',
    stationary_lift='uniform product 1/4 times 1/2; normalized, detailed balanced, reversible',
    strobe='separate externally fixed AB deterministic process; stationary but nonreciprocal',
    point_start='same scan kernel, nonstationary point preparation; boundary hypothesis control',
    entropy='support-sensitive extended KL: positive forward/reverse-zero gives infinity',
    conditional_order_is_autonomous_reversal=False,one_time_uniform_separation=False,
    finite_audit_proves_all_horizons=False,quantum_control_compiler=False,BMS=False,gravitational_closure=False)
LEAN_DIR='review/exploration/P38_PROTOCOL_STANDALONE/'
SOURCE_PATHS=['src/six_birds_bh/horizon_protocol.py','src/six_birds_bh/__init__.py',
    'scripts/run_horizon_protocol_models.py','scripts/check_horizon_protocol_models.py','tests/test_horizon_protocol.py',
    LEAN_DIR+'Main.lean',LEAN_DIR+'SOURCE_SELECTION.json']+[
        LEAN_DIR+'SixBirds/'+name+'.lean' for name in ['ProtocolTrap','Markov','Entropy','EntropyPositivity',
            'PathEntropy','PathLaw','ExtendedEntropy','PathObservation']]


def require(b,label):
    if not b:raise ValueError(label)


def same(a,b,label):
    require(type(a) is type(b),label+' type')
    if type(b) is dict:
        require(a.keys()==b.keys(),label+' fields')
        for k,v in b.items():same(a[k],v,label+'.'+k)
    elif type(b) is list:
        require(len(a)==len(b),label+' coverage')
        for i,v in enumerate(b):same(a[i],v,label+'['+str(i)+']')
    else:require(a==b,label+' independently recomputed value')


def phase_action(p,x):
    if not p:return 2 if x==1 else 1 if x==2 else x
    return 3 if x==2 else 2 if x==3 else x


@lru_cache(maxsize=3)
def parameters(which):
    if which=='strobe':
        P=tuple(tuple(F(int(y==phase_action(True,phase_action(False,x)))) for y in range(4)) for x in range(4))
        return (F(1,4),)*4,P
    P=tuple(tuple(F(int(x==y and q==1-p)+int(p==q and y==phase_action(bool(p),x)),2)
        for y in range(4) for q in range(2)) for x in range(4) for p in range(2))
    mu=tuple(F(1,8) if which=='autonomous' else F(int(z==2)) for z in range(8))
    return mu,P


def weight(mu,P,path):
    if not mu[path[0]]:return F(0)
    if any(not P[i][j] for i,j in zip(path,path[1:])):return F(0)
    p=mu[path[0]]
    for i,j in zip(path,path[1:]):p*=P[i][j]
    return p


@lru_cache(maxsize=3)
def path_laws(which):
    mu,P=parameters(which);laws=[]
    for T in range(6):
        positive={}
        for path in product(range(len(P)),repeat=T+1):
            p=weight(mu,P,path)
            if p:positive[path]=p
        require(sum(positive.values())==1,'normalized complete finite path carrier')
        laws.append(positive)
    return laws


def audited_law(law,T,d):
    one_way=[p for p in law if not law.get(p[::-1],F(0))]
    equal=all(law.get(p[::-1],F(0))==mass for p,mass in law.items())
    if one_way:score='infinity'
    else:require(equal,'no unsupported finite-nonzero KL shortcut');score='0'
    return dict(horizon=T,full_path_carrier_size=d**(T+1),positive_paths=[dict(states=list(p),probability=str(mass),
        reverse_probability=str(law.get(p[::-1],F(0)))) for p,mass in sorted(law.items())],support_count=len(law),
        normalization=str(sum(law.values())),reversal_equal=equal,extended_KL=score,
        one_way_witness=list(min(one_way)) if one_way else None)


@lru_cache(maxsize=3)
def reconstruct_process(which):
    mu,P=parameters(which);d=len(P);step=[sum(mu[x]*P[x][y] for x in range(d)) for y in range(d)]
    flux=[[mu[x]*P[x][y] for y in range(d)] for x in range(d)]
    symmetric=all(flux[x][y]==flux[y][x] for x,y in product(range(d),repeat=2))
    reciprocal=all((flux[x][y]>0)==(flux[y][x]>0) for x,y in product(range(d),repeat=2))
    stationary=list(mu)==step
    require(all(sum(row)==1 and all(v>=0 for v in row) for row in P),'actual stochastic kernel')
    require(sum(mu)==1 and all(v>=0 for v in mu),'actual initial probability')
    if stationary:
        require(symmetric or not reciprocal,'support-sensitive stationary EPR only, no numerical fitting')
        epr='0' if symmetric else 'infinity'
    else:epr=None
    name={'autonomous':'stationary_autonomous_scan','strobe':'separate_deterministic_AB_strobe','point_start':'same_scan_nonstationary_point_start'}[which]
    labels=list(range(4)) if which=='strobe' else [[x,bool(p)] for x in range(4) for p in range(2)]
    return dict(name=name,state_labels=labels,initial=list(map(str,mu)),kernel=[list(map(str,row)) for row in P],
        row_sums=[str(sum(row)) for row in P],stationary_step=list(map(str,step)),stationary=stationary,
        detailed_balance=symmetric,reciprocal_support=reciprocal,transition_flux=[list(map(str,row)) for row in flux],
        stationary_EPR=epr,horizons=[audited_law(law,T,d) for T,law in enumerate(path_laws(which))])


@lru_cache(maxsize=1)
def reconstruct_ordered():
    kernel=lambda p:[[F(int(y==phase_action(p,x))) for y in range(4)] for x in range(4)]
    KA,KB=kernel(False),kernel(True)
    AB=[[F(int(y==phase_action(True,phase_action(False,x)))) for y in range(4)] for x in range(4)]
    BA=[[F(int(y==phase_action(False,phase_action(True,x)))) for y in range(4)] for x in range(4)]
    difference=[[AB[x][y]-BA[x][y] for y in range(4)] for x in range(4)]
    require(difference[1][3]==1 and AB!=BA,'actual noncommuting phase actions')
    mu,P=parameters('autonomous');hist=[]
    for name,p in [('AB',False),('BA',True)]:
        x=1;phase=p;states=[2*x+int(phase)]
        for coin in [False,True,False]:
            if coin:phase=not phase
            else:x=phase_action(phase,x)
            states.append(2*x+int(phase))
        fwd=weight(mu,P,states);rev=weight(mu,P,list(reversed(states)))
        require(fwd==rev==F(1,64),'same autonomous process forward and literal reversed path masses')
        hist.append(dict(order=name,initial_system=1,initial_phase=p,coins=[False,True,False],states=states,
            initial_mass='1/8',probability_given_initial='1/8',event_mass=str(fwd),same_process_reverse_mass=str(rev),
            endpoint_system=x,endpoint_phase=phase,endpoint_given_record=[str(int(i==x)) for i in range(4)]))
    uni=[F(1,4)]*4
    def end(P):return list(map(str,[sum(uni[x]*P[x][y] for x in range(4)) for y in range(4)]))
    require(end(AB)==end(BA)==['1/4']*4,'uniform one-time laws do not separate the phase order')
    return dict(phase_A=[phase_action(False,x) for x in range(4)],phase_B=[phase_action(True,x) for x in range(4)],
        kernel_A=[list(map(str,row)) for row in KA],kernel_B=[list(map(str,row)) for row in KB],
        AB=[list(map(str,row)) for row in AB],BA=[list(map(str,row)) for row in BA],commutator=[list(map(str,row)) for row in difference],
        P3=dict(row=1,column=3,signed_entry='1',absolute_entry='1',positive=True),histories=hist,
        uniform_one_time=dict(initial=['1/4']*4,after_A=end(KA),after_B=end(KB),after_AB=end(AB),after_BA=end(BA),separates=False),
        route=dict(order_records=['AB','BA'],endpoint_systems=[3,2],current_sectors=[False,False],
            current_equal=True,endpoints_equal=False,endpoint_descends_to_current=False))


@lru_cache(maxsize=1)
def all_partitions():
    blocks=[((0,),)]
    for x in range(1,8):
        enlarged=[]
        for bs in blocks:
            for b in range(len(bs)):
                enlarged.append(bs[:b]+(bs[b]+(x,),)+bs[b+1:])
            enlarged.append(bs+((x,),))
        blocks=enlarged
    maps=[]
    for bs in blocks:
        labels=[next(i for i,block in enumerate(bs) if x in block) for x in range(8)]
        maps.append(labels)
    require(len(maps)==len({tuple(f) for f in maps})==4140,'all Bell(8) distinct finite partitions')
    return sorted(maps)


def observed_law(f,T):
    law=path_laws('autonomous')[T]
    require(len(set(law.values()))==1,'fair-coin complete trajectory masses uniform at fixed T')
    counts=Counter(tuple(f[z] for z in path) for path in law)
    unit=next(iter(law.values()))
    return {path:n*unit for path,n in counts.items()}


def recording_digest(recorded):
    # Serialization is the certificate's declared canonical exact path-law format.
    payload=[[list(path),str(recorded[path])] for path in sorted(recorded)]
    return hashlib.sha256(json.dumps(payload,separators=(',',':')).encode('utf-8')).hexdigest()


@lru_cache(maxsize=128)
def reconstruct_partition(index):
    f=all_partitions()[index];rows=[]
    for T in range(6):
        recorded=observed_law(f,T)
        require(sum(recorded.values())==1,'actual normalized observation recording law')
        require(all(recorded.get(p[::-1],F(0))==mass for p,mass in recorded.items()),'same-process observed path law reversal, not changed protocol')
        rows.append(dict(horizon=T,support_count=len(recorded),normalization='1',reversal_equal=True,
            extended_KL='0',law_sha256=recording_digest(recorded)))
    return dict(record_map=f,block_count=len(set(f)),horizon_audits=rows)


@lru_cache(maxsize=5)
def reconstruct_named(index):
    maps=[('constant',[0]*8),('system',[z//2 for z in range(8)]),('clock',[z%2 for z in range(8)]),
        ('current_sector',[int(z//2==0) for z in range(8)]),('full',list(range(8)))]
    name,f=maps[index]
    return dict(name=name,record_map=f,horizons=[audited_law(observed_law(f,T),T,len(set(f))) for T in range(6)])


def check_process(row,which):same(row,reconstruct_process(which),'protocol process '+which)
def check_ordered(row):same(row,reconstruct_ordered(),'same-process conditional ordered histories')
def check_partition(row,index):same(row,reconstruct_partition(index),'finite partition '+str(index))
def check_named(row,index):same(row,reconstruct_named(index),'named coordinatewise observation '+str(index))


@lru_cache(maxsize=1)
def reconstruct_controls():
    scan_mu,scan=parameters('autonomous');strobe_mu,strobe=parameters('strobe');point_mu,point=parameters('point_start')
    strobe_scores={audited_law(law,T,4)['extended_KL'] for T,law in enumerate(path_laws('strobe')) if T>0}
    require(strobe_scores=={'infinity'},'every declared positive horizon of separate strobe is support singular')
    return dict(strobe_one_way_path=[1,3],strobe_forward=str(weight(strobe_mu,strobe,[1,3])),
        strobe_reverse=str(weight(strobe_mu,strobe,[3,1])),point_one_way_path=[2,4],
        point_forward=str(weight(point_mu,point,[2,4])),point_reverse=str(weight(point_mu,point,[4,2])),
        stationary_lift_KL=audited_law(path_laws('autonomous')[1],1,8)['extended_KL'],
        strobe_positive_horizon_KL=next(iter(strobe_scores)),
        point_horizon_one_KL=audited_law(path_laws('point_start')[1],1,8)['extended_KL'],
        same_process_kernel_for_point_start=point==scan,same_process_kernel_for_strobe=strobe==scan,
        stationary_one_time_uniform_does_not_imply_reversibility=reconstruct_process('strobe')['stationary'] and
            not reconstruct_process('strobe')['detailed_balance'])


def check_controls(row):same(row,reconstruct_controls(),'hypothesis and process-identity controls')


def check_payload(data):
    keys={'version','scope','autonomous','scan_mechanism','ordered_histories','named_observations','all_finite_partitions','strobe','point_start','controls'}
    require(type(data) is dict and data.keys()==keys,'protocol exact payload fields')
    same(data['version'],1,'version');same(data['scope'],SCOPE,'finite protocol exact scope')
    for which in ['autonomous','strobe','point_start']:check_process(data[which],which)
    moves=[]
    for x,p in product(range(4),range(2)):moves.append([2*phase_action(bool(p),x)+p,2*x+1-p])
    same(data['scan_mechanism'],dict(coin_values=[False,True],coin_probabilities=['1/2','1/2'],move_table=moves),'actual fair coin mechanism')
    check_ordered(data['ordered_histories'])
    require(type(data['named_observations']) is list and len(data['named_observations'])==5,'five named finite recording maps')
    for i,row in enumerate(data['named_observations']):check_named(row,i)
    require(type(data['all_finite_partitions']) is list and len(data['all_finite_partitions'])==4140,'complete finite observation quotient coverage')
    for i,row in enumerate(data['all_finite_partitions']):check_partition(row,i)
    check_controls(data['controls'])
    return dict(states=8,horizons=6,autonomous_positive_paths=504,point_start_positive_paths=63,strobe_positive_paths=24,
        all_finite_partitions=4140,partition_horizon_laws=24840,named_observation_horizon_laws=30,
        conditional_ordered_histories=2,P3='1',stationary_autonomous_EPR='0',stationary_autonomous_path_KL='0',
        separate_strobe_positive_horizon_KL='infinity',nonstationary_boundary_horizon_one_KL='infinity',quantum_control_compiler=False)


def check_manifest(manifest):
    require(type(manifest) is dict and set(manifest)=={'sources','artifacts'},'protocol manifest fields')
    require(set(manifest['sources'])==set(SOURCE_PATHS),'complete producer/checker/test/frozen Lean source provenance')
    require(set(manifest['artifacts'])=={'certificates/horizon_protocol_v1/models.json'},'complete protocol artifact provenance')
    for group in ['sources','artifacts']:
        for path,digest in manifest[group].items():require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'protocol provenance '+path)


def main():
    base=ROOT/'certificates/horizon_protocol_v1';check_manifest(json.loads((base/'manifest.json').read_text()))
    print('PASS independent exact protocol path/observation audit: '+json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
