"""Exact finite Protocol Trap recordings for the frozen P38 eight-state model.

The autonomous random scan, an externally fixed strobe, and a nonstationary
boundary preparation are distinct experiments. All arithmetic is rational.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import hashlib,json

A=[0,2,1,3]
B=[0,1,3,2]
HORIZONS=range(6)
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


def encode(x,p):return 2*x+int(p)
def move(z,coin):
    x,p=divmod(z,2)
    return encode(x,not p) if coin else encode((B if p else A)[x],p)


def scan_kernel():
    P=[[Q(0) for _ in range(8)] for _ in range(8)]
    for z in range(8):
        for coin in [False,True]:P[z][move(z,coin)]+=Q(1,2)
    return P


def deterministic_kernel(action):return [[Q(int(action[x]==y)) for y in range(4)] for x in range(4)]
def matrix_product(M,N):return [[sum(M[i][k]*N[k][j] for k in range(len(N))) for j in range(len(N[0]))] for i in range(len(M))]
def push(mu,P):return [sum(mu[i]*P[i][j] for i in range(len(mu))) for j in range(len(mu))]
def matrix(P):return [list(map(str,row)) for row in P]


def supported_paths(mu,P,T):
    rows={(i,):p for i,p in enumerate(mu) if p}
    for _ in range(T):
        rows={path+(j,):v*P[path[-1]][j] for path,v in rows.items() for j in range(len(P)) if P[path[-1]][j]}
    return rows


def path_mass(mu,P,path):
    p=mu[path[0]]
    for i,j in zip(path,path[1:]):p*=P[i][j]
    return p


def KL(law,reversed_law):
    if any(p and not reversed_law.get(path,Q(0)) for path,p in law.items()):return 'infinity'
    if all(p==reversed_law.get(path,Q(0)) for path,p in law.items()):return '0'
    raise ValueError('unexpected nonzero finite KL in these fixed fixtures')


def law_row(law,T,d):
    rev={path:law.get(path[::-1],Q(0)) for path in law}
    witness=next((list(p) for p in sorted(law) if not rev[p]),None)
    return dict(horizon=T,full_path_carrier_size=d**(T+1),positive_paths=[dict(states=list(p),probability=str(v),
        reverse_probability=str(rev[p])) for p,v in sorted(law.items())],support_count=len(law),normalization=str(sum(law.values())),
        reversal_equal=all(law[p]==rev[p] for p in law),extended_KL=KL(law,rev),one_way_witness=witness)


def process(name,mu,P,labels):
    step=push(mu,P);flux=[[mu[i]*P[i][j] for j in range(len(P))] for i in range(len(P))]
    reversible=all(flux[i][j]==flux[j][i] for i,j in product(range(len(P)),repeat=2))
    reciprocal=all(bool(flux[i][j])==bool(flux[j][i]) for i,j in product(range(len(P)),repeat=2))
    stationary=step==mu;rows=[law_row(supported_paths(mu,P,T),T,len(P)) for T in HORIZONS]
    if stationary and not reversible and reciprocal:raise ValueError('unexpected finite nonzero EPR in fixed fixtures')
    return dict(name=name,state_labels=labels,initial=list(map(str,mu)),kernel=matrix(P),
        row_sums=list(map(str,map(sum,P))),stationary_step=list(map(str,step)),stationary=stationary,
        detailed_balance=reversible,reciprocal_support=reciprocal,transition_flux=matrix(flux),
        stationary_EPR=('0' if reversible else 'infinity') if stationary else None,horizons=rows)


def observe(law,f):
    out=defaultdict(Q)
    for path,p in law.items():out[tuple(f[i] for i in path)]+=p
    return dict(out)


def digest(law):
    rows=[[list(path),str(p)] for path,p in sorted(law.items())]
    return hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()


def partitions():
    def extend(prefix,maximum):
        if len(prefix)==8:yield prefix;return
        for label in range(maximum+2):yield from extend(prefix+[label],max(maximum,label))
    return list(extend([0],0))


def observations(laws):
    maps=[('constant',[0]*8),('system',[z//2 for z in range(8)]),('clock',[z%2 for z in range(8)]),
        ('current_sector',[int(z//2==0) for z in range(8)]),('full',list(range(8)))]
    named=[dict(name=name,record_map=f,horizons=[law_row(observe(law,f),T,len(set(f))) for T,law in enumerate(laws)]) for name,f in maps]
    allrows=[]
    for f in partitions():
        audits=[]
        for T,law in enumerate(laws):
            recorded=observe(law,f)
            audits.append(dict(horizon=T,support_count=len(recorded),normalization=str(sum(recorded.values())),
                reversal_equal=all(recorded.get(p[::-1],Q(0))==v for p,v in recorded.items()),
                extended_KL=KL(recorded,{p:recorded.get(p[::-1],Q(0)) for p in recorded}),law_sha256=digest(recorded)))
        allrows.append(dict(record_map=f,block_count=max(f)+1,horizon_audits=audits))
    return named,allrows


def ordered_histories(P):
    rows=[]
    for name,phase in [('AB',False),('BA',True)]:
        z=encode(1,phase);path=[z]
        for coin in [False,True,False]:path.append(move(path[-1],coin))
        end=path[-1]//2
        rows.append(dict(order=name,initial_system=1,initial_phase=phase,coins=[False,True,False],states=path,
            initial_mass='1/8',probability_given_initial='1/8',event_mass=str(path_mass([Q(1,8)]*8,P,path)),
            same_process_reverse_mass=str(path_mass([Q(1,8)]*8,P,path[::-1])),endpoint_system=end,
            endpoint_phase=bool(path[-1]%2),endpoint_given_record=[str(int(x==end)) for x in range(4)]))
    KA=deterministic_kernel(A);KB=deterministic_kernel(B);AB=matrix_product(KA,KB);BA=matrix_product(KB,KA);uniform=[Q(1,4)]*4
    return dict(phase_A=A,phase_B=B,kernel_A=matrix(KA),kernel_B=matrix(KB),AB=matrix(AB),BA=matrix(BA),
        commutator=matrix([[AB[i][j]-BA[i][j] for j in range(4)] for i in range(4)]),
        P3=dict(row=1,column=3,signed_entry='1',absolute_entry='1',positive=True),histories=rows,
        uniform_one_time=dict(initial=list(map(str,uniform)),after_A=list(map(str,push(uniform,KA))),
            after_B=list(map(str,push(uniform,KB))),after_AB=list(map(str,push(uniform,AB))),
            after_BA=list(map(str,push(uniform,BA))),separates=False),
        route=dict(order_records=['AB','BA'],endpoint_systems=[3,2],current_sectors=[False,False],
            current_equal=True,endpoints_equal=False,endpoint_descends_to_current=False))


def build_models():
    P=scan_kernel();mu=[Q(1,8)]*8;labels=[[x,bool(p)] for x in range(4) for p in range(2)]
    histories=ordered_histories(P);AB=matrix_product(deterministic_kernel(A),deterministic_kernel(B))
    laws=[supported_paths(mu,P,T) for T in HORIZONS];named,allparts=observations(laws)
    return dict(version=1,scope=SCOPE,
        autonomous=process('stationary_autonomous_scan',mu,P,labels),
        scan_mechanism=dict(coin_values=[False,True],coin_probabilities=['1/2','1/2'],
            move_table=[[move(z,coin) for coin in [False,True]] for z in range(8)]),
        ordered_histories=histories,named_observations=named,all_finite_partitions=allparts,
        strobe=process('separate_deterministic_AB_strobe',[Q(1,4)]*4,AB,list(range(4))),
        point_start=process('same_scan_nonstationary_point_start',[Q(int(z==encode(1,False))) for z in range(8)],P,labels),
        controls=dict(strobe_one_way_path=[1,3],strobe_forward='1/4',strobe_reverse='0',
            point_one_way_path=[encode(1,False),encode(2,False)],point_forward='1/2',point_reverse='0',
            stationary_lift_KL='0',strobe_positive_horizon_KL='infinity',point_horizon_one_KL='infinity',
            same_process_kernel_for_point_start=True,same_process_kernel_for_strobe=False,
            stationary_one_time_uniform_does_not_imply_reversibility=True))
