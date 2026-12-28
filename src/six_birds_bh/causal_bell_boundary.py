"""Exact original binary Bell channel and a distinct causal fine instrument.

The distributed parity circuit is enumerated from its actual local gates.
The finite matrices are not a substitute for the remaining field/source/
ownership/emission-clock adapter.
"""
from fractions import Fraction as Q
from itertools import product


def zero(d=4): return [[Q(0) for _ in range(d)] for _ in range(d)]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,t): return [[t*x for x in r] for r in a]
def transpose(a): return [list(r) for r in zip(*a)]
def mul(a,b): return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Q(0)) for j in range(len(b[0]))] for i in range(len(a))]
def trace(a): return sum((a[i][i] for i in range(len(a))),Q(0))
def encode(a): return [[str(x) for x in row] for row in a]
def outside(a): return [[sum((a[2*x+b][2*x+c] for x in range(2)),Q(0)) for c in range(2)] for b in range(2)]


def projectors():
    result=[]
    for z,x in product(range(2),repeat=2):
        v=[Q(0)]*4
        v[z]=Q(1)
        v[2+(1-z)]=Q((-1)**x)
        result.append([[v[i]*v[j]/Q(2) for j in range(4)] for i in range(4)])
    return result


def branches(a):
    ps=projectors(); p=ps[0]
    identity=[[Q(int(i==j)) for j in range(4)] for i in range(4)]
    q=add(identity,scale(p,-1))
    yes=mul(mul(p,a),p)
    binary_no=mul(mul(q,a),q)
    fine_no=zero()
    for v in ps[1:]:fine_no=add(fine_no,mul(mul(v,a),v))
    return [binary_no,yes],[fine_no,yes]


def distributed_kraus():
    # AB, ZZ ancilla pair, XX ancilla pair. Ancilla Bell amplitudes are1/2;
    # two AB-Hadamards before XX and two afterwards give another factor1/4.
    ks={''.join(map(str,s)):zero() for s in product(range(2),repeat=4)}
    for a,b,c,d,u,v,aa,bb in product(range(2),repeat=8):
        record=(c^a,c^b,d^u,d^v)
        phase=(-1)**(a*u+b*v+u*aa+v*bb)
        ks[''.join(map(str,record))][2*aa+bb][2*a+b]+=Q(phase,8)
    return ks


def build_certificate():
    witnesses=[]
    for a in range(2):
        rho=zero();rho[2*a][2*a]=1
        binary,fine=branches(rho)
        witnesses.append(dict(inside=a,input=encode(rho),input_outside=encode(outside(rho)),
            binary_outside=encode(outside(add(*binary))),fine_outside=encode(outside(add(*fine)))))
    ps=projectors();ks=distributed_kraus()
    basis=[]
    for i,j in product(range(4),repeat=2):
        x=zero();x[i][j]=1
        binary,fine=branches(x)
        basis.append(dict(row=i,column=j,binary_traces=[str(trace(b)) for b in binary],
                          fine_traces=[str(trace(b)) for b in fine]))
    lam=Q(1,3);sigma=zero()
    for i,j in product(range(2),repeat=2):sigma[3*i][3*j]=(1-lam*lam)*lam**(i+j)
    sigma[1][1]=lam**4
    # Local X on A, leaving the B input marginal exactly unchanged.
    xa=[[Q(int(i==(j^2))) for j in range(4)] for i in range(4)]
    flipped=mul(mul(xa,sigma),xa)
    p=[]
    for x in (sigma,flipped):
        binary,_=branches(x);p.append(outside(add(*binary))[1][1])
    contrast=p[0]-p[1]
    # SAME order and identity schedule, different independently prepared
    # spectator matchings. Purity minima give the exact Renyi-two maxima.
    purity_b=trace(mul(outside(sigma),outside(sigma)))
    purity_ab=trace(mul(sigma,sigma))
    curves=[]
    for pairs in [[(0,3),(1,4),(2,5)],[(0,1),(2,3),(4,5)]]:
        purities=[Q(1)]
        opened=[]
        for t in range(1,8):
            emitted=set(range(t-1))
            count=sum(int((a in emitted)!=(b in emitted)) for a,b in pairs)
            opened.append(count);purities.append(purity_b/Q(2**count))
        purities.append(purity_ab)
        curves.append(dict(order=['B']+['C'+str(j) for j in range(6)]+['A'],
            spectator_pairs=[list(p) for p in pairs], open_pairs=opened,
            radiation_purity=[str(x) for x in purities],
            first_maximum=purities.index(min(purities))))
    return dict(schema='bh-causal-bell-boundary-v1',
        original_instrument='binary Bell Luders, quantumABretained',
        witnesses=witnesses,
        distributed=dict(resources='two independent pre-shared Bell ancillas, prepared before separation',
            local_gates=dict(H=4,CX=4),preparation_gates=dict(H=2,CX=2),ancilla_Z_reads=4,
            communication='only exterior-to-interior two classical bits after local operations',
            kraus={s:encode(k) for s,k in ks.items()},
            rule='K_s=P_(zA xor zB,xA xor xB)/2',exterior_data_retained=True),
        terminal_operator_basis=basis,
        return_scope='terminal Bool+Ref afterdiscardingAB; no laterquantumABuse',
        robust_comparison=dict(label='comparison only, not installed actual field source',
            sigma=encode(sigma),flipped=encode(flipped),binary_outside_one=[str(x) for x in p],
            contrast=str(contrast),actual_distance_upper='37/500',
            causal_uniform_approximation_error_lower=str(contrast/2-Q(37,500)),
            requires='both source-controlled inputs and interiorX admitted; outside/native return is not already earned'),
        independent_spectator_clocks=curves,
        clock_scope='same emitted order/identity schedule/local AB source, different Clifford spectator formations; no joined physical Page clock asserted',
        scope='Original full quantum binary instrument fails no-signaling; fine instrument is a distinct terminal return. '
              'Finite mirror, physical source/ownership and emission/prePage adapters remain unfinished.')
