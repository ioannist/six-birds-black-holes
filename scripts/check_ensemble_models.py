#!/usr/bin/env python3
"""Independent exact projectors for the orbit and operator-image rows for large words."""
import hashlib
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path

import sympy as sp
from check_information_models import require,decode_log,symbolic_equal

ROOT=Path(__file__).resolve().parents[1]


def alphabet(n):
    return [[g,q] for g in ('h','s') for q in range(n)]+[
        ['cx',a,b] for a in range(n) for b in range(n) if a!=b]


def rotate(a,b,k):
    return ((a,b),(-b,a),(-a,-b),(b,-a))[k%4]


class ExactProjector:
    """Gaussian-integer dense density numerator over a fixed denominator 2^n."""
    def __init__(self,n,values=None):
        self.n=n;self.d=1<<n
        self.values=tuple(values) if values is not None else tuple(
            (self.d if i==0 else 0,0) for i in range(self.d*self.d))

    def gate(self,gate):
        name,a,*rest=gate;d=self.d;old=self.values;out=[]
        for i in range(d):
            for j in range(d):
                if name=='h':
                    bit=1<<a;i0=i&~bit;j0=j&~bit
                    terms=[old[i0*d+j0],old[i0*d+(j0|bit)],old[(i0|bit)*d+j0],old[(i0|bit)*d+(j0|bit)]]
                    signs=[1,(-1)**((j>>a)&1),(-1)**((i>>a)&1),(-1)**(((i>>a)&1)+((j>>a)&1))]
                    real=sum(s*v[0] for s,v in zip(signs,terms,strict=True))
                    imag=sum(s*v[1] for s,v in zip(signs,terms,strict=True))
                    require(real%2==imag%2==0,'non-dyadic stabilizer density')
                    out.append((real//2,imag//2))
                elif name=='s':
                    out.append(rotate(*old[i*d+j],((i>>a)&1)-((j>>a)&1)))
                elif name=='cx':
                    b=rest[0];ii=i^(((i>>a)&1)<<b);jj=j^(((j>>a)&1)<<b)
                    out.append(old[ii*d+jj])
                else:raise ValueError('not an orbit gate')
        self.values=tuple(out)

    def entropy(self,t):
        size=1<<t;reduced=[(0,0)]*(size*size)
        for i in range(self.d):
            for j in range(self.d):
                if i>>t==j>>t:
                    k=(i&(size-1))*size+(j&(size-1));a,b=reduced[k];c,d=self.values[i*self.d+j]
                    reduced[k]=(a+c,b+d)
        numerator=sum(a*a+b*b for a,b in reduced)
        candidates=[s for s in range(t+1) if numerator*(1<<s)==self.d*self.d]
        require(len(candidates)==1,'actual dense entropy not a certified integer')
        return candidates[0]


def group_density(n,group):
    size=1<<n;out=[(0,0)]*(size*size)
    require(len(group)==size and len({tuple(g) for g in group})==size,'complete distinct signed group')
    for x,z,phase in group:
        require(type(x) is type(z) is type(phase) is int and 0<=x<size and 0<=z<size and 0<=phase<4,'bounded signed Pauli')
        for j in range(size):
            k=(j^x)*size+j;a,b=out[k]
            c,d=rotate((-1)**((j&z).bit_count()),0,phase)
            out[k]=(a+c,b+d)
    return tuple(out)


def multiply_rows(left,right):
    """Per-coordinate X/Z multiplication, independent of packed update/rank."""
    x,z,p=left;u,v,q=right
    phase=(p+q+2*sum(a*b for a,b in zip(z,u,strict=True)))%4
    return tuple(a^b for a,b in zip(x,u,strict=True)),tuple(a^b for a,b in zip(z,v,strict=True)),phase


def image_row_products(row,gate):
    x,z,phase=row;n=len(x);name,a,*rest=gate
    result=((0,)*n,(0,)*n,phase)
    # Transform each X factor, then each Z factor, by its operator image.
    for kind,bits in [('x',x),('z',z)]:
        for wire,present in enumerate(bits):
            if not present:continue
            u=[0]*n;v=[0]*n;p=0
            (u if kind=='x' else v)[wire]=1
            if wire==a and name=='h':u[wire],v[wire]=v[wire],u[wire]
            if wire==a and name=='s' and kind=='x':v[wire]=1;p=1
            if name=='cx':
                b=rest[0]
                if wire==a and kind=='x':u[b]=1
                if wire==b and kind=='z':v[a]=1
            result=multiply_rows(result,(tuple(u),tuple(v),p))
    return result


@lru_cache(maxsize=None)
def local_image(name,x,z):
    gate=[name,0,1] if name=='cx' else [name,0]
    return image_row_products((x,z,0),gate)


def image_row(row,gate):
    # Disjoint tensor factors commute. Construct the local operator image from
    # X/Z products, then put it back in the unchanged other coordinates.
    x,z,phase=row;name,*wires=gate
    u,v,p=local_image(name,tuple(x[q] for q in wires),tuple(z[q] for q in wires))
    outx=list(x);outz=list(z)
    for q,a,b in zip(wires,u,v,strict=True):outx[q]=a;outz[q]=b
    return tuple(outx),tuple(outz),(phase+p)%4


def span_size(rows):
    """Set elimination with pivot-coordinate tuples; no production integer XOR."""
    pivots={}
    for raw in rows:
        row=set(i for i,b in enumerate(raw) if b)
        while row:
            pivot=min(row)
            if pivot not in pivots:pivots[pivot]=row;break
            row.symmetric_difference_update(pivots[pivot])
    return len(pivots)


def initial_rows(n,quantum):
    total=n+int(quantum);rows=[]
    for wire in range(total):
        rows.append(((0,)*total,tuple(int(q==wire) for q in range(total)),0))
    if quantum:
        rows=[image_row(r,['h',0]) for r in rows]
        rows=[image_row(r,['cx',0,n]) for r in rows]
    return rows


def word_trajectory(n,word,gates,quantum):
    rows=initial_rows(n,quantum);total=len(rows)
    for letter in word:
        require(type(letter) is int and 0<=letter<len(gates),'gate letter outside declared alphabet')
        rows=[image_row(r,gates[letter]) for r in rows]
    result=[]
    for t in range(n+1):
        restricted=[tuple(x[t:])+tuple(z[t:]) for x,z,_ in rows]
        result.append(t-total+span_size(restricted))
    return result


def interval(q,radius=Fraction(1,4)):
    return [str(max(Fraction(0),q-radius)),str(min(Fraction(1),q+radius))]


def check_summary(summary,trajectories,n,m):
    N=len(trajectories);tropical=[min(t,n-t+m) for t in range(n+1)]
    count=sum(s==tropical for s in trajectories)
    require(summary['sample_size']==N and summary['tropical_trajectory']==tropical,'summary law/trajectory')
    require(summary['tropical_count']==count and Fraction(summary['tropical_fraction'])==Fraction(count,N),'tropical count')
    marg=[{str(s):c for s,c in sorted(Counter(v[t] for v in trajectories).items())} for t in range(n+1)]
    require(summary['marginal_counts']==marg,'actual marginal counts')
    require(summary['maximal_mixed_counts']==[sum(s[t]==t for s in trajectories) for t in range(n+1)],'maximal mixedness is an instance property')
    saturation=Counter(next(t for t in range(n+1) if s[t]>=n-t+m-1) for s in trajectories)
    require(summary['saturation_counts']=={str(t):c for t,c in sorted(saturation.items())},'actual saturation distribution')
    require(len(summary['conditional_rows'])==n,'conditional clock coverage')
    for t,record in enumerate(summary['conditional_rows']):
        target=min(t+1,n-t-1+m);joint=Counter((s[t],s[t+1]) for s in trajectories)
        require(record['time']==t and record['island_target']==target,'island clock/target')
        require(len(record['rows'])==len(marg[t]),'conditional support coverage')
        H=sp.Integer(0);miss=0
        for row,(s,c) in zip(record['rows'],sorted((int(s),c) for s,c in marg[t].items()),strict=True):
            counts={str(z):joint[s,z] for z in range(n+1) if joint[s,z]}
            require(row['current']==s and row['count']==c and row['next_counts']==counts,'conditional source cell')
            require(row['probabilities']=={z:str(Fraction(k,c)) for z,k in counts.items()},'conditional row is a count ratio')
            require(Fraction(row['island_tv'])==1-Fraction(joint[s,target],c),'actual row TV')
            miss+=c-joint[s,target]
            H-=sum(sp.Rational(k,N)*sp.log(sp.Rational(k,c)) for k in counts.values())
        require(symbolic_equal(decode_log(record['conditional_entropy']),H),'conditional entropy')
        require(Fraction(record['island_mismatch_probability'])==Fraction(miss,N),'island mismatch mass')
        require(type(record['island_misspecification_infinite']) is bool and record['island_misspecification_infinite']==bool(miss),'point-kernel support loss')


def check_orbit(orbit):
    n=orbit['n'];require(n==3,'three-wire exhaustive experiment');gates=alphabet(n)
    require(orbit['gate_alphabet']==gates,'orbit alphabet')
    states=orbit['states'];N=len(states)
    require(N==1080 and len(orbit['words'])==len(orbit['transitions'])==len(orbit['trajectories'])==N,'orbit coverage')
    matrices=[];seen=set();trajectories=[]
    for group,word,s in zip(states,orbit['words'],orbit['trajectories'],strict=True):
        rho=ExactProjector(n)
        for letter in word:
            require(type(letter) is int and 0<=letter<len(gates),'reachable word letter')
            rho.gate(gates[letter])
        require(rho.values==group_density(n,group),'full physical source projector')
        require(rho.values not in seen,'duplicate physical orbit state');seen.add(rho.values);matrices.append(rho.values)
        actual=[rho.entropy(t) for t in range(n+1)];require(s==actual,'dense cut trajectory');trajectories.append(actual)
    start=ExactProjector(n).values;require(start in seen,'orbit contains starting state')
    for values,targets in zip(matrices,orbit['transitions'],strict=True):
        require(len(targets)==len(gates),'complete transition row')
        for gate,target in zip(gates,targets,strict=True):
            require(type(target) is int and 0<=target<N,'orbit target index')
            rho=ExactProjector(n,values);rho.gate(gate)
            require(rho.values==matrices[target],'full dense gate closure')
    check_summary(orbit['summary'],trajectories,n,0)
    return dict(states=N,transitions=N*len(gates),tropical_fraction=orbit['summary']['tropical_fraction'])


def check_confidence(confidence,experiments):
    require([e['n'] for e in experiments]==[8,10,12],'large size coverage')
    N=128;delta=Fraction(1,4)
    require(all(e['sample_size']==N for e in experiments),'batch sizes')
    events=sum(2*(1+(e['n']+1)**2+e['n']*(e['n']+1)**2) for e in experiments)
    require(confidence['event_count']==events and confidence['sample_size']==N,'union covers every event including unseen cells')
    require(Fraction(confidence['additive_radius'])==delta,'declared uncertainty radius')
    exponent=2*N*delta**2;require(Fraction(confidence['exponential_argument'])==exponent,'Hoeffding exponent')
    require(confidence['exp_lower_taylor_terms']==41,'exponential enclosure order')
    lower=sum((exponent**k/Fraction(factorial(k)) for k in range(41)),Fraction(0))
    require(Fraction(confidence['simultaneous_failure_upper'])==min(Fraction(1),2*events/lower),'rigorous rational failure bound')
    require(2*events/lower<Fraction(1,20),'bound below five percent under its IID premise')
    require('Independent ideal uniform word draws' in confidence['conditional_on'] and 'not prove' in confidence['prng_caveat'],'sampling premise remains explicit')


def check_intervals(summary,n):
    N=summary['sample_size'];claimed=summary['sampling_intervals']
    require(claimed['tropical_fraction']==interval(Fraction(summary['tropical_count'],N)),'tropical sampling interval')
    marg=[[interval(Fraction(c.get(str(s),0),N)) for s in range(n+1)] for c in summary['marginal_counts']]
    require(claimed['marginal_probabilities']==marg,'all marginal sampling intervals')
    expected=[]
    for record in summary['conditional_rows']:
        rows=[]
        for row in record['rows']:
            low,high=map(Fraction,interval(Fraction(row['count'],N)));cells=[]
            for s in range(n+1):
                a,b=map(Fraction,interval(Fraction(row['next_counts'].get(str(s),0),N)))
                cells.append([str(a/high),str(min(Fraction(1),b/low) if low else Fraction(1))])
            rows.append(dict(current=row['current'],intervals=cells))
        expected.append(dict(time=record['time'],rows=rows))
    require(claimed['conditional_probabilities']==expected,'conditional uncertainty uses marginal denominator')


def check_experiment(e):
    n=e['n'];gates=alphabet(n);require(e['gate_alphabet']==gates,'large alphabet')
    require(e['sample_size']==len(e['words'])==128 and e['word_length']==8*n*n,'word batch definition')
    require(e['seed']==20261023+n and all(len(w)==8*n*n for w in e['words']),'fixed word length/provenance')
    require([b['quantum_diary'] for b in e['branches']]==[False,True],'both diary branches')
    for branch in e['branches']:
        quantum=branch['quantum_diary'];m=int(quantum)
        require(branch['m']==branch['k']==1 and branch['formation_conditioned'] is True,'original conditioned source variant')
        require(len(branch['instances'])==128,'instance coverage')
        trajectories=[]
        for i,(word,instance) in enumerate(zip(e['words'],branch['instances'],strict=True)):
            require(instance['schedule_index']==instance['next_schedule_index']==i,'schedule index resampled')
            s=word_trajectory(n,word,gates,quantum);trajectories.append(s)
            require(instance['entropy_bits']==s,'independent operator-image trajectory')
            h=[t for t in range(n) if s[t+1]!=min(s[t]+1,n)]
            island=[t for t in range(n) if s[t+1]!=min(t+1,n-t-1+m)]
            rem=[t for t in range(n) if s[t+1]!=(min(s[t]+1,n) if t<n-1 else s[t])]
            sat=next(t for t in range(n+1) if s[t]>=n-t+m-1)
            require(instance['hawking']==h and instance['island']==island and instance['remnant_mismatches']==rem,'complete actual mismatch sets')
            require(instance['saturation']==sat and set(range(sat,n))<=set(h),'actual saturation tail')
            require(s[-1]==m,'conditioned terminal entropy, Ref retained')
        check_summary(branch['summary'],trajectories,n,m)
        check_intervals(branch['summary'],n)


def check_payload(data):
    require(data['schema_version']==1,'ensemble schema')
    check_confidence(data['confidence'],data['experiments'])
    result=check_orbit(data['orbit'])
    for e in data['experiments']:check_experiment(e)
    return result|dict(primary_trajectories=768)


def main():
    base=ROOT/'certificates/ensemble_v1';manifest=json.loads((base/'manifest.json').read_text())
    for kind in ('sources','artifacts'):
        for name,digest in manifest[kind].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {kind}: {name}')
    result=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS exact ensemble source/projector/operator-image check:',json.dumps(result,sort_keys=True),flush=True)


if __name__=='__main__':main()
