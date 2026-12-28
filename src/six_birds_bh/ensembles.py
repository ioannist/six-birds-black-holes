"""Declared finite state orbits and reproducible finite-depth word experiments.

Uniform state-orbit, uniform finite word law, and empirical word batch are
different measures. No uniform Clifford or design-order assertion is made.
"""
from collections import Counter, deque
from fractions import Fraction
from math import factorial
from random import Random

from .circuits import initial_state, mismatch_sets
from .information import LogValue
from .stabilizer import StabilizerState


def gate_alphabet(n):
    return [(name,(q,)) for name in ('h','s') for q in range(n)]+[
        ('cx',(a,b)) for a in range(n) for b in range(n) if a!=b]


def summarize(trajectories,n,m=0):
    count=len(trajectories)
    if not count or any(len(s)!=n+1 or s[0]!=0 for s in trajectories):
        raise ValueError('invalid trajectory family')
    tropical=[min(t,n-t+m) for t in range(n+1)]
    tropical_count=sum(s==tropical for s in trajectories)
    marginal=[];rows=[]
    for t in range(n+1):
        marginal.append({str(s):c for s,c in sorted(Counter(v[t] for v in trajectories).items())})
        if t==n:continue
        joint=Counter((v[t],v[t+1]) for v in trajectories)
        conditional=[];H=LogValue();miss=0
        target=min(t+1,n-t-1+m)
        for s,c in sorted(Counter(v[t] for v in trajectories).items()):
            next_counts={str(z):joint[s,z] for z in range(n+1) if joint[s,z]}
            tv=1-Fraction(joint[s,target],c)
            miss+=c-joint[s,target]
            for z,k in next_counts.items():
                H+=LogValue.log(Fraction(k,c)).scale(-Fraction(k,count))
            conditional.append(dict(current=s,count=c,next_counts=next_counts,
                probabilities={z:str(Fraction(k,c)) for z,k in next_counts.items()},
                island_tv=str(tv)))
        rows.append(dict(time=t,island_target=target,rows=conditional,
                         island_mismatch_probability=str(Fraction(miss,count)),
                         conditional_entropy=H.json(),island_misspecification_infinite=bool(miss)))
    return dict(sample_size=count,tropical_trajectory=tropical,tropical_count=tropical_count,
        tropical_fraction=str(Fraction(tropical_count,count)),marginal_counts=marginal,
        conditional_rows=rows,
        maximal_mixed_counts=[sum(s[t]==t for s in trajectories) for t in range(n+1)],
        saturation_counts={str(t):c for t,c in sorted(Counter(
            mismatch_sets(s,n,m)['saturation'] for s in trajectories).items())})


def state_orbit(n):
    """Exhaust the declared gate orbit and export actual reachability/closure."""
    gates=gate_alphabet(n);start=StabilizerState(n);first=start.key()
    states={first:start.generators};words={first:()};queue=deque([first])
    while queue:
        key=queue.popleft()
        for i,(name,wires) in enumerate(gates):
            state=StabilizerState(n,states[key]);state.gate(name,*wires);image=state.key()
            if image not in states:
                states[image]=state.generators;words[image]=words[key]+(i,);queue.append(image)
    keys=sorted(states);index={key:i for i,key in enumerate(keys)};transitions=[];trajectories=[]
    for key in keys:
        row=[]
        for name,wires in gates:
            state=StabilizerState(n,states[key]);state.gate(name,*wires);row.append(index[state.key()])
        transitions.append(row)
        state=StabilizerState(n,states[key])
        trajectories.append([state.entropy_bits(range(t)) for t in range(n+1)])
    return dict(n=n,ensemble='uniform complete state orbit; one preparation word per state',
        scope='Full physical projectors and closure independently checked; not a uniform Clifford sampler theorem.',
        gate_alphabet=[[name,*wires] for name,wires in gates],
        states=[[list(p) for p in key] for key in keys],words=[list(words[key]) for key in keys],
        transitions=transitions,trajectories=trajectories,summary=summarize(trajectories,n))


def word_experiment(n,count=128,seed=20261023):
    gates=gate_alphabet(n);rng=Random(seed+n);length=8*n*n
    words=[[rng.randrange(len(gates)) for _ in range(length)] for _ in range(count)]
    branches=[]
    for quantum in (False,True):
        trajectories=[];instances=[]
        for i,word in enumerate(words):
            state=initial_state(StabilizerState,n=n,m=1,k=1,quantum_diary=quantum)
            for g in word:state.gate(gates[g][0],*gates[g][1])
            s=[state.entropy_bits(range(t)) for t in range(n+1)]
            trajectories.append(s)
            mismatch=mismatch_sets(s,n,int(quantum))
            remnant=[t for t in range(n) if s[t+1]!=(min(s[t]+1,n) if t<n-1 else s[t])]
            instances.append(dict(schedule_index=i,next_schedule_index=i,entropy_bits=s,
                remnant_mismatches=remnant,**mismatch))
        summary=summarize(trajectories,n,int(quantum))
        summary['sampling_intervals']=sampling_intervals(summary,n)
        branches.append(dict(quantum_diary=quantum,m=1,k=1,formation_conditioned=True,
            instances=instances,summary=summary))
    return dict(n=n,sample_size=count,seed=seed+n,word_length=length,
        ensemble='IID uniform gate letters at fixed word length (ideal sampling target)',
        realization='Python Random with declared seed; finite batch is reproducible, IID randomness is not formally certified',
        schedule='entire sampled word on physical hole before emission zero; emit wires in numerical order; no later gates',
        gate_alphabet=[[name,*wires] for name,wires in gates],words=words,branches=branches)


def sampling_intervals(summary,n):
    N=summary['sample_size'];radius=Fraction(1,4)
    def bounds(q):return max(Fraction(0),q-radius),min(Fraction(1),q+radius)
    def encode(values):return [str(v) for v in values]
    marginals=[[encode(bounds(Fraction(c.get(str(s),0),N))) for s in range(n+1)]
               for c in summary['marginal_counts']]
    conditional=[]
    for record in summary['conditional_rows']:
        rows=[]
        for row in record['rows']:
            lo,hi=bounds(Fraction(row['count'],N));cells=[]
            for s in range(n+1):
                low,high=bounds(Fraction(row['next_counts'].get(str(s),0),N))
                cells.append(encode((low/hi,min(Fraction(1),high/lo) if lo else Fraction(1))))
            rows.append(dict(current=row['current'],intervals=cells))
        conditional.append(dict(time=record['time'],rows=rows))
    return dict(tropical_fraction=encode(bounds(Fraction(summary['tropical_count'],N))),
                marginal_probabilities=marginals,conditional_probabilities=conditional)


def confidence_contract(experiments):
    """Simultaneous additive bounds on unconditioned event probabilities.

    The finite batch frequencies themselves are exact. The population reading
    is conditional on ideal IID draws from each declared uniform word law.
    No row is assigned a narrow conditional bound when its denominator is small.
    """
    count=experiments[0]['sample_size'];delta=Fraction(1,4)
    if any(e['sample_size']!=count for e in experiments):raise ValueError('unequal batch sizes')
    events=sum(2*(1+(e['n']+1)**2+e['n']*(e['n']+1)**2) for e in experiments)
    exponent=2*count*delta*delta
    # exp(x) >= sum_{k=0}^{40} x^k/k! for x>=0; exact rational upper bound.
    exp_lower=sum((exponent**k/Fraction(factorial(k)) for k in range(41)),Fraction(0))
    failure=min(Fraction(1),2*events/exp_lower)
    return dict(conditional_on='Independent ideal uniform word draws across sample indices; no uniform Clifford/design assumption',
        prng_caveat='The fixed seeded PRNG batch does not prove the ideal IID sampling premise.',
        method='Two-sided Hoeffding and union bound; includes every tropical, marginal and joint-cell event, including unobserved cells',
        event_count=events,additive_radius=str(delta),sample_size=count,
        exponential_argument=str(exponent),exp_lower_taylor_terms=41,
        simultaneous_failure_upper=str(failure),
        conditional_row_interval_rule='joint lower/(marginal upper), joint upper/(marginal lower); clip to [0,1], use [0,1] if marginal lower is zero')
