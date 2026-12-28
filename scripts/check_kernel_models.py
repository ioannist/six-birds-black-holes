#!/usr/bin/env python3
"""Independent reconstruction of full grids, hosts, KL and the A.2 expression."""
import hashlib
import json
from pathlib import Path

import sympy as sp
from check_information_models import (require, rational, probability, raw_kl,
                                      symbolic_equal, decode_log)

ROOT=Path(__file__).resolve().parents[1]
NAMES=('true','hawking','hawking_regularized','island','remnant')


def source_models(upstream):
    models={c['name']:(c['registers']['n'],c['registers']['m'] if c['registers']['quantum_diary'] else 0,
                        [c['entropy_bits']]) for c in upstream['circuits']}
    models['uniform_fixed_two_qubit_words']=(2,0,[[0,s,0] for s in
        upstream['two_qubit_state_orbit']['radiation_entropy_bits_at_t1']])
    return models


def expected_host(n,m,trajectories,t,name,eta,r):
    count=len(trajectories);size=(n+1)**2
    weights=(sp.Rational(1,count),)*count
    observations=tuple(t*(n+1)+s[t] for s in trajectories)
    def delta(target):return tuple(sp.Integer(z==target) for z in range(size))
    micro=tuple(delta(min(t+1,n)*(n+1)+s[min(t+1,n)]) for s in trajectories)
    matrix=[]
    for clock in range(n+1):
        for entropy in range(n+1):
            if clock==n:
                matrix.append(delta(clock*(n+1)+entropy));continue
            target=min(entropy+1,n)
            if name=='true':
                values=[s[clock+1] for s in trajectories]
                matrix.append(tuple(sp.Rational(values.count(z%(n+1)),count)
                    if z//(n+1)==clock+1 else sp.Integer(0) for z in range(size)))
            elif name=='hawking_regularized':
                matrix.append(tuple(eta/(n+1)+(1-eta)*int(z%(n+1)==target)
                    if z//(n+1)==clock+1 else sp.Integer(0) for z in range(size)))
            else:
                if name=='island':target=min(n,clock+1,n-clock-1+m)
                if name=='remnant' and clock>=n-r:target=entropy
                matrix.append(delta((clock+1)*(n+1)+target))
    return weights,observations,micro,tuple(matrix)


def check_row(row,n,expected,eta):
    data=row['audit']
    weights=probability(data['weights']);observations=tuple(data['observations'])
    micro=tuple(probability(p) for p in data['micro_rows'])
    kernel=tuple(probability(p) for p in data['kernel'])
    require((weights,observations,micro,kernel)==expected,'source-to-full-grid host/kernel')
    size=(n+1)**2
    require(len(kernel)==size and all(len(p)==size for p in kernel+micro),'fixed grid alphabet')
    marginal=tuple(sum(w for w,y in zip(weights,observations,strict=True) if y==a) for a in range(size))
    require(tuple(rational(v) for v in data['marginal'])==marginal,'marginal')
    conditional=tuple(probability(p) for p in data['conditional_rows'])
    require(len(conditional)==size and all(len(p)==size for p in conditional),'conditional grid')
    for y,w in enumerate(marginal):
        if w:
            actual=tuple(sum(weight*p[z] for weight,a,p in zip(weights,observations,micro,strict=True)
                             if a==y)/w for z in range(size))
            require(actual==conditional[y],'conditional future row')
    loss=intrinsic=mis=sp.Integer(0)
    for w,y,p in zip(weights,observations,micro,strict=True):
        if w:
            loss+=w*raw_kl(p,kernel[y]);intrinsic+=w*raw_kl(p,conditional[y])
    for w,p,k in zip(marginal,conditional,kernel,strict=True):
        if w:mis+=w*raw_kl(p,k)
    for name,value in [('predictive_loss',loss),('intrinsic_deficit',intrinsic),('misspecification',mis)]:
        require(symbolic_equal(value,decode_log(data[name])),name)
    require(symbolic_equal(loss,intrinsic+mis),'KL decomposition')
    if row['kernel_name'] in ('hawking','island','remnant'):
        p=sum(w*(1-v[kernel[y].index(1)]) for w,y,v in zip(weights,observations,micro,strict=True))
        require(rational(row['mismatch_probability'])==p,'deterministic mismatch probability')
        require((mis==sp.oo)==(p>0),'unregularized infinity iff positive mismatch')
        if not p:require(mis==0,'zero misspecification off mismatch set')
    t=row['time']
    if t==n:
        require(loss==intrinsic==mis==0,'terminal loss must vanish')
    if row['kernel_name']=='hawking_regularized' and t<n:
        record=row['regularization']
        p=sum(w*(1-v[(y//(n+1)+1)*(n+1)+min(y%(n+1)+1,n)])
              for w,y,v in zip(weights,observations,micro,strict=True))
        H=-sum(w*sum(v*sp.log(v) for v in row if v) for w,row in zip(marginal,conditional,strict=True) if w)
        a=sp.log((n+1)/eta);b=-sp.log(1-eta+eta/(n+1))
        expression=p*a+(1-p)*b-H
        require(rational(record['mismatch_probability'])==p,'mismatch probability')
        for field,value in [('conditional_entropy',H),('mismatch_cost',a),('match_cost',b),('expression',expression)]:
            require(symbolic_equal(decode_log(record[field]),value),field)
        require(symbolic_equal(mis,expression),'A.2 including conditional entropy')
        low=eta/(n+1);high=1-eta+low
        expected_bounds={'mismatch_cost_bounds':(1-low,1/low-1),
                         'match_cost_bounds':(1-high,1/high-1),'gap_bounds':(1-low/high,high/low-1)}
        for field,bounds in expected_bounds.items():
            require(tuple(rational(v) for v in record[field])==bounds,'proved rational log bounds')
    else:require('regularization' not in row,'emission-only regularization formula')


def check_payload(payload,upstream):
    require(payload['schema_version']==1 and payload['units']=='nats','kernel schema/units')
    eta=rational(payload['eta']);r=payload['remnant_size']
    require(eta==sp.Rational(1,4) and r==1,'fixed experiment parameters')
    models=source_models(upstream)
    expected={(name,t,k) for name,(n,_,_) in models.items() for t in range(n+1) for k in NAMES}
    expected.add(('stochastic_clocked_micro_row',0,'hawking_regularized'));seen=set()
    for row in payload['rows']:
        key=(row['model'],row['time'],row['kernel_name'])
        require(key in expected and key not in seen,'duplicate/unexpected kernel cell');seen.add(key)
        if row['model'] in models:
            n,m,trajectories=models[row['model']]
            ids=list(range(len(trajectories)))
            require(row['schedule_ids']==row['next_schedule_ids']==ids,'sampled schedule changed')
            host=expected_host(n,m,trajectories,row['time'],row['kernel_name'],eta,r)
        else:
            n=2
            host=expected_host(2,0,[[0,0,0]],0,'hawking_regularized',eta,r)
            host=(host[0],host[1],(tuple(sp.Rational(1,2) if z in (3,4) else sp.Integer(0) for z in range(9)),),host[3])
        check_row(row,n,host,eta)
    require(seen==expected,'missing kernel cells')
    return len(seen)


def main():
    base=ROOT/'certificates/kernels_v1'
    manifest=json.loads((base/'manifest.json').read_text())
    for kind in ('sources','artifacts'):
        for name,digest in manifest[kind].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {kind}: {name}')
    upstream=json.loads((ROOT/'certificates/small_v1/models.json').read_text())
    count=check_payload(json.loads((base/'models.json').read_text()),upstream)
    print(f'PASS: {count} full-grid kernel audits with independently reconstructed sources and exact logs.')


if __name__=='__main__':main()
