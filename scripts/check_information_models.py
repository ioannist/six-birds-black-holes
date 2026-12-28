#!/usr/bin/env python3
"""Recompute finite loss tables with independent SymPy rational/log formulas."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]


def require(test,message):
    if not test: raise ValueError(message)


def rational(text):
    value=Fraction(text)
    require(str(value)==text,'noncanonical rational')
    return sp.Rational(value.numerator,value.denominator)


def probability(values):
    result=tuple(rational(v) for v in values)
    require(bool(result) and min(result)>=0 and sum(result)==1,'invalid law')
    return result


def raw_kl(p,q):
    result=sp.Integer(0)
    for a,b in zip(p,q,strict=True):
        if a==0: continue
        if b==0: return sp.oo
        result+=a*sp.log(a/b)
    return result


def symbolic_equal(a,b):
    if a==sp.oo or b==sp.oo: return a==b
    difference=sp.expand(a-b)
    if difference==0:return True
    # Clear rational coefficients, then use the positive-rational log product
    # identity. This independently avoids the generator's prime factorization.
    terms=[]
    for term in sp.Add.make_args(difference):
        coefficient,logarithm=term.as_coeff_Mul()
        if not coefficient.is_Rational or logarithm.func!=sp.log:return False
        argument=logarithm.args[0]
        if not argument.is_Rational or argument<=0:return False
        terms.append((coefficient,argument))
    denominator=sp.ilcm(*[coefficient.q for coefficient,_ in terms],1)
    product=sp.prod(argument**int(coefficient*denominator) for coefficient,argument in terms)
    return product==1


def decode_log(value):
    require(type(value.get('infinite')) is bool,'missing infinity discriminator')
    if value['infinite']:
        require(set(value)=={'infinite'},'infinite value has finite terms')
        return sp.oo
    require(set(value)=={'infinite','log_prime_coefficients'},'finite log schema')
    result=sp.Integer(0)
    for prime,coefficient in value['log_prime_coefficients'].items():
        p=int(prime)
        require(str(p)==prime and sp.isprime(p),'log basis not positive prime')
        c=rational(coefficient)
        require(c!=0,'noncanonical zero coefficient')
        result+=c*sp.log(p)
    return result


def expected_host(row,upstream,eta):
    """Independent return from the original trajectory/orbit certificate."""
    circuits={c['name']:c for c in upstream['circuits']}
    model,t,name=row['model'],row['time'],row['kernel_name']
    def delta(size,value):return tuple(sp.Integer(i==value) for i in range(size))
    if model in circuits:
        circuit=circuits[model];n=circuit['registers']['n'];size=n+1
        require(type(t) is int and 0<=t<n,'original trajectory time')
        current,future=circuit['entropy_bits'][t:t+2]
        m=circuit['registers']['m'] if circuit['registers']['quantum_diary'] else 0
        if name=='true':kernel=tuple(delta(size,future) for _ in range(size))
        elif name=='hawking':kernel=tuple(delta(size,min(y+1,n)) for y in range(size))
        elif name=='island':kernel=tuple(delta(size,min(t+1,n-t-1+m)) for _ in range(size))
        elif name=='hawking_regularized':
            kernel=tuple(tuple((1-eta)*int(z==min(y+1,n))+eta/size for z in range(size))
                         for y in range(size))
        else:raise ValueError('unknown original trajectory kernel')
        return (sp.Integer(1),),(current,),(delta(size,future),),kernel
    if model=='uniform_two_qubit_state_orbit':
        require(t==0,'orbit transition time')
        entropies=upstream['two_qubit_state_orbit']['radiation_entropy_bits_at_t1']
        count=len(entropies);size=3
        if name=='true':kernel=(tuple(sp.Rational(entropies.count(s),count) for s in range(size)),)
        elif name=='island':kernel=(delta(size,1),)
        elif name=='hawking_regularized':kernel=((eta/size,1-eta+eta/size,eta/size),)
        else:raise ValueError('unknown orbit kernel')
        return ((sp.Rational(1,count),)*count,(0,)*count,
                tuple(delta(size,s) for s in entropies),kernel)
    if (model,t,name)==('zero_source_support_loss',0,'point_false'):
        return (sp.Integer(1),sp.Integer(0)),(0,0),(delta(2,0),delta(2,1)),(delta(2,0),)
    require((model,t,name)==('stochastic_micro_future',0,'fair_kernel'),'unknown model cell')
    fair=(sp.Rational(1,2),)*2
    return fair,(0,0),(delta(2,0),fair),(fair,)


def check_payload(payload,upstream):
    require(payload['schema_version']==1 and payload['units']=='nats','information schema/units')
    eta=rational(payload['eta'])
    require(eta==sp.Rational(1,4),'v1 regularization parameter')
    expected={(c['name'],t,k) for c in upstream['circuits'] for t in range(c['registers']['n'])
              for k in ('true','hawking','island','hawking_regularized')}
    expected|={('uniform_two_qubit_state_orbit',0,k) for k in ('true','island','hawking_regularized')}
    expected.add(('zero_source_support_loss',0,'point_false'))
    expected.add(('stochastic_micro_future',0,'fair_kernel'))
    seen=set();checked=0
    for row in payload['rows']:
        key=(row['model'],row['time'],row['kernel_name'])
        require(key in expected and key not in seen,'unexpected/duplicate information cell')
        seen.add(key)
        data=row['audit']
        weights=probability(data['weights'])
        observations=data['observations']
        micro=tuple(probability(p) for p in data['micro_rows'])
        kernel=tuple(probability(p) for p in data['kernel'])
        require(len(weights)==len(observations)==len(micro),'source lengths')
        require(bool(kernel),'no macro rows')
        expected_weights,expected_observations,expected_micro,expected_kernel=expected_host(row,upstream,eta)
        require((weights,tuple(observations),micro,kernel)==
                (expected_weights,expected_observations,expected_micro,expected_kernel),'original model-to-host return')
        width=len(micro[0])
        require(all(len(p)==width for p in micro+kernel),'future alphabets')
        require(all(type(y) is int and 0<=y<len(kernel) for y in observations),'observation labels')
        marginal=tuple(sum(w for w,y in zip(weights,observations,strict=True) if y==a)
                       for a in range(len(kernel)))
        require(tuple(rational(v) for v in data['marginal'])==marginal,'marginal')
        conditional=tuple(probability(p) for p in data['conditional_rows'])
        require(len(conditional)==len(kernel) and all(len(p)==width for p in conditional),'conditional alphabet')
        for a,w in enumerate(marginal):
            if not w: continue
            actual=tuple(sum(weight*p[z] for weight,y,p in zip(weights,observations,micro,strict=True)
                             if y==a)/w for z in range(width))
            require(actual==conditional[a],'conditional row')
        loss=intrinsic=mis=sp.Integer(0)
        for w,y,p in zip(weights,observations,micro,strict=True):
            if w:
                loss+=w*raw_kl(p,kernel[y])
                intrinsic+=w*raw_kl(p,conditional[y])
        for w,c,k in zip(marginal,conditional,kernel,strict=True):
            if w:mis+=w*raw_kl(c,k)
        for name,actual in [('predictive_loss',loss),('intrinsic_deficit',intrinsic),('misspecification',mis)]:
            require(symbolic_equal(actual,decode_log(data[name])),f'{name} incorrect')
        require(symbolic_equal(loss,intrinsic+mis),'two-term decomposition')
        checked+=1
    require(seen==expected,'missing information cells')
    return checked


def main():
    base=ROOT/'certificates/information_v1'
    manifest=json.loads((base/'manifest.json').read_text())
    for kind in ('sources','artifacts'):
        for name,digest in manifest[kind].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {kind}: {name}')
    upstream=json.loads((ROOT/'certificates/small_v1/models.json').read_text())
    count=check_payload(json.loads((base/'models.json').read_text()),upstream)
    print(f'PASS: {count} information rows independently checked with exact rational/SymPy logs.')


if __name__=='__main__':main()
