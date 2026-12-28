#!/usr/bin/env python3
"""Audit the actual exported trajectories and exact state-orbit ensemble."""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.information import audit, point


def main():
    upstream=ROOT/'certificates/small_v1/models.json'
    data=json.loads(upstream.read_text())
    eta=Fraction(1,4)
    rows=[]
    for circuit in data['circuits']:
        n=circuit['registers']['n'];size=n+1
        m=circuit['registers']['m'] if circuit['registers']['quantum_diary'] else 0
        for t in range(n):
            s=circuit['entropy_bits'][t];future=circuit['entropy_bits'][t+1]
            kernels={
                'true': [point(size,future) for _ in range(size)],
                'hawking': [point(size,min(y+1,n)) for y in range(size)],
                'island': [point(size,min(t+1,n-t-1+m)) for _ in range(size)],
                'hawking_regularized': [tuple((1-eta)*int(z==min(y+1,n))+eta/size
                    for z in range(size)) for y in range(size)]}
            for name,kernel in kernels.items():
                rows.append(dict(model=circuit['name'],time=t,kernel_name=name,
                    audit=audit([1],[s],[point(size,future)],kernel)))
    orbit=data['two_qubit_state_orbit']
    count=len(orbit['states']);size=3
    futures=[point(size,s) for s in orbit['radiation_entropy_bits_at_t1']]
    uniform=[Fraction(1,count)]*count
    for name,kernel in {
        'island':[point(size,1)],
        'true':[(Fraction(3,5),Fraction(2,5),Fraction(0))],
        'hawking_regularized':[(eta/size,1-eta+eta/size,eta/size)]}.items():
        rows.append(dict(model='uniform_two_qubit_state_orbit',time=0,kernel_name=name,
                         audit=audit(uniform,[0]*count,futures,kernel)))
    # Explicitly test 0*infinity on a zero-weight source and a reached kernel row.
    rows.append(dict(model='zero_source_support_loss',time=0,kernel_name='point_false',
        audit=audit([1,0],[0,0],[point(2,0),point(2,1)],[point(2,0)])))
    rows.append(dict(model='stochastic_micro_future',time=0,kernel_name='fair_kernel',
        audit=audit([Fraction(1,2)]*2,[0,0],
                    [point(2,0),(Fraction(1,2),Fraction(1,2))],
                    [(Fraction(1,2),Fraction(1,2))])))
    output=ROOT/'certificates/information_v1';output.mkdir(parents=True,exist_ok=True)
    path=output/'models.json'
    path.write_text(json.dumps(dict(schema_version=1,units='nats',eta=str(eta),
        scope='Exact rational/symbolic-log Python tables; source-to-Lean instance bridge remains open.',
        rows=rows),indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'src/six_birds_bh/information.py',upstream]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                  artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()})
    (output/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(rows)} exact loss audits, including tiny-ensemble and zero-source cases.')


if __name__=='__main__':main()
