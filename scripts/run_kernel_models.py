#!/usr/bin/env python3
"""Fixed-grid total-kernel audits on source trajectories and fixed sampled words."""
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.information import audit, point
from six_birds_bh.kernels import fixed_schedule_rows, kernels, regularized_record


def main():
    source=ROOT/'certificates/small_v1/models.json'
    data=json.loads(source.read_text());eta=Fraction(1,4);rows=[]
    for circuit in data['circuits']:
        n=circuit['registers']['n'];trajectory=circuit['entropy_bits']
        m=circuit['registers']['m'] if circuit['registers']['quantum_diary'] else 0
        matrix=kernels(n,[point(n+1,s) for s in trajectory[1:]],m=m,eta=eta)
        rows+=fixed_schedule_rows(circuit['name'],n,[trajectory],matrix,eta)
    # A full word is sampled once and executed before the first emission;
    # neither the word nor its index is resampled at later clocks.
    entropies=data['two_qubit_state_orbit']['radiation_entropy_bits_at_t1']
    count=len(entropies)
    future=[tuple(Fraction(entropies.count(s),count) for s in range(3)),point(3,0)]
    rows+=fixed_schedule_rows('uniform_fixed_two_qubit_words',2,[[0,s,0] for s in entropies],
                              kernels(2,future,eta=eta),eta)
    # Genuinely stochastic micro-row, distinct from hidden deterministic draws.
    size=9;weights=[Fraction(1)];observations=[0]
    micro=[tuple(Fraction(1,2) if z in (3,4) else Fraction(0) for z in range(size))]
    matrix=kernels(2,[point(3,0),point(3,0)],eta=eta)['hawking_regularized']
    result=audit(weights,observations,micro,matrix)
    rows.append(dict(model='stochastic_clocked_micro_row',time=0,kernel_name='hawking_regularized',
                     audit=result,regularization=regularized_record(2,eta,weights,observations,micro,result)))
    output=ROOT/'certificates/kernels_v1';output.mkdir(exist_ok=True)
    target=output/'models.json'
    target.write_text(json.dumps(dict(schema_version=1,units='nats',eta=str(eta),remnant_size=1,
        scope='Total fixed clock/entropy grid. Uniform state-orbit words sampled once per trajectory; not uniform Clifford group. General Lean laws and independent Python source reconstruction, without a generic Python/JSON interpreter proof.',
        rows=rows),indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'src/six_birds_bh/kernels.py',ROOT/'src/six_birds_bh/information.py',source]
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                  artifacts={str(target.relative_to(ROOT)):hashlib.sha256(target.read_bytes()).hexdigest()})
    (output/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated {len(rows)} fixed-grid kernel audits, including absorbing and stochastic rows.')


if __name__=='__main__':main()
