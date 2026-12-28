#!/usr/bin/env python3
"""Exact non-Clifford control for the Pauli spectral-invariance hypothesis."""
import hashlib
import json
import sys
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.circuits import DenseState,initial_state


def main():
    # W Z W†=H for W=S H T H S†. Apply controlled-H, then CX 1->0.
    word=[('sdg',(1,)),('h',(1,)),('tdg',(1,)),('h',(1,)),('s',(1,)),
          ('h',(1,)),('cx',(0,1)),('h',(1,)),
          ('sdg',(1,)),('h',(1,)),('t',(1,)),('h',(1,)),('s',(1,)),('cx',(1,0))]
    catalog=[]
    for f in range(4):
        state=initial_state(DenseState,n=2,k=2,formation=f)
        for name,wires in word:state.gate(name,*wires)
        rho=state.density([0]);p=state.purity([0])
        if p not in [1,sp.Rational(1,2)]:raise AssertionError('control lost exact entropy')
        catalog.append(dict(formation=f,radiation_density=[[str(rho[i,j]) for j in range(2)] for i in range(2)],
                            purity=str(p),entropy_bits=0 if p==1 else 1))
    payload=dict(schema_version=1,registers=dict(n=2,m=0,k=2),radiation_wire=0,
                 gate_word=[dict(name=name,wires=list(wires)) for name,wires in word],catalog=catalog,
                 current_entropy_bits=0,uniform_next_entropy_probabilities={'0':'1/2','1':'1/2'},
                 intrinsic_deficit_nats={'log_prime_coefficients':{'2':'1'}},
                 scope='Exact Python fixed Clifford+T word control. It refutes unitarity-only catalog spectral invariance; no generic Lean gate compiler or asymptotic statement is claimed.')
    output=ROOT/'certificates/quantum_v1';output.mkdir(parents=True,exist_ok=True)
    path=output/'non_clifford_control.json'
    path.write_text(json.dumps(payload,indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'src/six_birds_bh/circuits.py']
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                  artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()})
    (output/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated fixed Clifford+T control: purities',[c['purity'] for c in catalog])


if __name__=='__main__':main()
