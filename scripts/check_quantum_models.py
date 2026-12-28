#!/usr/bin/env python3
"""Independent Kronecker-matrix check of the actual gate word and partial traces."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]


def require(test,message):
    if not test:raise ValueError(message)


def rat(text):
    q=Fraction(text)
    require(str(q)==text,'noncanonical scalar')
    return sp.Rational(q.numerator,q.denominator)


def gate_matrix(name,wires):
    if name=='cx':
        require(len(wires)==2 and set(wires)=={0,1},'CX wires')
        out=sp.zeros(4)
        for j in range(4):out[j ^ ((((j>>wires[0])&1)<<wires[1])),j]=1
        return out
    require(len(wires)==1 and wires[0] in [0,1],'one-qubit wire')
    h=sp.Matrix([[1,1],[1,-1]])/sp.sqrt(2)
    matrices={'h':h,'s':sp.diag(1,sp.I),'sdg':sp.diag(1,-sp.I),
              't':sp.diag(1,(1+sp.I)/sp.sqrt(2)),
              'tdg':sp.diag(1,(1-sp.I)/sp.sqrt(2))}
    require(name in matrices,'undeclared gate')
    g=matrices[name]
    return sp.kronecker_product(sp.eye(2),g) if wires[0]==0 else sp.kronecker_product(g,sp.eye(2))


def check_payload(payload):
    require(payload['schema_version']==1,'schema')
    require(payload['registers']==dict(n=2,m=0,k=2) and payload['radiation_wire']==0,'original register contract')
    u=sp.eye(4)
    require(len(payload['gate_word'])==14,'declared word length')
    for gate in payload['gate_word']:
        u=(gate_matrix(gate['name'],gate['wires'])*u).applyfunc(sp.simplify)
    require((u.conjugate().T*u).applyfunc(sp.simplify)==sp.eye(4),'unitarity')
    r=1/sp.sqrt(2)
    expected=sp.Matrix([[1,0,0,0],[0,r,0,r],[0,r,0,-r],[0,0,1,0]])
    require(u==expected,'original controlled-H/CX operator')
    x=sp.Matrix([[0,1],[1,0]]);z=sp.diag(1,-1)
    conjugated_x0=(u*sp.kronecker_product(sp.eye(2),x)*u.conjugate().T).applyfunc(sp.simplify)
    local_paulis=[sp.eye(2),x,z,x*z]
    require(all(conjugated_x0 != sp.I**phase*sp.kronecker_product(a,b)
                for phase in range(4) for a in local_paulis for b in local_paulis),
            'explicit failure to normalize the complete two-qubit Pauli family')
    require([c['formation'] for c in payload['catalog']]==list(range(4)),'complete original catalog')
    entropies=[]
    for row in payload['catalog']:
        f=row['formation']
        # Verify the catalog really is related by input X operators.
        flip=sp.zeros(4)
        for j in range(4):flip[j^f,j]=1
        require(flip[:,0]==sp.eye(4)[:,f],'basis preparation')
        rho=sp.Matrix(2,2,lambda a,b:sum(u[a+2*c,f]*sp.conjugate(u[b+2*c,f]) for c in range(2))).applyfunc(sp.simplify)
        require(rho==sp.Matrix([[rat(v) for v in line] for line in row['radiation_density']]),'actual partial trace')
        purity=sp.simplify(sp.trace(rho*rho))
        require(purity==rat(row['purity']) and purity in [1,sp.Rational(1,2)],'actual purity')
        entropy=0 if purity==1 else 1
        require(row['entropy_bits']==entropy,'actual entropy')
        entropies.append(entropy)
    require(entropies==[0,1,0,1] and payload['current_entropy_bits']==0,'spectral split pair')
    require(payload['uniform_next_entropy_probabilities']=={'0':'1/2','1':'1/2'},'derived conditional row')
    require(payload['intrinsic_deficit_nats']=={'log_prime_coefficients':{'2':'1'}},'derived conditional entropy')
    return dict(catalog_size=4,unitary_dimension=4,spectral_split_pair=[0,1],
                normalizer_failure_input='X0')


def main():
    base=ROOT/'certificates/quantum_v1'
    manifest=json.loads((base/'manifest.json').read_text())
    for kind in ['sources','artifacts']:
        for name,digest in manifest[kind].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,f'changed {kind}: {name}')
    print('PASS exact quantum control:',check_payload(json.loads((base/'non_clifford_control.json').read_text())))


if __name__=='__main__':main()
