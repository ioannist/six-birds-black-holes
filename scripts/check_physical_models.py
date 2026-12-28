#!/usr/bin/env python3
"""Reconstruct source words and check full dense generator images and cut purity.

This checker imports neither the tableau backend nor its rank/packing/exporter.
Generated Lean literals are parsed back and matched entrywise to checked data.
"""
import hashlib
import itertools
import json
import re
import sys
from functools import reduce
from operator import xor
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.circuits import DenseState


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expected_sources(scientific):
    def prep(options):
        n, m, k = (options.get(key,0) for key in ['n','m','k'])
        quantum, purified = options.get('quantum_diary',False), options.get('purify_formation',False)
        gates = []
        for q in range(m):
            if quantum: gates += [[0,q,0],[5,q,n+q]]
            elif (options.get('diary',0) >> q) & 1: gates.append([3,q,0])
        for j in range(k):
            q = m+j
            if purified: gates += [[0,q,0],[5,q,n+int(quantum)*m+j]]
            elif (options.get('formation',0) >> j) & 1: gates.append([3,q,0])
        return n+int(quantum)*m+int(purified)*k, gates
    result = []
    for i,case in enumerate(scientific['circuits']):
        require(len(case['schedule'])==case['registers']['n'],'source schedule length')
        total, gates = prep(case['registers'])
        radiation, active = [], set(range(case['registers']['n']))
        codes = dict(h=0,s=1,sdg=2,x=3,z=4,cx=5)
        for clock in range(case['registers']['n']+1):
            result.append((case['name']+'@'+str(clock),dict(kind='trajectory',index=i,clock=clock),
                           total,list(gates),list(radiation),case['entropy_bits'][clock]))
            if clock < case['registers']['n']:
                step = case['schedule'][clock]
                require(step['emitted'] in active,'illegal source emission')
                for g in step['gates']:
                    require(set(g['wires'])<=active,'illegal source gate support')
                    gates.append([codes[g['name']],g['wires'][0],g['wires'][1] if g['name']=='cx' else 0])
                radiation.append(step['emitted'])
                active.remove(step['emitted'])
    controls = [dict(n=2,m=1,k=1,diary=1,purify_formation=True),
                dict(n=2,m=1,k=1,quantum_diary=True,formation=1),
                dict(n=2,m=1,k=1,quantum_diary=True,purify_formation=True)]
    stages = [[],[[0,0,0],[5,0,1],[1,1,0]],[[0,1,0]]]
    for case, options in enumerate(controls):
        total, gates = prep(options)
        for stage, extra in enumerate(stages):
            gates += extra
            for cut, radiation in enumerate([[],[0],[1],[0,1]]):
                result.append((f'formation-{case}@{stage}/cut-{cut}',
                    dict(kind='formation_control',index=case,stage=stage,cut=cut),
                    total,list(gates),radiation,None))
    return result


def pauli_matrix(n, x, z, phase):
    matrix = sp.zeros(1 << n)
    for j in range(1 << n):
        matrix[j ^ x,j] = sp.I**phase * (-1)**((j & z).bit_count())
    return matrix


def check_payload(payload, scientific=None):
    source = ROOT/'certificates/small_v1/models.json'
    if scientific is None: scientific = json.loads(source.read_text())
    require(payload['schema_version']==1,'physical schema')
    require(payload['source_artifact_sha256']=={'certificates/small_v1/models.json':
            hashlib.sha256(source.read_bytes()).hexdigest()},'original artifact binding')
    expected = expected_sources(scientific)
    require(len(payload['packets'])==len(expected)==49,'physical coverage')
    # Validate every source/encoding field before the more expensive matrices.
    for packet,(identifier,origin,total,gates,radiation,claim) in zip(payload['packets'],expected):
        require(packet['id']==identifier and packet['source']==origin,'source identity')
        require(packet['total_wires']==total and packet['radiation']==radiation,'register/cut source')
        data = packet['input']
        require(data['gates']==gates,'source word changed')
        require(all(type(v) is int and v>=0 for g in data['gates'] for v in g),'gate number')
        require(type(data['radiation_mask']) is int and data['radiation_mask']==sum(1<<q for q in radiation),
                'radiation mask source')
        require(type(data['claimed']) is int and 0<=data['claimed']<=len(radiation),'claimed range')
        if claim is not None: require(data['claimed']==claim,'original trajectory readout')
        require(len(data['rows'])==total and len(packet['generators'])==total,'row count')
        require(all(type(v) is int and 0<=v<1<<(2*total) for v in data['rows']),'row bounds')
        for p in packet['generators']:
            require(len(p)==3 and all(type(v) is int for v in p),'generator format')
            require(0<=p[0]<1<<total and 0<=p[1]<1<<total and 0<=p[2]<4,'generator bounds')
        outside = ((1<<total)-1) ^ data['radiation_mask']
        require(data['rows']==[(x & outside) | ((z & outside)<<total) for x,z,_ in packet['generators']],
                'original padded mask expression')

    cache = {}
    names = ['h','s','sdg','x','z','cx']
    for packet in payload['packets']:
        n, data = packet['total_wires'], packet['input']
        key = (n,tuple(map(tuple,data['gates'])))
        if key not in cache:
            columns = []
            for basis in range(1<<n):
                dense = DenseState(n)
                dense.vector = [sp.Integer(i==basis) for i in range(1<<n)]
                for code,a,b in data['gates']:
                    dense.gate(names[code],*(a,b) if code==5 else (a,))
                columns.append(sp.Matrix(dense.vector))
            unitary = sp.Matrix.hstack(*columns)
            transported = [(unitary*pauli_matrix(n,0,1<<q,0)*unitary.conjugate().T).applyfunc(sp.simplify)
                           for q in range(n)]
            cache[key] = (columns[0],transported)
        vector, transported = cache[key]
        for p, actual in zip(packet['generators'],transported):
            require(pauli_matrix(n,*p)==actual,'full signed generator recognition')
        dense = DenseState(n)
        dense.vector = list(vector)
        require(dense.purity(packet['radiation'])==sp.Rational(1,1<<data['claimed']),'actual dense purity')
        image = {reduce(xor,(row for row,c in zip(data['rows'],coefficients) if c),0)
                 for coefficients in itertools.product([0,1],repeat=n)}
        rank = len(image).bit_length()-1
        require(len(image)==1<<rank and data['claimed']==len(packet['radiation'])-(n-rank),
                'independent coefficient-image rank')
    return dict(packets=len(expected),trajectory_readouts=13,formation_controls=36,full_source_words=len(cache))


def check_generated(payload, text, data_hash):
    require('-- Physical data SHA256: '+data_hash in text,'generated artifact binding')
    definitions = re.findall(r'^def input_(\d+) : PhysicalRankInput := ⟨\[(.*?)\],(\d+),\[(.*?)\],(\d+)⟩$',text,re.M)
    require(len(definitions)==len(payload['packets']),'generated literal coverage')
    for i,(index,gates,mask,rows,claim) in enumerate(definitions):
        data = dict(gates=json.loads('['+gates.replace('⟨','[').replace('⟩',']')+']'),
                    radiation_mask=int(mask),rows=json.loads('['+rows+']'),claimed=int(claim))
        require(int(index)==i and data==payload['packets'][i]['input'],'generated literal mismatch')
        expected = f'theorem accepted_{i} : checkPhysicalInput {payload["packets"][i]["total_wires"]} input_{i}=true := by decide'
        require(expected in text,'generated kernel acceptance statement')


def main():
    base = ROOT/'certificates/physical_v1'
    manifest = json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for path,digest in manifest[group].items():
            require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'changed '+group+': '+path)
    target = base/'models.json'
    payload = json.loads(target.read_text())
    result = check_payload(payload)
    check_generated(payload,(ROOT/'lean/SixBirdsBH/Examples/PhysicalSamples.lean').read_text(),
                    hashlib.sha256(target.read_bytes()).hexdigest())
    print('PASS: physical source/dense/Lean literal bridge:',json.dumps(result,sort_keys=True))


if __name__=='__main__':
    main()
