#!/usr/bin/env python3
"""Exact three-wire orbit plus declared n=8,10,12 finite-depth word batches."""
import hashlib
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.ensembles import state_orbit,word_experiment,confidence_contract


def main():
    orbit=state_orbit(3)
    experiments=[word_experiment(n) for n in (8,10,12)]
    output=ROOT/'certificates/ensemble_v1';output.mkdir(exist_ok=True)
    path=output/'models.json'
    path.write_text(json.dumps(dict(schema_version=1,units='bits for physical entropy; nats for conditional Shannon entropy',
        scope='Exact three-qubit state orbit and exact empirical word-batch summaries; population uncertainty conditional on ideal IID gate-word sampling. No uniform Clifford/design or concentration limit claim.',
        orbit=orbit,experiments=experiments,confidence=confidence_contract(experiments)),indent=2,sort_keys=True)+'\n')
    sources=[Path(__file__).resolve(),ROOT/'src/six_birds_bh/ensembles.py',ROOT/'src/six_birds_bh/stabilizer.py',
             ROOT/'src/six_birds_bh/circuits.py',ROOT/'src/six_birds_bh/information.py']
    manifest=dict(sources={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        artifacts={str(path.relative_to(ROOT)):hashlib.sha256(path.read_bytes()).hexdigest()})
    (output/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(f'Generated complete {len(orbit["states"])}-state three-wire orbit and 768 primary trajectories at n=8,10,12.',flush=True)


if __name__=='__main__':main()
