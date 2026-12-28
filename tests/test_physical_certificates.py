import copy
import hashlib
import importlib.util
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('check_physical_models',ROOT/'scripts/check_physical_models.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.mark.parametrize('mutation',['word','row','phase','high_bit','row_count','claim','reference','coverage','source_hash'])
def test_physical_source_checker_rejects_corruptions(mutation):
    payload = json.loads((ROOT/'certificates/physical_v1/models.json').read_text())
    first = payload['packets'][0]
    if mutation=='word': first['input']['gates']=[[3,0,0]]
    if mutation=='row': first['input']['rows'][0] ^= 1
    if mutation=='phase': first['generators'][0][2] ^= 2
    if mutation=='high_bit': first['input']['rows'][0] |= 1 << (2*first['total_wires'])
    if mutation=='row_count': first['input']['rows'].pop()
    if mutation=='claim': first['input']['claimed']=1
    if mutation=='reference': payload['packets'][-1]['total_wires']=2
    if mutation=='coverage': payload['packets'].pop()
    if mutation=='source_hash': payload['source_artifact_sha256']['certificates/small_v1/models.json']='0'*64
    with pytest.raises(ValueError): checker.check_payload(payload)


def test_generated_kernel_literals_are_bound_to_scientific_values():
    path = ROOT/'certificates/physical_v1/models.json'
    payload = json.loads(path.read_text())
    text = (ROOT/'lean/SixBirdsBH/Examples/PhysicalSamples.lean').read_text()
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    checker.check_generated(payload,text,digest)
    wrong = copy.deepcopy(payload)
    wrong['packets'][0]['input']['rows'][0] ^= 1
    with pytest.raises(ValueError): checker.check_generated(wrong,text,digest)
