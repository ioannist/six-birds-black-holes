import copy
import importlib.util
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('check_small_models', ROOT/'scripts/check_small_models.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.mark.parametrize('mutation', ['entropy', 'transition', 'phase', 'word', 'counts', 'fraction'])
def test_dense_checker_rejects_corrupted_scientific_payload(mutation):
    payload = copy.deepcopy(json.loads((ROOT/'certificates/small_v1/models.json').read_text()))
    orbit = payload['two_qubit_state_orbit']
    if mutation == 'entropy': payload['circuits'][0]['entropy_bits'][1] = 1
    if mutation == 'transition': orbit['transitions'][0][0] = -1
    if mutation == 'phase': orbit['states'][0][0][2] = (orbit['states'][0][0][2]+2)%4
    if mutation == 'word':
        index = next(i for i, word in enumerate(orbit['words']) if word)
        orbit['words'][index] = []
    if mutation == 'counts': orbit['counts']['0'] += 1
    if mutation == 'fraction': orbit['tropical_fraction'] = '1'
    with pytest.raises(ValueError): checker.check_payload(payload)
