import copy
import importlib.util
import json
from pathlib import Path

import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('quantum_control_checker',ROOT/'scripts/check_quantum_models.py')
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.mark.parametrize('mutation',['gate','purity','catalog','deficit'])
def test_independent_quantum_checker_rejects_changed_physics(mutation):
    payload=copy.deepcopy(json.loads((ROOT/'certificates/quantum_v1/non_clifford_control.json').read_text()))
    if mutation=='gate':payload['gate_word'][2]['name']='t'
    if mutation=='purity':payload['catalog'][1]['purity']='1'
    if mutation=='catalog':payload['catalog'].pop()
    if mutation=='deficit':payload['intrinsic_deficit_nats']['log_prime_coefficients']['2']='0'
    with pytest.raises(ValueError):checker.check_payload(payload)
