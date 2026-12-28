"""Reject omitted programs, wrong language classes and false physical returns."""
import copy
import hashlib
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import check_decoder_coverage as audit


@pytest.fixture(scope='module')
def packet():
    load = lambda name: json.loads((ROOT / name).read_text())
    data = load(audit.MODEL)
    return (data, load(audit.INPUTS['multiwire']), load(audit.INPUTS['quantum']),
            {role: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
             for role, path in audit.INPUTS.items()})


@pytest.mark.parametrize('corruption', [
    'missing_parallel_prefix', 'wrong_native_word_index', 'missing_zero_terminal',
    'wrong_terminal_bit_order', 'wrong_terminal_row', 'false_classical_handler',
    'false_classical_effect', 'free_quantum_postprocess', 'missing_quantum_output',
    'measurement_admitted', 'hidden_measurement_bill', 'wrong_native_depth',
    'false_gate_grade', 'free_ancilla', 'wrong_input_join',
])
def test_reject_false_original_catalogue(packet, corruption):
    data, multiwire, quantum, pins = packet
    changed = copy.deepcopy(data)
    first = changed['prefixes'][0]
    fresh_idle = next(p for p in changed['prefixes'] if p['ancillas'] == 1 and not p['word'])
    if corruption == 'missing_parallel_prefix':
        index = next(i for i, p in enumerate(changed['prefixes'])
                     if p['word'] and len(p['word'][0]['gates']) == 2)
        changed['prefixes'].pop(index)
    elif corruption == 'wrong_native_word_index':
        first['native_word_index'] = 1
    elif corruption == 'missing_zero_terminal':
        row = fresh_idle['terminal_rows'].pop()
        assert all(q == '0' for coefficient in row['kraus'][0] for q in coefficient)
    elif corruption == 'wrong_terminal_bit_order':
        fresh_idle['terminal_rows'][1]['bits'].reverse()
    elif corruption == 'wrong_terminal_row':
        first['terminal_rows'][0]['kraus'][0].reverse()
    elif corruption == 'false_classical_handler':
        changed['classical_codes'][0]['output_by_terminal_bits'][0] = 1
    elif corruption == 'false_classical_effect':
        changed['classical_codes'][0]['effects'][0][0][0] = ['0'] * 4
    elif corruption == 'free_quantum_postprocess':
        changed['coherent_codes'][0]['free_classical_handler'] = 1
    elif corruption == 'missing_quantum_output':
        index = next(i for i, c in enumerate(changed['coherent_codes']) if c['id'] == 'a1/w0/q1')
        changed['coherent_codes'].pop(index)
    elif corruption == 'measurement_admitted':
        changed['coherent_codes'].append(changed['excluded_native_measurement_codes'][0])
    elif corruption == 'hidden_measurement_bill':
        first['bills']['classical']['measurement_rounds'] = 0
    elif corruption == 'wrong_native_depth':
        first['bills']['classical']['depth'] = 0
    elif corruption == 'false_gate_grade':
        changed['inventories']['classical'][0]['code_ids'] = []
    elif corruption == 'free_ancilla':
        fresh_idle['bills']['coherent']['fresh_ancillas'] = 0
    elif corruption == 'wrong_input_join':
        changed['inputs']['quantum']['sha256'] = '0' * 64
    with pytest.raises(ValueError):
        audit.check_payload(changed, multiwire, quantum, pins)


@pytest.mark.parametrize('corruption', ['false_prefix_operator', 'false_referenced_quantum_output'])
def test_reject_false_parent_physics(packet, corruption):
    data, multiwire, quantum, pins = packet
    if corruption == 'false_prefix_operator':
        container = multiwire['bounded'][0]['words'][0]['operators'][0][0]
        key = 0
    else:
        # Delete a Bell off-diagonal while preserving the claimed source/link.
        container = quantum['codes'][0]['runs'][0]['output'][0]
        key = 3
    previous = container[key]
    container[key] = ['0'] * 4
    try:
        with pytest.raises(ValueError):
            audit.check_payload(data, multiwire, quantum, pins)
    finally:
        container[key] = previous


def test_reject_changed_artifact_hash(tmp_path, monkeypatch):
    sources = {'scripts/run_decoder_coverage.py', 'src/six_birds_bh/decoder_coverage.py',
               'src/six_birds_bh/recovery.py', 'src/six_birds_bh/classical_adequacy.py',
               'src/six_birds_bh/multiwire_programs.py'} | set(audit.INPUTS.values())
    for name in sources | {audit.MODEL}:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text('fixed source')
    digest = lambda name: hashlib.sha256((tmp_path / name).read_bytes()).hexdigest()
    manifest = dict(sources={p: digest(p) for p in sorted(sources)},
                    artifacts={audit.MODEL: digest(audit.MODEL)})
    (tmp_path / 'certificates/decoder_coverage_v1/manifest.json').write_text(json.dumps(manifest))
    (tmp_path / audit.MODEL).write_text('changed artifact')
    monkeypatch.setattr(audit, 'ROOT', tmp_path)
    with pytest.raises(ValueError, match='unchanged source/artifact: ' + audit.MODEL):
        audit.main()
