"""Reject changed physics, missing environments, false lens laws and bad statuses."""
import copy
import hashlib
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import check_kill_tests as scientific
from check_kill_information import check_information_record
import run_kill_tests as runner


@pytest.fixture(scope='module')
def packet():
    contract = json.loads((ROOT / runner.CONTRACT).read_text())
    model = json.loads((ROOT / 'certificates/kill_tests_v1/models.json').read_text())
    return (contract, model, {s['id']: s for s in contract['cases']},
            {p['id']: p for p in model['physics']}, {p['case_id']: p for p in model['access']})


@pytest.mark.parametrize('corruption', ['source_word', 'private_dephase_outcome',
                                       'reference_coherence', 'emission_chart', 'reset_bill'])
def test_reject_false_physics(packet, corruption):
    _, _, specs, raw, _ = packet
    identifier = dict(source_word='bell_spectator', private_dephase_outcome='coherence_dephased',
                      reference_coherence='coherence_clear', emission_chart='phase_labels',
                      reset_bill='reset_bell')[corruption]
    spec, changed = copy.deepcopy(specs[identifier]), copy.deepcopy(raw[identifier])
    if corruption == 'source_word':
        spec['initial_gate_word'][0]['wires'] = [1]
    elif corruption == 'private_dephase_outcome':
        changed['clocks'][1]['channel_kraus'].pop()
    elif corruption == 'reference_coherence':
        changed['clocks'][-1]['quantum_reference_physical_density'][0][3] = ['0'] * 4
    elif corruption == 'emission_chart':
        changed['clocks'][1]['radiation'] = [0]
    elif corruption == 'reset_bill':
        changed['clocks'][2]['operation_bill']['discarded_emitted_qubits'] = 0
    with pytest.raises(ValueError):
        scientific.check_raw(spec, changed)


@pytest.mark.parametrize('corruption', ['false_no_code', 'empty_minimum_zero',
                                       'density_label_as_decoder', 'private_gram_index',
                                       'missing_access_subset', 'overbudget_without_witness'])
def test_reject_false_access_or_status(packet, corruption):
    _, _, specs, raw, access = packet
    identifier = ('reset_bell' if corruption in ('false_no_code', 'empty_minimum_zero') else
                  'phase_labels' if corruption == 'density_label_as_decoder' else
                  'catalog_basis' if corruption == 'private_gram_index' else 'bell_spectator')
    changed = copy.deepcopy(access[identifier])
    if corruption == 'false_no_code':
        changed['clocks'][-1]['statuses']['classical'] = 'noCode'
    elif corruption == 'empty_minimum_zero':
        changed['clocks'][1]['minima']['operational_coherent'] = 0
    elif corruption == 'density_label_as_decoder':
        changed['clocks'][1]['cells'][0]['operational_classical_success'] = True
    elif corruption == 'private_gram_index':
        obstruction = changed['clocks'][1]['cells'][0]['coherent_gram_obstruction']
        assert obstruction['left'][1] != obstruction['right'][1]
        obstruction['right'] = obstruction['left'].copy()
    elif corruption == 'missing_access_subset':
        changed['clocks'][0]['cells'].pop()
    elif corruption == 'overbudget_without_witness':
        changed['clocks'][-1]['classical_decoder'] = None
    with pytest.raises(ValueError):
        scientific.check_processed_case(specs[identifier], raw[identifier], changed)


@pytest.mark.parametrize('corruption', ['clock_rows_not_cleared', 'future_fitted_hawking',
                                       'erased_regularization_baseline', 'hawking_on_constant',
                                       'exact_lens_initially_closed', 'uncoupled_local_probe'])
def test_reject_false_information(packet, corruption):
    _, model, _, raw, _ = packet
    def choose(predicate):
        return copy.deepcopy(next(r for r in model['information'] if predicate(r)))
    if corruption == 'clock_rows_not_cleared':
        record = choose(lambda r: r['view']['kind'] == 'entropy_with_clock')
        record['star_audit']['intrinsic_deficit'] = dict(infinite=False, log_prime_coefficients={'2': '1'})
    elif corruption == 'future_fitted_hawking':
        record = choose(lambda r: r['case_id'] == 'bell_spectator' and
                        r['view'] == dict(kind='entropy_grid', epsilon='1') and r['clock_law'][0]['time'] == 1)
        record['hawking_audit']['kernel'] = record['star_audit']['kernel']
    elif corruption == 'erased_regularization_baseline':
        record = choose(lambda r: r['case_id'] == 'reset_bell' and r['clock_law'][0]['time'] == 1)
        record['regularization']['baseline'] = dict(infinite=False, log_prime_coefficients={})
    elif corruption == 'hawking_on_constant':
        record = choose(lambda r: r['view']['kind'] == 'constant')
        record['hawking_audit'] = record['star_audit']
    elif corruption == 'exact_lens_initially_closed':
        record = choose(lambda r: r['view']['kind'] == 'density_exact' and r['clock_law'][0]['time'] == 0)
        record['star_audit']['intrinsic_deficit'] = dict(infinite=False, log_prime_coefficients={})
    else:
        record = choose(lambda r: r['view'].get('kind') == 'pauli_local' and r['view']['ell'] == 1)
        probe = next(p for label in record['alphabet'] if label['clock'] == 1
                     for p in label['pauli_expectations'] if p['word'] == ['y'] and p['value'][0] != '0')
        probe['value'] = ['0'] * 4
    with pytest.raises(ValueError):
        check_information_record(raw[record['case_id']], record['view'], record['clock_law'], record)


def frozen_guard_fixture(tmp_path, monkeypatch):
    contract = tmp_path / runner.CONTRACT
    contract.parent.mkdir(parents=True)
    contract.write_bytes((ROOT / runner.CONTRACT).read_bytes())
    for name in runner.REQUIRED_SOURCES - {runner.CONTRACT}:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text('original Source')
    freeze = dict(schema='p5-kill-execution-freeze-v01',
                  contract=dict(path=runner.CONTRACT, sha256=hashlib.sha256(contract.read_bytes()).hexdigest()),
                  sources={name: hashlib.sha256((tmp_path / name).read_bytes()).hexdigest()
                           for name in sorted(runner.REQUIRED_SOURCES)})
    (tmp_path / runner.FREEZE).write_text(json.dumps(freeze))
    monkeypatch.setattr(runner, 'ROOT', tmp_path)
    return freeze


def test_reject_changed_frozen_source_before_builder_import(tmp_path, monkeypatch):
    frozen_guard_fixture(tmp_path, monkeypatch)
    source = tmp_path / 'src/six_birds_bh/kill_classifier.py'
    source.write_text('changed Source')
    with pytest.raises(ValueError, match='changed frozen execution source: src/six_birds_bh/kill_classifier.py'):
        runner.main()


def test_reject_incomplete_freeze_before_builder_import(tmp_path, monkeypatch):
    freeze = frozen_guard_fixture(tmp_path, monkeypatch)
    del freeze['sources']['src/six_birds_bh/kill_classifier.py']
    (tmp_path / runner.FREEZE).write_text(json.dumps(freeze))
    with pytest.raises(ValueError, match='incomplete frozen execution source domain'):
        runner.main()
