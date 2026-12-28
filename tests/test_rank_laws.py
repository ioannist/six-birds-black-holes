"""Reject false source ranks, altered fit quantifiers and invalid recovery returns."""
import copy
import hashlib
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import check_rank_laws as audit


@pytest.fixture(scope='module')
def packet():
    load = lambda name: json.loads((ROOT / name).read_text())
    data = load(audit.MODEL)
    original = load(audit.OPTIMIZED)
    ensemble = load(audit.ENSEMBLE)
    return data, original, ensemble


@pytest.fixture(scope='module')
def cohort(packet):
    data, original, _ = packet
    result = data['experiments'][0]['cohorts'][0]
    source = original['experiments'][0]['cohorts'][0]
    frames = [f['packed_columns'] for f in original['experiments'][0]['frames']]
    assert audit.check_cohort(result, source, 8, 1, 1, 'low', frames) == 128
    return result, source, frames


@pytest.mark.parametrize('corruption', [
    'missing_member', 'missing_clock', 'wrong_witness_cut', 'mixed_source_rank',
    'false_pure_bound', 'false_fit_score', 'false_shared_offset',
    'false_individual_fit_count', 'false_joint_fibre', 'false_first_zero',
])
def test_reject_false_cohort(cohort, corruption):
    result, source, frames = cohort
    changed = copy.deepcopy(result)
    member = changed['members'][0]
    if corruption == 'missing_member':
        changed['members'].pop()
    elif corruption == 'missing_clock':
        member['clocks'].pop()
    elif corruption == 'wrong_witness_cut':
        member['clocks'][0]['witness_access']['classical']['size'] = 0
    elif corruption == 'mixed_source_rank':
        terminal = member['clocks'][-1]['radiation']
        terminal['common_blank']['rank'] = terminal['conditioned_quantum']['rank']
    elif corruption == 'false_pure_bound':
        member['clocks'][-1]['radiation']['pure_baseline']['universal_lower'] = 0
    elif corruption == 'false_fit_score':
        changed['cohort_linear_fit']['operational_classical']['candidates'][0]['total_l1'] += 1
    elif corruption == 'false_shared_offset':
        assert not changed['cohort_linear_fit']['operational_classical']['feasible_single_intercepts']
        changed['cohort_linear_fit']['operational_classical']['feasible_single_intercepts'] = [4]
    elif corruption == 'false_individual_fit_count':
        changed['profiles_with_some_tolerance_one_fit']['operational_coherent'] = 128
    elif corruption == 'false_joint_fibre':
        bins = next(row['bins'] for row in changed['joint_rank_budget_counts']
                    if len(row['bins']) > 1)
        bins[0]['count'] -= 1
        bins[1]['count'] += 1
    elif corruption == 'false_first_zero':
        member['recovery_times']['operational_classical'] += 1
    with pytest.raises(ValueError):
        audit.check_cohort(changed, source, 8, 1, 1, 'low', frames)


@pytest.fixture(scope='module')
def k0(packet):
    data, original, _ = packet
    result = data['experiments'][0]['k0_radiation_only']
    frames = [f['packed_columns'] for f in original['experiments'][0]['frames']]
    assert audit.check_k0(result, 8, frames) == 1152
    return result, frames


@pytest.mark.parametrize('corruption', ['zero_bad_input', 'bad_correction',
                                       'false_first_zero', 'false_saturation', 'false_early_count'])
def test_reject_false_k0_return(k0, corruption):
    result, frames = k0
    changed = copy.deepcopy(result)
    if corruption == 'zero_bad_input':
        changed['members'][0]['clocks'][0]['classical_bad_input'] = 0
    elif corruption == 'bad_correction':
        found = False
        for member in changed['members']:
            columns = frames[member['schedule_index']]
            for row in member['clocks'][1:-1]:
                if not row['classical_success']:
                    continue
                outside = 255 ^ ((1 << row['time']) - 1)
                for correction in range(128):
                    image = columns[8]
                    for j in range(7):
                        if (correction >> j) & 1:
                            image ^= columns[9 + j]
                    if (image | (image >> 8)) & outside:
                        row['classical_z_correction'] = correction
                        found = True
                        break
                if found:
                    break
            if found:
                break
        assert found, 'control must change an actual successful nonterminal certificate'
    elif corruption == 'false_first_zero':
        changed['members'][0]['recovery_times']['operational_classical'] += 1
    elif corruption == 'false_saturation':
        changed['members'][0]['classical_saturation_time'] += 1
    elif corruption == 'false_early_count':
        changed['early_classical_count'] += 1
    with pytest.raises(ValueError):
        audit.check_k0(changed, 8, frames)


@pytest.mark.parametrize('corruption', ['signed_source_phase', 'equated_ensemble_laws'])
def test_reject_changed_source_or_law(packet, corruption):
    data, original, ensemble = packet
    optimized_hash = hashlib.sha256((ROOT / audit.OPTIMIZED).read_bytes()).hexdigest()
    ensemble_hash = hashlib.sha256((ROOT / audit.ENSEMBLE).read_bytes()).hexdigest()
    if corruption == 'signed_source_phase':
        container, key = original['experiments'][0]['frames'][0]['phase_columns'], 0
        replacement = (container[key] + 2) % 4
    else:
        container = data['experiments'][0]['analytic_uniform_channel_bound']
        key, replacement = 'empirical_word_panel_is_this_law', True
    previous = container[key]
    container[key] = replacement
    try:
        with pytest.raises(ValueError):
            audit.check_payload(data, original, ensemble, optimized_hash, ensemble_hash)
    finally:
        container[key] = previous


def test_reject_changed_manifest_source(tmp_path, monkeypatch):
    (tmp_path / 'source').write_text('physical source')
    (tmp_path / 'artifact').write_text('readout')
    digest = lambda name: hashlib.sha256((tmp_path / name).read_bytes()).hexdigest()
    (tmp_path / 'manifest').write_text(json.dumps(dict(
        sources={'source': digest('source')}, artifacts={'artifact': digest('artifact')})))
    monkeypatch.setattr(audit, 'ROOT', tmp_path)
    audit.checked_manifest('manifest', ['source'], 'artifact')
    (tmp_path / 'source').write_text('changed physical source')
    with pytest.raises(ValueError):
        audit.checked_manifest('manifest', ['source'], 'artifact')
