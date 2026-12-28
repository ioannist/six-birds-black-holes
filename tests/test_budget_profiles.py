"""Reject changed physics, incomplete exclusions and false empirical fibres."""
import copy
import hashlib
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from check_budget_profiles import check_clock, check_cohort, check_payload


@pytest.fixture(scope='module')
def data():
    return json.loads((ROOT / 'certificates/recovery/optimized_v1/models.json').read_text())


@pytest.mark.parametrize('corruption', [
    'missing_negative', 'zero_is_not_obstruction', 'forbidden_blank_x',
    'formation_correction', 'too_small_budget', 'altered_success_bitset',
    'false_collision_count', 'false_collision_witness',
])
def test_reject_false_clock_certificate(data, corruption):
    row = copy.deepcopy(data['experiments'][0]['cohorts'][0]['profiles'][0]['clocks'][0])
    n, m, k = 8, 1, 1
    lower = row['lower_bound']
    width = lower['vector_hex_width']
    if corruption == 'missing_negative':
        lower['bad_input_vectors_hex'] = lower['bad_input_vectors_hex'][:-width]
    elif corruption == 'zero_is_not_obstruction':
        lower['bad_input_vectors_hex'] = '0' * width + lower['bad_input_vectors_hex'][width:]
    elif corruption == 'forbidden_blank_x':
        lower['bad_input_vectors_hex'] = f'{1 << (m + k):0{width}x}' + lower['bad_input_vectors_hex'][width:]
    elif corruption == 'formation_correction':
        row['witnesses']['classical']['corrections_z'][0] = 1 << (n - m - k)
    elif corruption == 'too_small_budget':
        row['minima']['descriptive'] = row['minima']['operational_classical'] = 0
        row['witnesses']['classical']['interior_mask'] = 0
    elif corruption == 'altered_success_bitset':
        row['successful_subset_bitsets']['coherent'] = format(
            int(row['successful_subset_bitsets']['coherent'], 16) ^ 1, 'x')
    elif corruption == 'false_collision_count':
        row['beta_by_grade'][-1] = 1
    elif corruption == 'false_collision_witness':
        row['beta_witness_masks'][0] = 1
    with pytest.raises(ValueError):
        check_clock(row, n, m, k, [1 << j for j in range(2 * n)], 0)


def test_reject_omitted_diary_logical(data):
    row = copy.deepcopy(data['experiments'][0]['cohorts'][2]['profiles'][0]['clocks'][0])
    row['witnesses']['coherent']['corrections_x'].pop()
    with pytest.raises(ValueError):
        check_clock(row, 8, 2, 1, [1 << j for j in range(16)], 0)


@pytest.mark.parametrize('corruption', ['resampled_word', 'late_boundary', 'false_histogram', 'formation_regime'])
def test_reject_false_profile_or_fibre(data, corruption):
    e = data['experiments'][0]
    cohort = copy.deepcopy(e['cohorts'][0])
    if corruption == 'resampled_word':
        cohort['profiles'][0]['next_schedule_index'] = 1
    elif corruption == 'late_boundary':
        cohort['profiles'][0]['collapse_times']['operational_coherent'] -= 1
    elif corruption == 'false_histogram':
        row = cohort['budget_histograms'][0]['descriptive']
        row[0], row[1] = 1, 127  # Still normalized, but not the actual fibre counts.
    elif corruption == 'formation_regime':
        cohort['k'] = 4
    with pytest.raises(ValueError):
        check_cohort(cohort, 8, 1, 1, 'low', [f['packed_columns'] for f in e['frames']])


def test_reject_changed_signed_transport(data):
    changed = dict(data)
    changed['experiments'] = list(data['experiments'])
    changed['experiments'][0] = dict(data['experiments'][0])
    changed['experiments'][0]['frames'] = list(data['experiments'][0]['frames'])
    first = copy.deepcopy(changed['experiments'][0]['frames'][0])
    first['phase_columns'][0] ^= 2
    changed['experiments'][0]['frames'][0] = first
    path = ROOT / 'certificates/ensemble_v1/models.json'
    with pytest.raises(ValueError):
        check_payload(changed, json.loads(path.read_text()), hashlib.sha256(path.read_bytes()).hexdigest())
