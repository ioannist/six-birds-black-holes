"""Adversarial source, boundary and physical-channel certificate controls."""
import copy
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from check_resolution_models import check_payload


@pytest.fixture(scope='module')
def inputs():
    return (json.loads((ROOT / 'certificates/resolutions_v1/models.json').read_text()),
            json.loads((ROOT / 'certificates/ensemble_v1/models.json').read_text()))


@pytest.mark.parametrize('corruption', [
    'source_binding', 'resampled_schedule', 'hidden_mismatch', 'missing_remnant_cutoff',
    'erased_regularization_baseline', 'terminal_emission', 'missing_maximally_mixed_cut',
    'free_nonunitary_substrate', 'missing_quantum_reference', 'changed_hole_word',
    'changed_complete_density',
])
def test_reject_changed_science(inputs, corruption):
    data, base = inputs
    data = copy.deepcopy(data)
    experiment = data['experiments'][0]
    item = experiment['branches'][0]['instances'][0]
    if corruption == 'source_binding':
        data['source']['sha256'] = '0' * 64
    elif corruption == 'resampled_schedule':
        item['next_schedule_index'] += 1
    elif corruption == 'hidden_mismatch':
        item['hawking']['mismatch_times'].pop()
    elif corruption == 'missing_remnant_cutoff':
        item['remnants'].pop()
    elif corruption == 'erased_regularization_baseline':
        item['hawking_regularized']['regularization_baseline'][0] = 'zero'
    elif corruption == 'terminal_emission':
        item['hawking']['predicted_next_entropy'][-1] += 1
    elif corruption == 'missing_maximally_mixed_cut':
        item['maximal_mixedness_cuts'].remove(0)
    elif corruption == 'free_nonunitary_substrate':
        experiment['nonunitary_hawking']['substrate']['changed'] = False
    elif corruption == 'missing_quantum_reference':
        data['replacement_fixtures'][-1]['parameters']['quantum_diary'] = False
    elif corruption == 'changed_hole_word':
        data['replacement_fixtures'][3]['steps'][1]['hole_word'] = [['s', 1]]
    elif corruption == 'changed_complete_density':
        data['replacement_fixtures'][3]['steps'][0]['after_replacement'][
            'gaussian_rational_entries'][0][0] = '1'
    with pytest.raises(ValueError):
        check_payload(data, base, replay_sources=False)
