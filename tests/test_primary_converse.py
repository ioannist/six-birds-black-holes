import importlib.util
import json
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('primary_converse_checker', ROOT/'scripts/check_primary_converse_models.py')
checker = importlib.util.module_from_spec(spec); spec.loader.exec_module(checker)


def payload():
    return json.loads((ROOT/'certificates/primary_converse_v1/models.json').read_text())


def test_whole_formation_environment_detects_the_hidden_phase():
    f = payload()['fixtures'][1]; c = f['clocks'][1]['cuts'][0]
    assert c['formation_environment'] == [3] and 3 in c['complement']
    assert not c['decoupled'] and c['response_rank'] < 3
    i = c['obstruction']['group_index']; x, z, _ = f['clocks'][1]['signed_group'][i]
    assert (x | z) & (1 << 3)  # Actual obstruction involves the inaccessible purifier.
    assert checker.read_matrix(c['obstruction']['selected_response'], 2, 2) == checker.sp.zeros(2)


def test_signed_y_terms_and_multi_diary_terminal_return_are_retained():
    f = payload()['fixtures'][-1]; row = f['clocks'][1]
    assert any(x & z for x, z, _ in row['signed_group'])
    c = f['clocks'][-1]['cuts'][0]
    assert c['decoupled'] and c['response_rank'] == 15
    assert c['reference'] == [3, 4] and c['formation_environment'] == [5]
    assert checker.read_matrix(c['physical_residual'], 15, 15) == checker.sp.zeros(15)


@pytest.mark.parametrize('mutation', ['omit_group', 'flip_sign', 'duplicate_group', 'missing_ef',
    'ref_access', 'omit_rc', 'wrong_rc', 'reference_phase', 'scalar_reference',
    'false_success', 'rank', 'residual', 'lost_operator', 'zero_input', 'fake_response', 'omit_cut', 'source'])
def test_dense_checker_rejects_false_primary_converse_witnesses(mutation):
    f = payload()['fixtures'][0]; row = f['clocks'][0]; c = row['cuts'][0]
    one = ['1', '0', '0', '0']; zero = ['0', '0', '0', '0']
    if mutation == 'omit_group': row['signed_group'].pop()
    elif mutation == 'flip_sign': row['signed_group'][1][2] = (row['signed_group'][1][2]+2) % 4
    elif mutation == 'duplicate_group': row['signed_group'][1] = row['signed_group'][0]
    elif mutation == 'missing_ef': c['complement'].remove(3); c['formation_environment'] = []
    elif mutation == 'ref_access': c['access'] = [2]
    elif mutation == 'omit_rc': c['rc_indices'].pop(); c['reference_factors'].pop()
    elif mutation == 'wrong_rc': c['rc_indices'] = []
    elif mutation == 'reference_phase': c['reference_factors'][1][2] = (c['reference_factors'][1][2]+2) % 4
    elif mutation == 'scalar_reference':
        index = next(i for i, (x, z, _) in enumerate(c['reference_factors']) if x or z)
        c['reference_factors'][index][:2] = [0, 0]
    elif mutation == 'false_success': c['decoupled'] = True
    elif mutation == 'rank': c['response_rank'] = 3
    elif mutation == 'residual': c['physical_residual'][0][0] = zero
    elif mutation == 'lost_operator': c['obstruction']['group_index'] = 0
    elif mutation == 'zero_input': c['obstruction']['logical_x'] = c['obstruction']['logical_z'] = 0
    elif mutation == 'fake_response': c['obstruction']['selected_response'][0][0] = one
    elif mutation == 'omit_cut': row['cuts'].pop()
    elif mutation == 'source': f['spec']['schedule'][0]['gates'] = [dict(name='x', wires=[0])]
    with pytest.raises(ValueError):
        checker.check_fixture(f, checker.expected_specs()[0])


def test_complex_reference_control_discriminates_the_transpose():
    control = payload()['transpose_control']; checker.check_transpose(control)
    assert control['transposed_input'] != control['wrong_untransposed']


@pytest.mark.parametrize('mutation', ['transpose', 'conjugation', 'source', 'returned'])
def test_checker_rejects_wrong_reference_covariance(mutation):
    control = payload()['transpose_control']
    if mutation == 'transpose': control['transposed_input'] = control['wrong_untransposed']
    elif mutation == 'conjugation': control['reference_encoded'][0][3] = ['0', '0', '0', '0']
    elif mutation == 'source': control['source'][0][0] = ['1', '0', '0', '0']
    else: control['returned'][0][0] = ['0', '0', '0', '0']
    with pytest.raises(ValueError): checker.check_transpose(control)
