"""Finite scientific regressions and independent counting-certificate attacks."""
import ast
import copy
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
import check_counting_core as core
import check_counting_models as checker
import check_counting_sources as sources


@pytest.fixture(scope='module')
def data():
    return core.read_json(ROOT/'certificates/counting_v1/models.json')


@pytest.fixture(scope='module')
def manifest():
    return core.read_json(ROOT/'certificates/counting_v1/manifest.json')


def test_actual_owned_payload_and_source_manifest(data,manifest):
    report = checker.audit(data)
    assert report['logical_matrix_unit_responses'] == 384
    assert report['imaginary_matrix_unit_responses'] == 96
    assert report['actual_Z_saved_record_returns'] == 96
    checker.check_manifest(manifest)


def test_all_independent_corruption_controls(data):
    rejected = core.mutation_checks(data['counted_family'])
    assert len(rejected) == len(set(rejected)) == 47


def test_basis_and_coherent_fractions_are_distinct(data):
    counts = data['counted_family']['counts']
    assert (counts['labels'],counts['distinct_targets'],counts['basis_labels']) == (24,6,8)
    assert counts['basis_label_fraction'] == counts['basis_target_fraction'] == '1/3'
    assert counts['coherent_labels_diagnostic'] == 4
    assert counts['coherent_label_fraction_diagnostic'] == '1/6'
    assert counts['coherent_fraction_Lean_exact_claim'] is False


def test_same_classical_target_can_leak_coherence(data):
    control = data['counted_family']['controls']['classical_target_does_not_fix_coherence']
    assert control['identity'] == [0,1,2,3]
    assert control['leaking_encoder'] == [1,0,2,3]
    assert control['both_basis_success'] is True
    assert control['fidelities'] == ['1','1/2']
    assert control['identity_output'] != control['leaking_output']


def test_actual_parity_witness_is_same_reference_channel(data):
    control = data['counted_family']['controls']['parity_positive']
    assert control['permutation'] == [2,1,0,3]
    assert control['decoder_matrix'] == control['source_inverse_matrix']
    assert control['conditioned_reference_outputs'][0] == control['conditioned_reference_outputs'][1] == control['average_output']
    assert control['average_fidelity'] == '1'
    assert control['zero_wire_basis_success'] == [False,False]
    assert control['resources'] == dict(ancillas=0,gate_depth=1,instruction_depth=1,
        gates=1,measurements=0,T_count=0,T_depth=0,selected_wire=0)


def test_counted_classical_grammar_and_paid_readout(data):
    control = data['counted_family']['controls']['budgeted_classical_processing']
    assert control['primitive_costs'] == dict(input=0,literal=1,neg=1,conj=1,disj=1)
    assert control['zero_budget_code_count'] == control['actual_denotation_count'] == 2
    assert (control['instruction_depth'],control['quantum_source_instruction_depth'],control['paid_readout_delta']) == (1,0,1)
    assert control['arbitrary_free_handlers_in_this_class'] is False
    for program in control['programs']:
        assert program['postprocessor'] == ['input',program['input_wire']]
        assert sum(row['correct'] for row in program['source_responses']) == 4


def test_actual_free_records_are_separate_vacuous_control(data):
    control = data['counted_family']['controls']['free_classical_processing']
    assert control['truth_table_count'] == 16 and control['counting_bound_vacuous'] is True
    assert len(control['actual_saved_record_returns']) == 24
    for case in control['actual_saved_record_returns']:
        for row in case['rows']:
            assert row['record_law'].count('1') == 1
            assert row['record_law'][row['saved_physical_record']] == '1'
            assert case['handler'][row['saved_physical_record']] == row['handler_output']
    assert control['coherent_recovery_claim'] is False
    assert control['instruction_depth'] == control['measurement_rounds'] == 1


def test_admissibility_and_nonuniform_label_measure(data):
    controls = data['counted_family']['controls']
    assert controls['fiber_admissibility']['lens'] == [0,1,0,1]
    assert controls['fiber_admissibility']['multiplicities'] == [4,4]
    skew = controls['skew_name_measure']
    assert skew['uniform_label_fraction'] == '3/4'
    assert skew['uniform_distinct_target_fraction'] == skew['weighted_success'] == '1/2'
    assert skew['inverse_fiber_label_weights'] == ['1/6','1/6','1/6','1/2']


def test_zero_weight_and_positive_error_do_not_force_all_rows(data):
    controls = data['counted_family']['controls']
    assert controls['zero_weight_row']['supported_rows'] == [True,False]
    assert controls['zero_weight_row']['all_rows_equal_target'] is False
    assert controls['approximate_mixture']['target_fidelity'] == '3/4'
    assert controls['approximate_mixture']['all_rows_have_unit_fidelity'] is False


@pytest.mark.parametrize('flag',checker.SCOPE)
def test_outer_scope_flags_cannot_overclaim(data,flag):
    changed = copy.deepcopy(data)
    changed['scope'][flag] = True
    with pytest.raises(ValueError,match='scope'):
        checker.audit(changed)


@pytest.mark.parametrize('kind',['top','nested','schema','wrong_bool_type'])
def test_closed_outer_contract(data,kind):
    changed = copy.deepcopy(data)
    if kind == 'top':changed['extra_claim'] = True
    elif kind == 'nested':changed['scope']['extra_claim'] = False
    elif kind == 'schema':changed['schema'] = 'unsupported'
    else:changed['scope'][checker.SCOPE[0]] = 0
    with pytest.raises(ValueError):checker.audit(changed)


@pytest.mark.parametrize('which',['raw_proof','raw_receipt','owned_proof'])
def test_manifest_cannot_drop_either_proof_carrier(manifest,which):
    changed = copy.deepcopy(manifest)
    path = dict(raw_proof='review/exploration/P50_COUNT_CORE.lean',
        raw_receipt='review/exploration/P50_COUNT_CORE_CHECK.json',
        owned_proof='lean/SixBirdsBH/Decoding/Counting/Core.lean')[which]
    del changed['sources'][path]
    with pytest.raises(ValueError,match='coverage'):checker.check_manifest(changed)


@pytest.mark.parametrize('kind',['extra_source','bad_source_hash','bad_artifact_hash','extra_artifact','extra_top','bool_digest'])
def test_exact_manifest_and_digest_contract(manifest,kind):
    changed = copy.deepcopy(manifest)
    if kind == 'extra_source':changed['sources']['not-a-source'] = '0'*64
    elif kind == 'bad_source_hash':changed['sources']['scripts/check_counting_models.py'] = '0'*64
    elif kind == 'bad_artifact_hash':changed['artifacts']['certificates/counting_v1/models.json'] = '0'*64
    elif kind == 'extra_artifact':changed['artifacts']['extra.json'] = '0'*64
    elif kind == 'extra_top':changed['claim'] = True
    else:changed['sources']['scripts/check_counting_models.py'] = True
    with pytest.raises(ValueError):checker.check_manifest(changed)


def test_exact_sixty_source_protocol_contains_all_fourteen_pairs():
    names = checker.required_sources()
    assert len(names) == 60
    assert set(checker.expected_pairs()).issubset(names)
    assert set(checker.expected_pairs().values()).issubset(names)
    assert {f'review/exploration/P50_COUNT_{n}_CHECK.json' for n in checker.PROOF_NAMES}.issubset(names)


def test_exact_proof_relocation_and_numerical_provenance():
    sources.verify_promotion()
    sources.verify_numerical()


def test_checker_imports_no_producer_or_sympy():
    tree = ast.parse((ROOT/'scripts/check_counting_core.py').read_text())
    for node in ast.walk(tree):
        names = [n.name for n in node.names] if isinstance(node,ast.Import) else [node.module or ''] if isinstance(node,ast.ImportFrom) else []
        assert not any('sympy' in n or 'six_birds_bh' in n or 'P50_COUNT_MODELS' in n for n in names)


def test_duplicate_json_claims_rejected(tmp_path):
    path = tmp_path/'duplicate.json'
    path.write_text('{"claim":false,"claim":true}')
    with pytest.raises(ValueError,match='duplicate'):core.read_json(path)
