#!/usr/bin/env python3
"""Recompute the finite decoding certificates from their scientific inputs."""

import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path

import check_counting_core as counting
import check_status_core as statuses
import check_synthesis_oracle_core as oracle
import check_t8_sweep_core as sweep
from check_counting_models import SCOPE as COUNTING_WRAPPER_SCOPE
from check_status_models import SCOPE as STATUS_WRAPPER_SCOPE
from check_synthesis_oracle_models import SCOPE as ORACLE_WRAPPER_SCOPE
from check_t8_sweep_models import SCOPE as SWEEP_WRAPPER_SCOPE


ROOT = Path(__file__).resolve().parents[1]


def check_certificate(data, wrapper_schema, field, scope_flags, expected, historical_fields):
    oracle.need(type(data) is dict and data.keys() == {'schema', field, 'scope'}, 'closed certificate wrapper')
    oracle.same(data['schema'], wrapper_schema, 'certificate.schema')
    oracle.same(data['scope'], dict.fromkeys(scope_flags, False), 'certificate.scope')
    payload = data[field]
    oracle.need(type(payload) is dict and payload.keys() == expected.keys() | historical_fields,
                'closed certificate payload')
    scientific_payload = {key: payload[key] for key in expected}
    oracle.same(scientific_payload, expected, field)


def counting_payload():
    counting.independently_check_channels()
    labels = list(permutations(range(4)))
    cases = [counting.expected_case(label) for label in labels]
    targets = sorted({counting.target(label) for label in labels})
    hits = [row for row in cases if any(code['basis_success'] for code in row['wire_codes'])]
    hit_targets = {counting.target(tuple(row['permutation'])) for row in hits}
    coherent_hits = sum(any(code['coherent_success'] for code in row['wire_codes']) for row in cases)
    expected = dict(
        schema='p50-common-carrier-counting-v1',
        producer_sha256=sha256(counting.PRODUCER.read_bytes()).hexdigest(),
        catalogue=[dict(index=i, bit0=bool(bits[0]), bit1=bool(bits[1]), physical_index=counting.physical(bits))
                   for i, bits in enumerate(counting.CATALOG)],
        cases=cases,
        counts=dict(
            labels=len(labels), distinct_targets=len(targets),
            target_multiplicities=[dict(target=list(t), count=sum(counting.target(p) == t for p in labels))
                                   for t in targets],
            wire_targets=[[bool(bits[q]) for bits in counting.CATALOG] for q in range(2)],
            basis_labels=len(hits), basis_targets=len(hit_targets),
            basis_label_fraction=str(Fraction(len(hits), len(labels))),
            basis_target_fraction=str(Fraction(len(hit_targets), len(targets))),
            coherent_labels_diagnostic=coherent_hits,
            coherent_label_fraction_diagnostic=str(Fraction(coherent_hits, len(labels))),
            coherent_fraction_Lean_exact_claim=False,
        ),
        controls=counting.expected_controls(cases),
        scope=dict(one_fixed_reached_carrier=True, source_encoder_before_fixed_idle_schedule=True,
                   source_uses_inverse_permutation=True, same_decoder_for_all_unknown_formation=True,
                   physical_formation_weights_distinct_from_label_measure=True, coherent_success_implies_basis_only=True,
                   all_label_native_compilation=False, all_label_over_budget_claim=False,
                   asymptotic_complexity_claim=False, finite_audit_is_general_proof=False,
                   complete_P3_COUNT=False, full_goal_complete=False,
                   exact_coherent_family_fraction_is_finite_diagnostic=True, approximate_counting_theorem=False,
                   free_classical_processing_is_charged_as_quantum_gates=False, hardware_optimality_claim=False),
    )
    return expected


def check_counting(data):
    expected = counting_payload()
    check_certificate(data, 'finite-common-carrier-counting-v1', 'counted_family', COUNTING_WRAPPER_SCOPE,
                      expected, {'proof_source_sha256'})
    return expected['counts']


def synthesis_payload():
    sources, instrument = oracle.build_sources()
    distribution = [dict(mask=list(mask), source_count=sum(tuple(row['whole_source_membership_mask']) == mask
                                                          for row in sources)) for mask in oracle.MASKS]
    expected = dict(
        schema='p53-synthesis-oracle-exploration-v1',
        oracle_contract=oracle.CONTRACT, actual_counted_code_class=oracle.CLASS,
        catalogue_chart=[dict(z=z, diary=d, formation=f, physical_index=oracle.physical((d, f)))
                         for z, (d, f) in enumerate(oracle.CHART)],
        actual_full_Z_instrument=instrument, actual_sources=sources,
        actual_mask_distribution=distribution,
        native_protocols=oracle.native(sources), native_short_zero_trace_adversaries=oracle.adversaries(),
        generic_finite_scan_examples=oracle.generic(), finite_tree_vocabulary=oracle.vocabulary(),
        controls=oracle.controls(sources),
        coverage=dict(actual_source_labels=24, actual_original_source_rows=96, actual_projection_source_responses=192,
                      actual_whole_code_oracle_bits=48, native_distinct_reached_masks=3,
                      generic_scan_dimensions=list(range(7)), generic_scan_runs=254,
                      supplied_positive_candidate_checks=642, finite_Bool_trees=202, finite_OptionFin_trees=885),
        scope=oracle.SCOPE,
    )
    oracle.need([row['source_count'] for row in distribution] == [16, 4, 4, 0], 'actual mask distribution')
    return expected


def check_synthesis(data):
    expected = synthesis_payload()
    check_certificate(data, 'finite-synthesis-oracle-v1', 'oracle_family', ORACLE_WRAPPER_SCOPE,
                      expected, {'model_phase', 'metadata'})
    producer = ROOT / 'src/six_birds_bh/synthesis_oracle.py'
    oracle.same(data['oracle_family']['metadata']['producer_sha256'], sha256(producer.read_bytes()).hexdigest(),
                'oracle producer_sha256')
    distribution = expected['actual_mask_distribution']
    return dict(mask_distribution=distribution, **expected['coverage'])


def sweep_payload():
    sharpness = []
    for n in range(2, 6):
        line = [[Fraction(abs(i-j)) for j in range(n)] for i in range(n)]
        cut = [[max(Fraction(0), distance - 1) for distance in row] for row in line]
        line_additive, line_bottleneck = sweep.simple_minima(line)
        cut_additive, cut_bottleneck = sweep.simple_minima(cut)
        additive_error = sweep.table_sup(line_additive, cut_additive)
        bottleneck_error = sweep.table_sup(line_bottleneck, cut_bottleneck)
        oracle.need(additive_error == n-1 and bottleneck_error == 1, 'finite sweep sharpness')
        sharpness.append(dict(
            n=n, line=sweep.rational(line), cut=sweep.rational(cut),
            line_additive=sweep.rational(line_additive), cut_additive=sweep.rational(cut_additive),
            line_bottleneck=sweep.rational(line_bottleneck), cut_bottleneck=sweep.rational(cut_bottleneck),
            input_sup=str(sweep.table_sup(line, cut)), additive_sup=str(additive_error),
            bottleneck_sup=str(bottleneck_error),
        ))
    cases = [sweep.rebuild_case(k) for k in range(1, 5)]
    stability = sweep.rebuild_stability()
    expected = dict(
        schema='p49-closed-address-memory-sweep-v1',
        producer_sha256=sha256(sweep.PRODUCER.read_bytes()).hexdigest(),
        cases=cases, controls=sweep.rebuild_controls(), stability_checks=stability,
        sharpness_examples=sharpness,
        scope=dict(declared_decoder_class='one complete address-blind P:Data->H; complete D_a:H->Bool; every future-readable mode charged in H',
                   source_general_FinK_address=True, binary_address_only_power_of_two=True,
                   native_Clifford_schedule_claim=False, source_non_Clifford_witness_K2=True,
                   at_cut_capacity_sharpness=True, full_hardware_peak_optimality=False,
                   coherent_diary_recovery_claim=False, original_full_T8_complete=False,
                   approximate_memory_bound_claim=False, physical_geometric_foliation=False,
                   finite_audit_is_general_proof=False, hidden_records_free=False, full_goal_complete=False,
                   finite_T8_sweep_scope_only=True, one_pass_syntax_embedding_claim=False,
                   gate_time_or_description_cost_optimality=False),
    )
    return expected


def check_sweep(data):
    expected = sweep_payload()
    check_certificate(data, 'finite-t8-charged-memory-sweep-v1', 'closed_decoder', SWEEP_WRAPPER_SCOPE,
                      expected, {'proof_source_sha256'})
    return dict(memory_sizes=list(range(1, 5)), stability_checks=len(expected['stability_checks']),
                sharpness_examples=len(expected['sharpness_examples']))


def check_statuses(data):
    hidden, hidden_rows, _ = statuses.source(
        'hidden_swap', 2, statuses.SWAP, True,
        'P51_ORIGINAL_HIDDEN: ClassicalWires(Unit,Fin0,Unit), hiddenSchedule, actual cut1 accessSet={A}',
    )
    overlap, overlap_rows, overlap_matrix = statuses.source(
        'overlapping', 2, statuses.OVER, False,
        'P51_SOURCE_WORD: original|d,0>, common16primitive source extension, emitA retainB',
    )
    hadamard, hadamard_rows, _ = statuses.source(
        'hadamard', 1, [['h', 0]], True,
        'Decoding.oneDiarySchedule/oneClassicalRadiation: original terminal classical diary',
    )
    source_rows = {'hidden_swap': hidden_rows, 'overlapping': overlap_rows, 'hadamard': hadamard_rows}

    # These status conclusions also have structural proofs in Decoding/Statuses.lean.
    examples = (
        ('hidden_swap', False, False, False, 0, 'original_no_semantic_status',
         'original equal-density split plus actual code soundness'),
        ('overlapping', True, False, False, 0, 'no_code_example',
         'complete positive-effect obstruction plus actual all-cap/depth native channel'),
        ('hadamard', True, True, False, 0, 'over_budget_example',
         'explicit xCode exists; actual zero-instruction history is singleton'),
        ('hadamard', True, True, True, 1, 'accessible_example',
         'same explicit xCode fits actual0fresh/1instruction bill'),
    )
    cases = []
    for label, (source_id, semantic, has_code, within, instructions, theorem, evidence) in zip(statuses.STATUSES, examples):
        flags = dict(noSemantic=not semantic, noCode=semantic and not has_code,
                     overBudget=has_code and not within, accessible=within)
        oracle.need(sum(flags.values()) == 1 and flags[label], 'status partition')
        cases.append(dict(mathematical_status=label, source_id=source_id,
                          budget=dict(fresh_ancillas=0, instructions=instructions), semantic_factor=semantic,
                          has_unbounded_native_code=has_code, has_native_code_within_actual_budget=within,
                          exclusive_status_flags=flags, code_witness='xCode' if has_code else None,
                          evidence_kind=evidence, structural_root='SixBirdsBH.Research.P51NativeStatus.' + theorem,
                          accepted_report_may_be_unknown=None))
    limited_report = dict(semantic_established=True, budget=dict(fresh_ancillas=0, instructions=0),
                          bounded_feasible=False, included_finite_existence_witness=None,
                          included_unbounded_exclusion_certificate=None)
    expected = dict(
        schema='p51-native-status-models-v1', field='Q(sqrt(2),i)',
        entry_encoding='[a,b,c,d] rational strings = a+b*sqrt(2)+i*(c+d*sqrt(2))',
        mathematical_scope=statuses.MATH_SCOPE, sources=[hidden, overlap, hadamard],
        x_decoder=statuses.decoder(hadamard_rows), zero_instruction_controls=statuses.zero_cases(source_rows),
        four_status_fixtures=cases, mathematical_statuses=statuses.STATUSES,
        H_budget_grid=[dict(fresh_ancilla_budget=a, instruction_budget=d, within_budget=d >= 1,
                            mathematical_status='accessible' if d >= 1 else 'overBudget')
                       for a, d in product(range(4), range(5))],
        H_all_Nat_budget_return=dict(formula='AtBudget(A,D) iff1<=D for all A,D:Nat',
                                     root='SixBirdsBH.Research.P51NativeStatus.h_at_budget_iff',
                                     finite_grid_proves_universal_formula=False),
        outer_listing_bounds_controls=[
            dict(word=[], listing_cap=4, listing_depth=7, actual_ancillas=0, actual_instructions=0,
                 fits_budget_0_0=True, correct_on_H=False),
            dict(word=[['measure', [[0, 'x']]]], listing_cap=3, listing_depth=7, actual_ancillas=0,
                 actual_instructions=1, fits_budget_0_0=False, fits_budget_0_1=True, correct_on_H=True),
        ],
        epistemic_bounded_failure_control=[
            dict(source_id=source_id, same_limited_report=limited_report,
                 accepted_status_report=None, actual_mathematical_status=label)
            for source_id, label in [('hadamard', 'overBudget'), ('overlapping', 'noCode')]
        ],
        physical_controls=statuses.controls(overlap_rows, overlap_matrix),
        coverage=dict(actual_source_families=3, original_source_returns=6, full_matrix_columns=10,
                      complete_readout_matrix_units=4, X_round_free_handlers=4, zero_instruction_output_selections=14,
                      zero_instruction_actual_source_outputs=84, H_budget_grid_rows=20, mathematical_outcomes=4),
        scope=statuses.SCOPE,
    )
    check_certificate(data, 'finite-native-status-models-v1', 'status_family', STATUS_WRAPPER_SCOPE,
                      expected, {'metadata'})
    producer = 'src/six_birds_bh/statuses.py'
    metadata = data['status_family']['metadata']
    oracle.need(type(metadata) is dict and metadata.keys() == {
        'producer_path', 'producer_sha256', 'proof_sources', 'checkpoint_sources',
    }, 'closed status metadata')
    oracle.same(metadata['producer_path'], producer, 'status producer path')
    oracle.same(metadata['producer_sha256'], statuses.sha(ROOT / producer), 'status producer SHA')
    scientific_payload = {key: data['status_family'][key] for key in expected}
    return dict(**expected['coverage'], scientific_corruptions=len(statuses.corruptions(scientific_payload, expected)))


def count_rejected_corruptions(model, expected, cases, compare, error_type, get_path, set_path):
    for name, path, change in cases:
        mutated = deepcopy(model)
        before = get_path(mutated, path)
        after = change(before)
        oracle.need(after != before, name + ': changed value')
        set_path(mutated, path, after)
        expected_path = '$' + ''.join(f'[{key}]' if type(key) is int else f'.{key}' for key in path)
        try:
            compare(mutated, expected)
        except error_type as error:
            oracle.need(str(error).startswith((expected_path + ':', expected_path + '.', expected_path + '[')),
                        name + ': rejected at the mutated field')
        else:
            raise ValueError(name + ': accepted corrupted certificate')
    return len(cases)


def check_partial_cut(data):
    import check_partial_cut_decoder_core as partial_cut
    from check_partial_cut_decoder_models import SCOPE as wrapper_scope

    expected = partial_cut.expected()
    check_certificate(data, 'finite-partial-cut-decoders-v1', 'decoder_family', wrapper_scope, expected, set())
    rejected = count_rejected_corruptions(data['decoder_family'], expected, partial_cut.corruption_cases(expected),
                                         partial_cut.compare_typed, partial_cut.AuditError,
                                         partial_cut.get_path, partial_cut.set_path)
    return dict(fixtures=len(expected['cases']), scientific_corruptions=rejected)


def two_coordinate_payload():
    import check_two_coordinate_core as two_coordinate

    fixtures = [two_coordinate.fixture_expected(spec) for spec in two_coordinate.FIXTURES]
    return dict(schema='p77-original-two-coordinate-models-v1', fixtures=fixtures,
                controls=two_coordinate.controls(fixtures))


def check_two_coordinate(data):
    import check_two_coordinate_core as two_coordinate
    from check_two_coordinate_models import SCOPE as wrapper_scope

    expected = two_coordinate_payload()
    check_certificate(data, 'finite-two-coordinate-v1', 'two_coordinate_family', wrapper_scope,
                      expected, {'conventions', 'metadata'})
    family = data['two_coordinate_family']
    producer = ROOT / 'src/six_birds_bh/two_coordinate_repair.py'
    two_coordinate.compare(family['metadata']['producer_sha256'], sha256(producer.read_bytes()).hexdigest(),
                           '$.metadata.producer_sha256')
    actual = {key: family[key] for key in expected}
    rejected = count_rejected_corruptions(actual, expected, two_coordinate.corruption_cases(), two_coordinate.compare,
                                         two_coordinate.AuditError, two_coordinate.get_path, two_coordinate.set_path)
    fixtures = expected['fixtures']
    cuts = [cut for fixture in fixtures for cut in fixture['cuts']]
    access = [row for cut in cuts for row in cut['access_rows']]
    return dict(fixtures=len(fixtures), cuts=len(cuts), access_rows=len(access), scientific_corruptions=rejected)


CHECKS = {
    'counting': ('counting_v1', check_counting),
    'synthesis': ('synthesis_oracle_v1', check_synthesis),
    'sweep': ('t8_sweep_v1', check_sweep),
    'statuses': ('statuses_v1', check_statuses),
    'partial-cut': ('partial_cut_decoders_v1', check_partial_cut),
    'two-coordinate': ('two_coordinate_v1', check_two_coordinate),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('claim', choices=CHECKS)
    args = parser.parse_args()
    folder, check = CHECKS[args.claim]
    results = check(oracle.read_json(ROOT / 'certificates' / folder / 'models.json'))
    print(json.dumps(dict(status='PASS', **results), sort_keys=True))


if __name__ == '__main__':
    main()
