"""Scientific corruptions for the joined audit, constructed from validated data.

No model values become expectations: mutations are applied only after the real
baseline has matched independently reconstructed complete expected values.
"""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]


def at(data, path):
    for key in path:
        data = data[key]
    return data


def changed(data, path, replacement):
    if not path:
        return replacement
    key, *rest = path
    out = dict(data) if type(data) is dict else list(data)
    out[key] = changed(data[key], rest, replacement) if rest else replacement
    return out


def cases(baseline):
    families = json.loads((ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_PROTOCOL/P92_UNIFORM_CLIFFORD_SCHEMA_CONTRACT.json').read_text())['mandatory_corruption_field_families']
    result = []
    def put(number, name, path, replacement):
        result.append(dict(family=families[number-1], name=name, path=path, replacement=replacement))
    def bump(number, name, path):
        value = at(baseline, path)
        assert type(value) is int
        put(number, name, path, value+1)
    def flip(number, name, path):
        value = at(baseline, path)
        assert type(value) is bool
        put(number, name, path, not value)
    f = ['fixtures', 2]
    c = f+['emission_cases', 0]
    t = c+['trajectories', 0]
    first_access = baseline['fixtures'][2]['source_profiles'][0]['access_ids'][0]
    full_access = baseline['fixtures'][2]['source_profiles'][0]['access_ids'][3]
    ap, full = ['access_pool', first_access], ['access_pool', full_access]
    matrix = next(iter(baseline['matrix_pool']))
    mp = ['matrix_pool', matrix]
    for name, path in [
        ('top', []), ('group', ['groups', 2]), ('frame', ['groups', 2, 'classes', 0, 'frame', 0]),
        ('fixture', f), ('cut', c+['cuts', 0]), ('access', ap), ('matrix', mp),
        ('law', c+['laws', 'primary_classical']), ('control', ['controls', 'projective_phase'])]:
        put(1, 'unsupported_science_'+name, path+['unsupported_science'], True)
    put(2, 'boolean_class_index', f+['source_profiles', 0, 'class_index'], False)
    put(2, 'boolean_matrix_denominator', mp+['denominator'], True)
    put(3, 'noncanonical_fraction', ['groups', 0, 'uniform_class_weight'], '2/2')
    put(3, 'nonprime_log_key', ['controls', 'hidden_schedule_positive_cd', 0, 'true_row_loss_nats', 'prime_coefficients'], {'4': '1'})
    put(3, 'zero_log_term', ['controls', 'hidden_schedule_positive_cd', 0, 'true_row_loss_nats', 'prime_coefficients', '7'], '0')
    bump(4, 'matrix_normalization', mp+['denominator'])
    bump(4, 'matrix_complex_entry', mp+['entries', 0, 1])
    put(4, 'unreferenced_matrix', ['matrix_pool', '0'*64], baseline['matrix_pool'][matrix])
    put(5, 'dangling_access_reference', f+['source_profiles', 0, 'access_ids', 0], '0'*64)
    bump(5, 'wrong_source_context', ap+['k'])
    put(5, 'unreferenced_access', ['access_pool', '0'*64], baseline['access_pool'][first_access])
    for axis in ['x', 'z', 'phase']:
        bump(6, 'signed_frame_'+axis, ['groups', 2, 'classes', 0, 'frame', 0, axis])
    y = next((i, j) for i, row in enumerate(baseline['groups'][2]['classes'])
             for j, p in enumerate(row['frame']) if p['phase'] % 2)
    ypath = ['groups', 2, 'classes', y[0], 'frame', y[1], 'phase']
    put(6, 'Y_signed_phase', ypath, (at(baseline, ypath)+2) % 4)
    put(7, 'duplicate_class', ['groups', 1, 'classes', 0], baseline['groups'][1]['classes'][1])
    put(7, 'missing_class', ['groups', 1, 'classes'], baseline['groups'][1]['classes'][:-1])
    bump(7, 'census_count', ['groups', 2, 'coverage', 'valid_signed_frame_count'])
    word_class = next(i for i, row in enumerate(baseline['groups'][2]['classes']) if row['word'])
    put(8, 'literal_word', ['groups', 2, 'classes', word_class, 'word'], [])
    bump(9, 'generator_transition', ['groups', 2, 'transitions', 0, 0])
    put(10, 'wrong_class_mass', ['groups', 2, 'uniform_class_weight'], '1/720')
    flip(10, 'word_multiplicity', ['groups', 2, 'word_multiplicity_used'])
    flip(10, 'short_words_uniform', ['controls', 'short_uniform_words', 'uniform_on_complete_group'])
    bump(10, 'short_word_count', ['controls', 'short_uniform_words', 'class_counts', 0, 'count'])
    put(10, 'orbit_fiber_merged', ['controls', 'state_orbit_fibers', 0, 'state_fibers', 0, 'classes'], [0])
    flip(10, 'orbit_weights_substituted', ['controls', 'state_orbit_fibers', 0, 'uniform_group_not_replaced_by_state_weights'])
    bump(11, 'projective_phase', ['controls', 'projective_phase', 'central_phase_power8'])
    put(11, 'quotient_finite_center', ['groups', 2, 'quotient'], 'finite_center')
    flip(11, 'phase_multiplicity', ['controls', 'projective_phase', 'omitted_from_uniform_class_multiplicity'])
    put(11, 'phase_word_chronology', ['controls', 'projective_phase', 'word'], [1, 0])
    bump(12, 'suffix_factor', c+['suffix_compression', 'factor'])
    put(12, 'independent_draw_weight', c+['draw_law', 'coordinate_weights', 0], '1')
    put(12, 'schedule_redrawn_each_clock', c+['draw_law', 'law'], 'independent_redraw_at_every_clock')
    bump(13, 'terminal_product', c+['terminal_class_table', 0, 0])
    put(13, 'emitted_wire_reused', c+['cuts', 1, 'hole'], [0])
    prep = next(i for i, p in enumerate(baseline['fixtures'][2]['preparations']) if p['kind'] == 'quantum_purified_formation')
    put(14, 'Ref_chart', f+['preparations', prep, 'reference_wires'], [0])
    put(14, 'EF_chart', f+['preparations', prep, 'formation_purifier_wires'], [])
    put(14, 'original_preparation_word', f+['preparations', prep, 'word'], [])
    put(15, 'missing_interior_subset', c+['cuts', 0, 'interiors'], [[]])
    put(15, 'wrong_access_mask', c+['cuts', 0, 'access_masks', 0], 99)
    for key in ['entropy_classical', 'entropy_classical_averaged', 'entropy_quantum', 'entropy_quantum_averaged']:
        bump(16, key, t+[key, 0])
    bump(17, 'flat_rank', ap+['conditioned_classical', 0, 'flat_rank'])
    bump(17, 'reduced_stabilizer_rank', ap+['rank_state0'])
    bump(18, 'real_response_rank', full+['logical_response_rank'])
    put(19, 'missing_split_pairs', ap+['descriptive', 'split_pairs'], [])
    flip(19, 'descriptive_success', ap+['descriptive', 'success'])
    put(20, 'classical_overlap', ap+['classical', 'cross_class_trace_overlap'], '0')
    put(20, 'missing_PVM', full+['classical', 'measurement'], None)
    flip(21, 'full_EF_decoupling', full+['coherent', 'success'])
    put(21, 'drop_EF_complement', ap+['quantum_purified', 'complement_wires'], [0, 1])
    put(21, 'Ref_not_first_selected_bit', full+['quantum_purified', 'ref_access_wires'], [0, 1, 2])
    for criterion in ['descriptive', 'classical', 'coherent']:
        bump(22, criterion+'_minimum', t+['budgets', 0, criterion, 'minimum'])
        put(22, criterion+'_witness', t+['budgets', 0, criterion, 'witness'], [])
        put(22, criterion+'_exclusions', t+['budgets', 0, criterion, 'excluded'], [])
    bump(23, 'buyback', t+['buyback', 0, 0, 'minimum_split_pairs'])
    bump(23, 'HP', t+['hp', 'coherent'])
    bump(23, 'saturation', t+['saturation', 'classical'])
    put(23, 'maximal_mixedness', t+['maximal_mixed_cuts', 'classical'], [])
    put(23, 'island_mismatch_set', t+['mismatches', 'classical_island'], [])
    lp = c+['laws', 'primary_classical']
    bump(24, 'two_time_count', lp+['integer_process', 'two_time', 0, 'cells', 0, 'count'])
    put(24, 'conditional_probability', lp+['supported_rows', 0, 'next', 0, 'probability'], '2')
    terminal_row = len(at(baseline, lp+['supported_rows']))-1
    put(24, 'terminal_absorption_probability', lp+['supported_rows', terminal_row, 'next', 0, 'probability'], '0')
    put(24, 'unsupported_row_rule', c+['laws', 'total_unsupported_row_rule'], 'redraw_schedule')
    put(25, 'hidden_S_CD_zero', ['controls', 'hidden_schedule_positive_cd', 0, 'true_row_loss_nats', 'prime_coefficients'], {})
    put(25, 'known_S_CD_positive', ['controls', 'hidden_schedule_positive_cd', 0, 'known_instance_loss_nats', 'prime_coefficients'], {'2': '1'})
    flip(25, 'unknown_S_classical_twirl', ['controls', 'unknown_schedule_twirl', 1, 'classical_diaries_equal'])
    flip(25, 'unknown_S_Ref_twirl', ['controls', 'unknown_schedule_twirl', 1, 'quantum_ref_decoupled'])
    flip(25, 'known_S_terminal_budget', ['controls', 'unknown_schedule_twirl', 1, 'all_known_instance_terminal_budgets_zero'])
    for field in ['hawking_tv', 'island_tv']:
        put(26, field, lp+['supported_rows', 0, field], '2')
    put(26, 'island_KL', lp+['supported_rows', 0, 'island_kl'], 'zero')
    flip(27, 'same_state_recovery', ['controls', 'same_state_different_recovery', 'right_coherent_success'])
    bump(27, 'same_state_access', ['controls', 'same_state_different_recovery', 'access_mask'])
    flip(28, 'formation_hole_only', ['controls', 'formation_ef', 'hole_only_decoupled'])
    flip(28, 'formation_full_EF', ['controls', 'formation_ef', 'full_complement_decoupled'])
    put(28, 'known_f_correction', ['controls', 'formation_ef', 'conditioned_corrections', 1, 'word'], [])
    put(29, 'source_hash', ['metadata', 'source_hashes', 'src/six_birds_bh/stabilizer.py'], '0'*64)
    put(29, 'forbidden_reuse', ['metadata', 'allowed_reuse', 0, 'declarations', 0], 'recovery')
    for flag in baseline['scope']:
        flip(30, 'scope_'+flag, ['scope', flag])
    return result
