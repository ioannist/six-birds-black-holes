#!/usr/bin/env python3
"""Compare independently checked outcomes with immutable pre-evaluation claims.

This forecast comparison is separate from the scientific reconstruction. It
never supplies an outcome to either physical builder or classifier.
"""
import hashlib
import json
from pathlib import Path

from check_coherent_models import read_matrix
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = 'experiments/kill_tests/P5_KILL_INPUTS_AND_EXPECTATIONS_v02.json'
MODEL = 'certificates/kill_tests_v1/models.json'


def require(value, message):
    if not value:
        raise ValueError(message)


def prime_logs(actual, expected, where):
    require(actual == dict(infinite=False, log_prime_coefficients=expected), where)


def check_expected(packet, contract):
    require(packet['coverage'] == contract['coverage'], 'complete frozen panel coverage')
    raw = {p['id']: p for p in packet['physics']}
    access = {p['case_id']: p for p in packet['access']}
    expected = contract['expected']
    for identifier, prediction in expected['profiles'].items():
        result = access[identifier]
        for name in ('descriptive', 'operational_classical', 'operational_coherent'):
            require(result['budgets'][name] == prediction[name + '_budget'],
                    identifier + ': frozen ' + name + ' budget')
        require(result['radiation_times'] == prediction['radiation_times'], identifier + ': three boundaries')
        require(all(row['time'] == prediction['saturation_time'] for row in result['saturation']),
                identifier + ': actual saturation')
        require(result['clocks'][-1]['statuses'] == prediction['terminal_status'],
                identifier + ': typed terminal statuses')
        if 'conditioned_purities' in prediction:
            for t, p in enumerate(prediction['conditioned_purities']):
                require(all(row['purity'] == p for row in raw[identifier]['clocks'][t]['conditioned']),
                        identifier + ': actual conditioned purity at ' + str(t))
        if 'terminal_zero_grade' in prediction:
            require({b: result['clocks'][-1]['native_zero'][b]['success'] for b in ('classical', 'coherent')} ==
                    prediction['terminal_zero_grade'], identifier + ': complete zero-grade exclusions')
        if 'first_emission_status' in prediction:
            first = result['clocks'][1]
            require(first['statuses'] == prediction['first_emission_status'], identifier + ': first typed statuses')
            require(first['cells'][0]['descriptive_success'] == prediction['first_emission_classical_semantic'] and
                    first['cells'][0]['operational_classical_success'] ==
                    prediction['first_emission_perfect_classical_channel'], identifier + ': label/channel separation')
    pairs = packet['paired_controls']
    prime_logs(pairs['clock']['hidden_intrinsic'], expected['clock']['hidden_intrinsic_prime_logs'],
               'hidden clock exact intrinsic')
    prime_logs(pairs['clock']['cleared_intrinsic'], expected['clock']['cleared_intrinsic_prime_logs'],
               'exposed clock exact intrinsic')
    require(pairs['clock']['alias_removed'], 'actual clock-conditioned rows remove protocol residue')
    require(all(row['cuts'] == expected['clock']['hawking_mismatch_cuts_survive']
                for row in pairs['clock']['physical_hawking_mismatches']), 'physical law error survives clearing')
    require('no_initial_thermal_ramp' in access['idle']['rejection_flags'] and
            'no_initial_thermal_ramp' in access['swap']['rejection_flags'] and
            'no_initial_thermal_ramp' not in access['bell_spectator']['rejection_flags'],
            'conditioned identity/SWAP and entangling twin have different initial ramp')
    for name in ('idle', 'swap'):
        require(all(row['cuts'][0] == expected['nonscrambling']['identity_swap_first_hawking_mismatch']
                    for row in access[name]['raw_hawking_mismatches']), 'initial pure wrong-kernel control')
    information = packet['information']
    for kind, field in [('density_exact', 'phase_exact_intrinsic_by_cut'),
                        ('pauli_local', 'phase_local_ell1_ell2_intrinsic_by_cut')]:
        for record in information:
            if record['case_id'] != 'phase_labels' or record['view']['kind'] != kind:
                continue
            if kind == 'pauli_local' and record['view']['ell'] == 0:
                prime_logs(record['star_audit']['intrinsic_deficit'], {}, 'zero-local coarse intrinsic')
            else:
                t = record['clock_law'][0]['time']
                prime_logs(record['star_audit']['intrinsic_deficit'], expected['lenses'][field][t],
                           'actual exact/local lens disclosure and later closure')
            require(record['hawking_audit'] is None, 'no Hawking kernel supplied on extra observables')
    for record in information:
        if record['view']['kind'] == 'constant':
            require(record['alphabet'] == [0], 'constant observation alphabet is singleton')
            for name in ('intrinsic_deficit', 'predictive_loss', 'misspecification'):
                prime_logs(record['star_audit'][name], {}, 'constant unique-kernel exactness')
            require(record['hawking_audit'] is None, 'Hawking undefined on constant lens')
    lens = pairs['lenses']
    require(lens['first_radiation_density_count'] == expected['lenses']['phase_exact_distinct_at_first_emission']
            and lens['first_classical_descriptive'] and not lens['first_classical_operational'] and
            lens['first_classical_status'] == 'noCode', 'four exact labels do not install physical decoder')
    for epsilon in expected['lenses']['bell_grid_epsilons']:
        records = [r for r in information if r['case_id'] == 'bell_spectator' and
                   r['view'] == dict(kind='entropy_grid', epsilon=epsilon)]
        require(len(records) == 3 and all(r['intrinsic_zero'] for r in records), 'complete frozen grid ladder')
        failed = [r['clock_law'][0]['time'] for r in records
                  if r['hawking_audit']['misspecification'].get('infinite') or
                  r['hawking_audit']['misspecification'].get('log_prime_coefficients')]
        require(failed == expected['lenses']['bell_grid_hawking_mismatch_cuts'], 'grid-scoped mismatch return')
    catalog = pairs['catalog']
    for identifier, field in [('catalog_basis', 'basis_first_emitted_purity_distribution'),
                              ('catalog_stabilizer6', 'stabilizer6_first_emitted_purity_distribution'),
                              ('catalog_rotated6', 'rotated6_first_emitted_purity_distribution')]:
        require(catalog['first_purity_distributions'][identifier] == expected['catalog'][field],
                'actual catalog-conditioned purity distribution')
        logs = expected['catalog']['basis_initial_intrinsic_prime_logs'] if identifier == 'catalog_basis' else \
            expected['catalog']['other_initial_intrinsic_prime_logs']
        prime_logs(catalog['initial_intrinsic'][identifier], logs, 'actual catalog typing')
    require(catalog['formation_means_equal'] and catalog['averaged_reference_channels_equal'] and
            catalog['operational_budgets_equal'] and not catalog['zero_intrinsic_robustness'],
            'catalog robustness fails while averaged physical channels and operational budgets agree')
    coherence = pairs['coherence']
    bell = sp.Matrix([[1, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]]) / 2
    require(coherence['classical_basis_responses_equal'] and
            read_matrix(coherence['clear_reference_output'], 4, 4) == bell and
            read_matrix(coherence['dephased_reference_output'], 4, 4) == sp.diag(sp.Rational(1, 2), 0, 0, sp.Rational(1, 2)),
            'actual retained reference distinguishes literal dephasing from coherent return')
    nonunitary = pairs['nonunitary']
    require(nonunitary['reset_unregularized_exact'] and nonunitary['reset_regularization_excess_zero'] and
            nonunitary['no_recovery_after_first_reset'], 'actual emitted reset repairs law and destroys diary recovery')
    for baseline in nonunitary['reset_regularization_baselines']:
        prime_logs(baseline, expected['nonunitary']['reset_canonical_regularization_baseline_prime_logs'],
                   'positive regularization baseline retained')
    for t, bill in enumerate(nonunitary['reset_operation_bills']):
        require(bill['discarded_emitted_qubits'] == t and bill['prepared_mixed_qubits'] == t,
                'actual primitive discard/prepare ledger')
    require(all(rank == 1 for rank in nonunitary['unitary_channel_ranks']) and
            all(rank > 1 for rank in nonunitary['reset_channel_ranks'][1:]), 'actual changed substrate')
    return dict(profiles=len(expected['profiles']), paired_families=5, expected_outcomes_match=True,
                note='Forecast comparison only; scientific reconstruction is a separate required check.')


def main():
    packet = json.loads((ROOT / MODEL).read_text())
    contract = json.loads((ROOT / CONTRACT).read_text())
    require(packet['contract'] == dict(path=CONTRACT, sha256=hashlib.sha256((ROOT / CONTRACT).read_bytes()).hexdigest()),
            'same immutable pre-evaluation expectations')
    print('PASS frozen expected outcomes:', json.dumps(check_expected(packet, contract), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
