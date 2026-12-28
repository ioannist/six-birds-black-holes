"""Validate five owned original entropy conditional-row proofs and their proper base.

Reads durable repository data only; no Lean, private export, build cache, raw
helper execution, numerical reconstruction or backlog promotion occurs here.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re
ROOT = Path(__file__).resolve().parents[1]
BASE_HELPER = 'scripts/check_recovery_time_sources.py'
BASE_HELPER_SHA = '4f76a3544f51b67f468409be6ec27c9965948b983067b210ea0aaba4d4e85af5'
SELECTION = 'docs/sources/P192_ENTROPY_CONDITIONAL_SOURCE_SELECTION.json'
SELECTION_SHA = '1740d17890ba93e283093502c9f7472dbd37b61d9689fec4532f5c9afd913d6f'
PROMOTION = 'docs/sources/P192_ENTROPY_CONDITIONAL_PROMOTION.json'
BUILD = 'review/execution/P192_OWNED_BUILD_CHECK.json'
NAMESPACE = {'SixBirdsBH.Research.EntropyConditional': 'SixBirdsBH.Prediction.EntropyConditional'}
NS_ORDER = ['SixBirdsBH.Research.EntropyConditional']
OWN = {'P183_CONDITIONAL_SOURCE': 'SixBirdsBH.Prediction.EntropyConditional.Source', 'P183_CONDITIONAL_ROWS': 'SixBirdsBH.Prediction.EntropyConditional.Rows', 'P183_CONDITIONAL_RETURN': 'SixBirdsBH.Prediction.EntropyConditional.Return', 'P183_CONDITIONAL_WINDOW': 'SixBirdsBH.Prediction.EntropyConditional.Window', 'P183_CONDITIONAL_ISLAND': 'SixBirdsBH.Prediction.EntropyConditional.Island'}
FOREIGN = {}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SCOPE = {'N0_boundary_scope': 'singleton entropy-grid law plus imported empty-radiation facts', 'actual_one_bit_mismatch_to_purity_excess': True, 'actual_prepared_primary_entropy_integrality_and_finite_grid': True, 'actual_terminal_entropy_current_law_next_row_and_supported_island_zero_TV': True, 'actual_true_joint_and_owned_Bayes_disintegration': True, 'actual_typical_mass_and_rare_total_error_bound': True, 'entropy_only_Markov_or_multitime_product': False, 'exact_weighted_TV_equals_actual_next_mismatch': True, 'finite_KL_against_exact_point_kernel': False, 'formation_averaged_q_m_plus_k_substitution': False, 'full_exact_island_A4_or_goal_complete': False, 'literal_GridKernels_clock_only_target_and_tagged_TV': True, 'mean_entropy_row_or_known_S_replacement': False, 'named_conditioned_classical_q0_quantum_qm_source_return': True, 'new_N0_random_sampler_constructed': False, 'original_hidden_retained_schedule_mismatch_probability': True, 'physical_gravity_or_temperature_calibration': False, 'quantitative_offcritical_window_named_primary_rows': True, 'raw_proof_review_root_route_advice_disclosed': True, 'supported_row_error_capped_one_with_actual_mass_denominator': True, 'typical_row_gate_ec_lt_one_and_critical_ec_eq_one': True, 'uniform_supported_rare_row_error': False, 'unsupported_rows_inherit_original_law_posterior_fallback': True, 'zero_physical_entropy_grid_trivial_without_next_draw': True}

def need(value, message):
    if not value:
        raise ValueError(message)

def bootstrap():
    path = ROOT / BASE_HELPER
    need(path.resolve().is_relative_to(ROOT) and path.resolve() == path, 'owned base guard path')
    need(hashlib.sha256(path.read_bytes()).hexdigest() == BASE_HELPER_SHA, 'frozen owned base validator')
    spec = importlib.util.spec_from_file_location('uniform_source_base', path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper

def relocate_name(name):
    for before in NS_ORDER:
        name = name.replace(before, NAMESPACE[before])
    return name

def relocated_source(h, source, manifest):
    lines = []
    for line in h.safe(source).read_text().splitlines():
        lines.append('import ' + manifest['import_module_map'].get(line[7:], line[7:])
                     if line.startswith('import ') else relocate_name(line))
    return '\n'.join(lines) + '\n'

def raw_fields(h, raw, row, leaf, names):
    need(raw['schema'] == 'p183-original-recovery-failure-focused-check-v1', 'literal unmonitored input-kernel receipt schema')
    need(set(raw) == {'bindings_stable', 'command', 'elapsed_seconds', 'expected_roots', 'export', 'export_sha256', 'log', 'log_sha256', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'scope', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code'}, 'exact raw protocol; no invented monitoring or controller snapshots')
    need(raw['status'] == 'PASS' and type(raw['terminal_exit_code']) is int and raw['terminal_exit_code'] == 0 and raw['bindings_stable'] is True, 'actual stable raw terminal')
    need(row['receipt_kind'] == leaf['receipt_kind'] == 'P183_FOCUSED_SCALAR_SOURCE_HASH_NO_PROCESS_MONITOR', 'explicit unmonitored receipt kind')
    module = row['raw_module']
    source = 'review/exploration/' + module + '.lean'
    snapshot = 'review/exploration/' + module + '_' + leaf['version'] + '.lean'
    controller = 'review/exploration/P183_CONDITIONAL_BUILD.py'
    bindings = raw['source_bindings']
    need(raw['source'] == source == row['source'] and raw['snapshot'] == snapshot, 'exact raw source and snapshot roles')
    need(type(raw['source_sha256']) is str and raw['source_sha256'] == raw['snapshot_sha256'] == bindings[source] == leaf['source_sha256'], 'scalar raw source hash and actual closure')
    need('-j1' in ' '.join(raw['command']) and 'LEAN_NUM_THREADS=1' in ' '.join(raw['command']), 'actual raw single-thread invocation')
    need(row['raw_process_evidence'] is None and leaf['raw_process_evidence'] is None and row['raw_controller_snapshot'] is None and row['raw_controller_snapshot_sha256'] is None, 'unmonitored raw roles are explicitly None')
    roles = [(snapshot, 'raw_snapshot', raw['snapshot_sha256']), (controller, 'raw_controller_source', bindings[controller]), (raw['log'], 'raw_log', raw['log_sha256'])]
    for path, role, digest in roles:
        need(path == row[role] and digest == row[role + '_sha256'], 'explicit raw documentary role')
        h.verify({path: digest})
        names.add(path)
    need(h.safe(snapshot).read_bytes() == h.safe(source).read_bytes(), 'actual raw source snapshot')
    need(type(raw['queried_root_count']) is int and raw['queried_root_count'] == len(raw['queried_roots']), 'actual raw root count')
    return bindings, raw['expected_roots']

def historical_registration(h, selection, manifest, names):
    history = selection['historical_registration_evidence']
    need(history == manifest['historical_registration_evidence'], 'same explicit historical registration evidence')
    need(selection['historical_registration_current_path_not_required'] is True and manifest['historical_registration_current_path_not_required'] is True, 'registration is archive-only')
    index = 'review/execution/P192_REGISTRATION_BEFORE.json'
    archive = 'review/execution/P192_REGISTRATION_BEFORE/Theory.lean'
    need(set(history) == {index, archive}, 'exact registration archive roles')
    h.verify(history)
    record = h.read(index)
    need(record['schema'] == 'p192-historical-registration-archive-v1' and record['original_path'] == 'lean/SixBirdsBH/Theory.lean' and record['archive'] == archive, 'actual historical registration identity')
    need(record['sha256'] == history[archive] and record['P161_P162_P170_P178_P186_P188_registration_or_execution_maps_consumed'] is False, 'archive bytes bound; no execution maps as theorem premises')
    names.update(history)
    return history

def check(sources_only=False):
    base_guard = bootstrap()
    base_status = base_guard.check(False)
    need(base_status['combined_modules'] == 102 and base_status['combined_roots'] == 567, 'actual proper recovery-time base')
    h = base_guard.bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap()
    names, base_complete = h.proper_sources(True)
    need(base_complete, 'mandatory actual17/91 proper dependency')
    names.update([BASE_HELPER, base_guard.BASE_HELPER])
    names.update(['scripts/check_uniform_channel_sources.py', 'scripts/primary_clifford/source_protocol.py'])
    for tag in ['P123_UNIFORM_CHANNEL', 'P129_PACKED_FRAME', 'P143_FINAL_CHANNEL', 'P146_QUANTUM_PREFIX', 'P152_UNIFORM_PURITY', 'P164_EARLY_CLASSICAL', 'P166_SATURATION', 'P175_INPUT_KERNEL', 'P179_RECOVERY_FAILURE', 'P182_RECOVERY_TIME']:
        promotion = 'docs/sources/' + tag + '_PROMOTION.json'
        selected = 'docs/sources/' + tag + '_SOURCE_SELECTION.json'
        build = 'review/execution/' + tag.split('_')[0] + '_OWNED_BUILD_CHECK.json'
        bm, br = (h.read(promotion), h.read(build))
        names.update([promotion, selected, build, bm['staging_script']])
        for bindings in [bm['frozen_evidence'], br['frozen_source_bindings'], br['before_run_snapshots']]:
            h.verify(bindings)
            names.update(bindings)
        for row in bm['files']:
            names.update([row['source'], row['target'], row['source_receipt'], row['raw_snapshot'], row['raw_log']])
        for row in br['modules']:
            names.update([row['log'], row['snapshot']])
    need(h.sha(h.safe(SELECTION)) == SELECTION_SHA, 'exact independently reviewed conditional-row selection')
    selection, manifest = (h.read(SELECTION), h.read(PROMOTION))
    foreign = {}
    need(FOREIGN == foreign, 'no foreign raw aliases in this packet')
    imports = dict(foreign, **OWN)
    namespaces = dict(NAMESPACE)
    need(selection['namespace_replacement_order'] == manifest['namespace_replacement_order'] == NS_ORDER and set(NS_ORDER) == set(NAMESPACE), 'exact declared namespace replacement order')
    need(selection['import_module_map'] == manifest['import_module_map'] == imports, 'exact complete module maps')
    need(selection['own_import_module_map'] == manifest['own_import_module_map'] == OWN and selection['foreign_import_module_map'] == manifest['foreign_import_module_map'] == foreign, 'exact own and proper foreign import maps')
    need(selection['namespace_map'] == manifest['namespace_map'] == namespaces, 'exact full namespace maps')
    old_owners = {}
    need(selection['accepted_old_raw_module_owner_map'] == manifest['accepted_old_raw_module_owner_map'] == {}, 'no borrowed raw source closure')
    reviews = selection['required_reviews']
    expected_reviews = [{'check': 'review/P187_CONDITIONAL_PROOF_REVIEW_CHECK.json', 'expected_status': 'PASS_RAW_ORIGINAL_ENTROPY_CONDITIONAL_ROW_PROOF_REVIEW', 'review_kind': 'independent_raw_proof_review_root_route_advice_disclosed'}, {'check': 'review/P185_RECOVERY_TIME_INTEGRATION_REVIEW_CHECK.json', 'expected_status': 'PASS_OWNED_PROOF_SOURCE_REVIEW', 'review_kind': 'independent_base_ownership_review'}]
    need(manifest['required_reviews'] == reviews == expected_reviews, 'exact independent raw and base review triples')
    need(manifest['independent_reviews'] == selection['independent_reviews'] == reviews and manifest['root_proof_reviews'] == selection['root_proof_reviews'] == [], 'both actual reviews independent; no invented root role')
    need(all(h.read(r['check'])['status'] == r['expected_status'] for r in reviews), 'actual accepted review endpoints')
    proof_review = h.read('review/P187_CONDITIONAL_PROOF_REVIEW_CHECK.json')
    need(proof_review['root_route_advice_disclosed'] is True and proof_review['reviewer_authored_P183'] is False, 'actual independent review provenance')
    need(proof_review['actual_original_source_integrality_purity_and_moment_earned'] is True and proof_review['actual_hidden_schedule_bivariate_pushforward_and_disintegration'] is True, 'actual original-source conditional-row coverage')
    need(proof_review['normalized_TV_weighted_identity_supported_and_typical_bounds'] is True and proof_review['terminal_literal_island_supported_return'] is True, 'actual normalized/support/terminal return')
    need(proof_review['entropy_only_Markovity_or_multitime_product_claim'] is False and proof_review['finite_KL_or_exact_island_law_claim'] is False, 'conditional scope fences retained')
    need([r['raw_module'] for r in selection['leaves']] == list(OWN), 'exact five selected leaves')
    need(type(manifest['module_count']) is int and manifest['module_count'] == 5 and (type(manifest['curated_root_count']) is int) and (manifest['curated_root_count'] == 40), 'exact5/40 ownership')
    need(manifest['source_selection'] == SELECTION and manifest['source_selection_sha256'] == SELECTION_SHA, 'selected ownership chain')
    need(manifest['mathematical_body_changes'] is False and manifest['existing_owned_files_modified'] == [], 'exact relocation scope')
    need(manifest['canonical_validator_requires_private_exports_or_sibling_paths'] is False, 'standalone proof authority')
    need(type(selection['scope']) is dict and type(manifest['scope']) is dict
         and selection['scope'] == manifest['scope'] == SCOPE
         and all(type(selection['scope'][k]) is type(v) and type(manifest['scope'][k]) is type(v) for k, v in SCOPE.items()),
         'complete literal and typed reviewed mathematical scope')
    need(selection['scope']['new_N0_random_sampler_constructed'] is False
         and selection['scope']['N0_boundary_scope'] == 'singleton entropy-grid law plus imported empty-radiation facts'
         and selection['scope']['raw_proof_review_root_route_advice_disclosed'] is True,
         'actual empty-grid boundary and review provenance; no invented sampler')
    base_manifest = h.read('docs/sources/P182_RECOVERY_TIME_PROMOTION.json')
    expected_packets = base_manifest['base_proper_packets'] + [dict(
        promotion_manifest='docs/sources/P182_RECOVERY_TIME_PROMOTION.json',
        proper_build='review/execution/P182_OWNED_BUILD_CHECK.json',
        source_selection='docs/sources/P182_RECOVERY_TIME_SOURCE_SELECTION.json',
        module_count=12, curated_root_count=48, documentary_artifact_count=60)]
    need(selection['base_proper_packets'] == manifest['base_proper_packets'] == expected_packets,
         'all eleven accepted proper predecessors retained')
    need(selection['base_counts'] == manifest['base_counts'] == dict(modules=102, roots=567, documentary_artifacts=510)
         and selection['combined_after_proper_build'] == manifest['combined_after_proper_build'] == dict(modules=107, roots=607, documentary_artifacts=535),
         'exact prior and extended proper cohort counts')
    need(all(selection[k] is False and manifest[k] is False
             for k in ['proper_build_complete', 'full_checkpoint_complete', 'original_rows_promoted', 'full_goal_complete']),
         'staged metadata does not fabricate a proper or global completion')
    h.verify(selection['frozen_evidence'])
    h.verify(manifest['frozen_evidence'])
    need(selection['frozen_evidence'] == manifest['frozen_evidence'], 'complete selected evidence retained')
    need(all(n != 'lean/SixBirdsBH/Theory.lean' and not n.startswith(('review/execution/P161', 'review/execution/P162', 'review/execution/P170', 'review/P178', 'review/execution/P186', 'review/P188')) for n in selection['frozen_evidence']), 'no live registration in mathematical freeze')
    history = historical_registration(h, selection, manifest, names)
    names.update(selection['frozen_evidence'])
    names.update([SELECTION, PROMOTION, BASE_HELPER])
    owners = manifest['files']
    need(len(owners) == 5 and [r['raw_module'] for r in owners] == list(OWN), 'exact five ordered owners')
    selected = {r['raw_module']: r for r in selection['leaves']}
    raw_modules = {r['raw_module']: r['source'] for r in owners}
    roots = {}
    for row in owners:
        leaf = selected[row['raw_module']]
        need(row['owned_module'] == OWN[row['raw_module']] and row['target'] == 'lean/' + row['owned_module'].replace('.', '/') + '.lean', 'literal module/source identity')
        need((row['source'], row['source_sha256'], row['source_receipt'], row['source_receipt_sha256']) == (leaf['source'], leaf['source_sha256'], leaf['receipt'], leaf['receipt_sha256']), 'selected raw receipt identity')
        h.verify({row['source']: row['source_sha256'], row['target']: row['target_sha256'], leaf['receipt']: leaf['receipt_sha256']})
        need(h.safe(row['target']).read_text() == relocated_source(h, row['source'], manifest), 'namespace/import-only body')
        raw = h.read(leaf['receipt'])
        need(row['historical_raw_export_sha256'] == leaf['historical_raw_export_sha256'] == raw['export_sha256'] and type(raw['export_sha256']) is str and re.fullmatch('[0-9a-f]{64}', raw['export_sha256']), 'exact historical export digest; export never opened')
        bindings, expected = raw_fields(h, raw, row, leaf, names)
        need(raw['queried_roots'] == leaf['queried_roots'] == row['raw_queried_roots'], 'exact raw root map')
        need(set(expected) == set(raw['queried_roots']), 'exact raw expected-root coverage')
        printed = h.printed_axioms(h.safe(raw['log']))
        need(all((printed.get(n) == set(axes) and set(axes) <= ALLOWED for n, axes in raw['queried_roots'].items())), 'actual raw standard roots')
        need(set(printed) == set(raw['queried_roots']) == set(row['raw_log_queried_roots']) == set(leaf['log_queried_roots']), 'exact actual raw log-root coverage')
        need(all(printed[n] == set(row['raw_log_queried_roots'][n]) == set(leaf['log_queried_roots'][n]) for n in printed), 'both original log-axis maps retained')
        moved = {}
        for name, axes in raw['queried_roots'].items():
            name = relocate_name(name)
            moved[name] = axes
        need(moved == row['owned_queried_roots'] and (not set(roots) & set(moved)), 'complete unique root relocation')
        roots.update(moved)
        queries = re.findall('^#print axioms\\s+(\\S+)\\s*$', h.safe(row['target']).read_text(), re.M)
        resolved = [[name for name in moved if name == token or name.endswith('.' + token)] for token in queries]
        need(all((len(xs) == 1 for xs in resolved)) and len(resolved) == len(moved) and ({xs[0] for xs in resolved} == set(moved)), 'actual selected source queries')
        h.verify(bindings)
        names.update(bindings)
        need(h.repository_closure([row['source']], raw_modules) <= set(bindings), 'raw actual import coverage')
        names.update([leaf['receipt'], row['source'], row['target']])
    need(len(roots) == 40, 'exact40 curated new roots')
    raw_graph = h.repository_closure([r['source'] for r in owners], raw_modules)
    owned_graph = h.repository_closure([r['target'] for r in owners], {})
    need(len(raw_graph) == len(owned_graph) == 278 and len(raw_graph | owned_graph) == 283, 'independently derived actual raw and proper graphs')
    for key, count in [('raw_source_count', 278), ('owned_source_count', 278), ('raw_and_owned_union_source_count', 283)]:
        need(type(manifest[key]) is int and manifest[key] == count and type(selection[key]) is int and selection[key] == count, 'recorded actual graph sizes')
    for role, graph in [('raw', raw_graph), ('owned', owned_graph)]:
        closure = {n: h.sha(h.safe(n)) for n in graph}
        imports_graph = {n: re.findall(r'^import\s+(\S+)\s*$', h.safe(n).read_text(), re.M) for n in graph}
        need(manifest[role + '_Lean_source_closure'] == selection[role + '_Lean_source_closure'] == closure, 'exact ' + role + ' source closure')
        need(manifest[role + '_Lean_source_graph'] == selection[role + '_Lean_source_graph'] == imports_graph, 'exact ' + role + ' imports')
    need(manifest['raw_and_owned_Lean_source_closure'] == {n: h.sha(h.safe(n)) for n in raw_graph | owned_graph}, 'exact union source closure')
    need('lean/SixBirdsBH/Theory.lean' not in raw_graph | owned_graph, 'registration root absent from mathematical graphs')
    need(raw_graph <= set(selection['frozen_evidence']), 'selected actual raw dependency closure')
    checkpoint_axes = h.read('review/exploration/P183_CONDITIONAL_CHECKPOINT_v01.json')['queried_roots']
    review_axes = h.read('review/P187_CONDITIONAL_PROOF_REVIEW_CHECK.json')['queried_roots']
    need(selection['raw_checkpoint_queried_roots'] == manifest['raw_checkpoint_queried_roots'] == checkpoint_axes, 'original checkpoint axiom arrays retained')
    need(selection['raw_proof_review_queried_roots'] == manifest['raw_proof_review_queried_roots'] == review_axes, 'original proof-review axiom arrays retained')
    need(set(checkpoint_axes) == set(review_axes) and all(set(checkpoint_axes[n]) == set(review_axes[n]) for n in checkpoint_axes), 'independent proof review agrees by actual axiom sets')
    if not (ROOT / BUILD).is_file():
        need(sources_only, 'new proper conditional-row gate pending')
        return dict(status='ENTROPY_CONDITIONAL_PROPER_BUILD_PENDING', sources=len(names), base_modules=102, base_roots=567, new_proper_verified=False, full_goal_complete=False)
    report = h.read(BUILD)
    need(report['status'] == 'PASS' and report['exception'] is None and (report['source_edits_during_build'] is False), 'actual stable proper conditional-row gate')
    need(type(report['module_count']) is int and report['module_count'] == 5 and (type(report['queried_root_count']) is int) and (report['queried_root_count'] == 40), 'proper5/40 counts')
    need(report['promotion_manifest'] == PROMOTION and report['promotion_manifest_sha256'] == h.sha(h.safe(PROMOTION)), 'proper ownership binding')
    need(report['staging_script_sha256'] == manifest['staging_script_sha256'] == h.sha(h.safe(manifest['staging_script'])), 'proper controller identity')
    need(report['historical_registration_bindings'] == history, 'proper historical archive coverage')
    h.verify(report['historical_registration_bindings'])
    need(all(n != 'lean/SixBirdsBH/Theory.lean' and not n.startswith(('review/execution/P161', 'review/execution/P162', 'review/execution/P170', 'review/P178', 'review/execution/P186', 'review/P188')) for n in report['frozen_source_bindings']), 'proper freeze excludes live registration')
    h.verify(report['frozen_source_bindings'])
    required = dict(selection['frozen_evidence'])
    required.update(manifest['raw_and_owned_Lean_source_closure'])
    need(manifest['staging_script'] == 'review/execution/P192_STAGE.py' and manifest['process_monitor'] == 'review/execution/P71_STAGE.py', 'exact proper controller and observer roles')
    required.update({SELECTION: SELECTION_SHA, PROMOTION: h.sha(h.safe(PROMOTION)),
                     manifest['staging_script']: manifest['staging_script_sha256'],
                     manifest['process_monitor']: manifest['process_monitor_sha256']})
    need(all(report['frozen_source_bindings'].get(n) == digest for n, digest in required.items()), 'complete actual proper evidence freeze')
    names.update(report['frozen_source_bindings'])
    need(raw_graph | owned_graph <= set(report['frozen_source_bindings']), 'proper actual import closure')
    roles = {'review/execution/P192_STAGE_v01_snapshot.py': manifest['staging_script'], 'review/execution/P192_SELECTION_v01_snapshot.json': SELECTION, 'review/execution/P192_PROMOTION_v01_snapshot.json': PROMOTION}
    need(set(report['before_run_snapshots']) == set(roles), 'exact before-run evidence roles')
    h.verify(report['before_run_snapshots'])
    names.update(report['before_run_snapshots'])
    need(all((h.safe(a).read_bytes() == h.safe(b).read_bytes() for a, b in roles.items())), 'before-run source equality')
    need(len(report['modules']) == 5, 'every proper new leaf')
    wanted = {r['owned_module']: r for r in owners}
    seen = set()
    artifacts = 0
    for row in report['modules']:
        module = row['module']
        need(module in wanted and module not in seen, 'proper module coverage')
        seen.add(module)
        owner = wanted[module]
        need(row['source'] == owner['target'] and row['source_sha256'] == owner['target_sha256'], 'proper actual owner source')
        need(all((type(row[k]) is int and 0 <= row[k] for k in ['exit_code', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed'])) and row['exit_code'] == 0 and (row['monitor_exception'] is None) and (row['maximum_descendant_compilers_observed'] <= 1) and (row['maximum_repo_compilers_observed'] <= 2), 'actual proper terminal/process counts')
        need(row['command'] == ['lake', 'build', '+' + module] and row['compiler_samples'] and all((s['LEAN_NUM_THREADS'] in {'1', 'process exited before environment sample'} for s in row['compiler_samples'])), 'proper compiler mechanism')
        h.verify({row['log']: row['log_sha256'], row['snapshot']: row['snapshot_sha256']})
        need(h.safe(row['snapshot']).read_bytes() == h.safe(owner['target']).read_bytes(), 'proper source/snapshot equality')
        printed = h.printed_axioms(h.safe(row['log']))
        need(row['queried_roots'] == owner['owned_queried_roots'] and all((printed.get(n) == set(a) for n, a in row['queried_roots'].items())), 'actual proper standard roots')
        stem = module.replace('.', '/')
        paths = {'lean/.lake/build/lib/lean/' + stem + s for s in ['.olean', '.ilean', '.trace']}
        paths.update(('lean/.lake/build/ir/' + stem + s for s in ['.c', '.setup.json']))
        need(set(row['lake_artifacts']) == paths and all((type(d) is str and re.fullmatch('[0-9a-f]{64}', d) for d in row['lake_artifacts'].values())), 'five exact documentary artifacts; never opened')
        artifacts += len(paths)
        names.update([row['log'], row['snapshot']])
    need(seen == set(wanted) and artifacts == 25, 'proper5/40/25 complete')
    names.add(BUILD)
    return dict(status='PASS_OWNED_ENTROPY_CONDITIONAL_SOURCES', sources=len(names), new_modules=5, new_roots=40, new_documentary_artifacts=25, combined_modules=107, combined_roots=607, new_proper_verified=True, scientific_reconstruction_performed=False, full_goal_complete=False)
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.sources_only), sort_keys=True))
