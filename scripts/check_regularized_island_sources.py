"""Validate five owned original regularized island KL proofs and their proper base.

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
BASE_HELPER = 'scripts/check_entropy_conditional_sources.py'
BASE_HELPER_SHA = '94a2ae1ff3dd3a09f3d2d4ce8fa2528d4376a1168ef67c28c8ac1ecc57b757d7'
SELECTION = 'docs/sources/P201_REGULARIZED_ISLAND_SOURCE_SELECTION.json'
SELECTION_SHA = 'bd322e63d4279060cf5d210d19ca438f05b1248a5d9dc6b3a9473e60c6911139'
PROMOTION = 'docs/sources/P201_REGULARIZED_ISLAND_PROMOTION.json'
BUILD = 'review/execution/P201_OWNED_BUILD_CHECK.json'
NAMESPACE = {'SixBirdsBH.Research.EntropyConditional': 'SixBirdsBH.Prediction.EntropyConditional', 'SixBirdsBH.Research.RegularizedIsland': 'SixBirdsBH.Prediction.RegularizedIsland'}
NS_ORDER = ['SixBirdsBH.Research.RegularizedIsland', 'SixBirdsBH.Research.EntropyConditional']
OWN = {'P189_REGULARIZED_LAW': 'SixBirdsBH.Prediction.RegularizedIsland.Law', 'P189_REGULARIZED_SOURCE': 'SixBirdsBH.Prediction.RegularizedIsland.Source', 'P189_REGULARIZED_CLOCK': 'SixBirdsBH.Prediction.RegularizedIsland.Clock', 'P189_REGULARIZED_ORIGINAL': 'SixBirdsBH.Prediction.RegularizedIsland.Original', 'P189_REGULARIZED_CONTROL': 'SixBirdsBH.Prediction.RegularizedIsland.Control'}
FOREIGN = {'P183_CONDITIONAL_ISLAND': 'SixBirdsBH.Prediction.EntropyConditional.Island'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SCOPE = {'actual_P183_next_mismatch_and_guarded_margin_earned': True, 'actual_absorbing_terminal_original_prediction_and_misspecification_zero': True, 'actual_original_hidden_retained_schedule_source_return': True, 'actual_tagged_conditional_Shannon_entropy_retained': True, 'entropy_only_Markov_or_multitime_product': False, 'eta_zero_regularized_finiteness': False, 'exact_point_infinite_KL_iff_positive_actual_mismatch': True, 'exact_predictive_crossentropy_baseline_plus_mismatch_loggap': True, 'fixed_entropy_alphabet_N_plus_1': True, 'fixed_entropy_alphabet_N_plus_one_smoothing': True, 'fixed_eta_total_loss_tends_zero': False, 'full_exact_island_A4_P6_or_goal_complete': False, 'genuine_extended_KL_finite_before_toReal': True, 'literal_clock_preserving_smoothed_island_emissions': True, 'matching_predictive_baseline_positive_M_gt_one': True, 'named_conditioned_classical_q0_quantum_qm_applicability': True, 'nats_loss_distinct_from_Renyi2_bit_readout_labels': True, 'no_time_average_or_smoothing_rate_claim': True, 'one_value_alphabet_and_zero_physical_no_emission_controls': True, 'physical_gravity_temperature_decoder_runtime_claim': False, 'raw_proof_review_scope_comments_disclosed': True, 'terminal_identity_not_smoothed': True, 'time_average_or_eta_rate_convergence': False, 'true_conditional_KL_retains_actual_Shannon_entropy_subtraction': True, 'universal_positive_lower_bound_on_misspecification': False, 'zero_intrinsic_deficit_or_known_schedule_swap': False}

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
    need(raw['schema'] == 'p189-original-recovery-failure-focused-check-v1', 'literal unmonitored input-kernel receipt schema')
    need(set(raw) == {'bindings_stable', 'command', 'elapsed_seconds', 'expected_roots', 'export', 'export_sha256', 'log', 'log_sha256', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'scope', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code'}, 'exact raw protocol; no invented monitoring or controller snapshots')
    need(raw['status'] == 'PASS' and type(raw['terminal_exit_code']) is int and raw['terminal_exit_code'] == 0 and raw['bindings_stable'] is True, 'actual stable raw terminal')
    need(row['receipt_kind'] == leaf['receipt_kind'] == 'P189_FOCUSED_SCALAR_SOURCE_HASH_NO_PROCESS_MONITOR', 'explicit unmonitored receipt kind')
    module = row['raw_module']
    source = 'review/exploration/' + module + '.lean'
    snapshot = 'review/exploration/' + module + '_' + leaf['version'] + '.lean'
    controller = 'review/exploration/P189_REGULARIZED_BUILD.py'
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
    index = 'review/execution/P201_REGISTRATION_BEFORE.json'
    archive = 'review/execution/P201_REGISTRATION_BEFORE/Theory.lean'
    need(set(history) == {index, archive}, 'exact registration archive roles')
    h.verify(history)
    record = h.read(index)
    need(record['schema'] == 'p201-historical-registration-archive-v1' and record['original_path'] == 'lean/SixBirdsBH/Theory.lean' and record['archive'] == archive, 'actual historical registration identity')
    need(record['sha256'] == history[archive] and record['P161_P162_P170_P178_P186_P188_registration_or_execution_maps_consumed'] is False, 'archive bytes bound; no execution maps as theorem premises')
    names.update(history)
    return history

def check(sources_only=False):
    base_guard = bootstrap()
    base_status = base_guard.check(False)
    need(base_status['combined_modules'] == 107 and base_status['combined_roots'] == 607, 'actual proper recovery-time base')
    h = base_guard.bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap().bootstrap()
    names, base_complete = h.proper_sources(True)
    need(base_complete, 'mandatory actual17/91 proper dependency')
    names.update([BASE_HELPER, base_guard.BASE_HELPER])
    names.update(['scripts/check_uniform_channel_sources.py', 'scripts/primary_clifford/source_protocol.py'])
    for tag in ['P123_UNIFORM_CHANNEL', 'P129_PACKED_FRAME', 'P143_FINAL_CHANNEL', 'P146_QUANTUM_PREFIX', 'P152_UNIFORM_PURITY', 'P164_EARLY_CLASSICAL', 'P166_SATURATION', 'P175_INPUT_KERNEL', 'P179_RECOVERY_FAILURE', 'P182_RECOVERY_TIME', 'P192_ENTROPY_CONDITIONAL']:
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
    old_owners = h.read('docs/sources/P192_ENTROPY_CONDITIONAL_PROMOTION.json')['own_import_module_map']
    foreign = {n:old_owners[n] for n in ['P183_CONDITIONAL_ISLAND']}
    need(FOREIGN == foreign, 'one exact existing proper Island import')
    imports = dict(foreign, **OWN)
    namespaces = dict(NAMESPACE)
    need(selection['namespace_replacement_order'] == manifest['namespace_replacement_order'] == NS_ORDER and set(NS_ORDER) == set(NAMESPACE), 'exact declared namespace replacement order')
    need(selection['import_module_map'] == manifest['import_module_map'] == imports, 'exact complete module maps')
    need(selection['own_import_module_map'] == manifest['own_import_module_map'] == OWN and selection['foreign_import_module_map'] == manifest['foreign_import_module_map'] == foreign, 'exact own and proper foreign import maps')
    need(selection['namespace_map'] == manifest['namespace_map'] == namespaces, 'exact full namespace maps')
    need(selection['accepted_old_raw_module_owner_map'] == manifest['accepted_old_raw_module_owner_map'] == old_owners and len(old_owners)==5, 'complete accepted five-owner closure catalog; no duplicate owners')
    reviews = selection['required_reviews']
    expected_reviews = [{'check': 'review/P191_REGULARIZED_PROOF_REVIEW_CHECK.json', 'expected_status': 'PASS_RAW_ORIGINAL_REGULARIZED_ISLAND_KL_PROOF_REVIEW', 'review_kind': 'independent_raw_proof_review_root_route_and_scope_advice_disclosed'}, {'check': 'review/P197_ENTROPY_CONDITIONAL_INTEGRATION_REVIEW_CHECK.json', 'expected_status': 'PASS_OWNED_PROOF_SOURCE_REVIEW', 'review_kind': 'independent_base_ownership_review'}]
    need(manifest['required_reviews'] == reviews == expected_reviews, 'exact independent raw and base review triples')
    need(manifest['independent_reviews'] == selection['independent_reviews'] == reviews and manifest['root_proof_reviews'] == selection['root_proof_reviews'] == [], 'both actual reviews independent; no invented root role')
    need(all(h.read(r['check'])['status'] == r['expected_status'] for r in reviews), 'actual accepted review endpoints')
    proof_review = h.read('review/P191_REGULARIZED_PROOF_REVIEW_CHECK.json')
    need(proof_review['root_mixture_crossentropy_route_advice_disclosed'] is True and proof_review['reviewer_authored_P189'] is False, 'actual independent review provenance')
    need(all(proof_review[k] is True for k in ['actual_extended_KL_finiteness_before_toReal', 'actual_conditional_Shannon_entropy_subtraction_retained', 'fixed_entropy_alphabet_not_clock_product_or_reached_set', 'literal_clock_preserving_island_kernel_emissions_and_absorbing_terminal', 'original_conditioned_classical_q0_and_quantum_qm_mismatch_bound_earned', 'predictive_matching_baseline_and_positive_log_gap_preserved', 'exact_point_infinite_loss_iff_positive_mismatch_control', 'actual_terminal_and_zero_physical_clock_losses_zero']), 'actual source and extended-KL scope coverage')
    need(proof_review['entropy_only_Markovity_or_multitime_product_claim'] is False and proof_review['asymptotic_smoothing_rate_or_fixed_eta_zero_total_loss_claim'] is False, 'finite regularized scope; no averaged/rate or Markov overclaim')
    need([r['raw_module'] for r in selection['leaves']] == list(OWN), 'exact five selected leaves')
    need(type(manifest['module_count']) is int and manifest['module_count'] == 5 and (type(manifest['curated_root_count']) is int) and (manifest['curated_root_count'] == 25), 'exact5/25 ownership')
    need(manifest['source_selection'] == SELECTION and manifest['source_selection_sha256'] == SELECTION_SHA, 'selected ownership chain')
    need(manifest['mathematical_body_changes'] is False and manifest['existing_owned_files_modified'] == [], 'exact relocation scope')
    need(manifest['canonical_validator_requires_private_exports_or_sibling_paths'] is False, 'standalone proof authority')
    need(type(selection['scope']) is dict and type(manifest['scope']) is dict
         and selection['scope'] == manifest['scope'] == SCOPE
         and all(type(selection['scope'][k]) is type(v) and type(manifest['scope'][k]) is type(v) for k, v in SCOPE.items()),
         'complete literal and typed reviewed mathematical scope')
    need(all(selection['scope'][k] is True for k in ['fixed_entropy_alphabet_N_plus_1', 'terminal_identity_not_smoothed', 'raw_proof_review_scope_comments_disclosed', 'no_time_average_or_smoothing_rate_claim']), 'literal source/clock/review/rate scope')
    base_manifest = h.read('docs/sources/P192_ENTROPY_CONDITIONAL_PROMOTION.json')
    expected_packets = base_manifest['base_proper_packets'] + [dict(
        promotion_manifest='docs/sources/P192_ENTROPY_CONDITIONAL_PROMOTION.json',
        proper_build='review/execution/P192_OWNED_BUILD_CHECK.json',
        source_selection='docs/sources/P192_ENTROPY_CONDITIONAL_SOURCE_SELECTION.json',
        module_count=5, curated_root_count=40, documentary_artifact_count=25)]
    need(selection['base_proper_packets'] == manifest['base_proper_packets'] == expected_packets,
         'all twelve accepted proper predecessors retained')
    need(selection['base_counts'] == manifest['base_counts'] == dict(modules=107, roots=607, documentary_artifacts=535)
         and selection['combined_after_proper_build'] == manifest['combined_after_proper_build'] == dict(modules=112, roots=632, documentary_artifacts=560),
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
    raw_modules = {r['raw_module']:r['source'] for r in h.read('docs/sources/P192_ENTROPY_CONDITIONAL_PROMOTION.json')['files']}
    raw_modules.update({r['raw_module']: r['source'] for r in owners})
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
    need(len(roots) == 25, 'exact25 curated new roots')
    raw_graph = h.repository_closure([r['source'] for r in owners], raw_modules)
    owned_graph = h.repository_closure([r['target'] for r in owners], {})
    need(len(raw_graph) == len(owned_graph) == 282 and len(raw_graph | owned_graph) == 291, 'independently derived actual raw and proper graphs')
    for key, count in [('raw_source_count', 282), ('owned_source_count', 282), ('raw_and_owned_union_source_count', 291)]:
        need(type(manifest[key]) is int and manifest[key] == count and type(selection[key]) is int and selection[key] == count, 'recorded actual graph sizes')
    for role, graph in [('raw', raw_graph), ('owned', owned_graph)]:
        closure = {n: h.sha(h.safe(n)) for n in graph}
        imports_graph = {n: re.findall(r'^import\s+(\S+)\s*$', h.safe(n).read_text(), re.M) for n in graph}
        need(manifest[role + '_Lean_source_closure'] == selection[role + '_Lean_source_closure'] == closure, 'exact ' + role + ' source closure')
        need(manifest[role + '_Lean_source_graph'] == selection[role + '_Lean_source_graph'] == imports_graph, 'exact ' + role + ' imports')
    need(manifest['raw_and_owned_Lean_source_closure'] == {n: h.sha(h.safe(n)) for n in raw_graph | owned_graph}, 'exact union source closure')
    need('lean/SixBirdsBH/Theory.lean' not in raw_graph | owned_graph, 'registration root absent from mathematical graphs')
    need(raw_graph <= set(selection['frozen_evidence']), 'selected actual raw dependency closure')
    checkpoint_axes = h.read('review/exploration/P189_REGULARIZED_CHECKPOINT_v01.json')['queried_roots']
    review_axes = h.read('review/P191_REGULARIZED_PROOF_REVIEW_CHECK.json')['queried_roots']
    need(selection['raw_checkpoint_queried_roots'] == manifest['raw_checkpoint_queried_roots'] == checkpoint_axes, 'original checkpoint axiom arrays retained')
    need(selection['raw_proof_review_queried_roots'] == manifest['raw_proof_review_queried_roots'] == review_axes, 'original proof-review axiom arrays retained')
    need(set(checkpoint_axes) == set(review_axes) and all(set(checkpoint_axes[n]) == set(review_axes[n]) for n in checkpoint_axes), 'independent proof review agrees by actual axiom sets')
    if not (ROOT / BUILD).is_file():
        need(sources_only, 'new proper regularized KL gate pending')
        return dict(status='REGULARIZED_ISLAND_PROPER_BUILD_PENDING', sources=len(names), base_modules=107, base_roots=607, new_proper_verified=False, full_goal_complete=False)
    report = h.read(BUILD)
    need(report['status'] == 'PASS' and report['exception'] is None and (report['source_edits_during_build'] is False), 'actual stable proper regularized KL gate')
    need(type(report['module_count']) is int and report['module_count'] == 5 and (type(report['queried_root_count']) is int) and (report['queried_root_count'] == 25), 'proper5/25 counts')
    need(report['promotion_manifest'] == PROMOTION and report['promotion_manifest_sha256'] == h.sha(h.safe(PROMOTION)), 'proper ownership binding')
    need(report['staging_script_sha256'] == manifest['staging_script_sha256'] == h.sha(h.safe(manifest['staging_script'])), 'proper controller identity')
    need(report['historical_registration_bindings'] == history, 'proper historical archive coverage')
    h.verify(report['historical_registration_bindings'])
    need(all(n != 'lean/SixBirdsBH/Theory.lean' and not n.startswith(('review/execution/P161', 'review/execution/P162', 'review/execution/P170', 'review/P178', 'review/execution/P186', 'review/P188')) for n in report['frozen_source_bindings']), 'proper freeze excludes live registration')
    h.verify(report['frozen_source_bindings'])
    required = dict(selection['frozen_evidence'])
    required.update(manifest['raw_and_owned_Lean_source_closure'])
    need(manifest['staging_script'] == 'review/execution/P201_STAGE.py' and manifest['process_monitor'] == 'review/execution/P71_STAGE.py', 'exact proper controller and observer roles')
    required.update({SELECTION: SELECTION_SHA, PROMOTION: h.sha(h.safe(PROMOTION)),
                     manifest['staging_script']: manifest['staging_script_sha256'],
                     manifest['process_monitor']: manifest['process_monitor_sha256']})
    need(all(report['frozen_source_bindings'].get(n) == digest for n, digest in required.items()), 'complete actual proper evidence freeze')
    names.update(report['frozen_source_bindings'])
    need(raw_graph | owned_graph <= set(report['frozen_source_bindings']), 'proper actual import closure')
    roles = {'review/execution/P201_STAGE_v01_snapshot.py': manifest['staging_script'], 'review/execution/P201_SELECTION_v01_snapshot.json': SELECTION, 'review/execution/P201_PROMOTION_v01_snapshot.json': PROMOTION}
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
    need(seen == set(wanted) and artifacts == 25, 'proper5/25/25 complete')
    names.add(BUILD)
    return dict(status='PASS_OWNED_REGULARIZED_ISLAND_SOURCES', sources=len(names), new_modules=5, new_roots=25, new_documentary_artifacts=25, combined_modules=112, combined_roots=632, new_proper_verified=True, scientific_reconstruction_performed=False, full_goal_complete=False)
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.sources_only), sort_keys=True))
