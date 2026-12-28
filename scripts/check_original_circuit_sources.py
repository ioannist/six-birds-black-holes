#!/usr/bin/env python3
"""Independent P98 original-cut/entropy source and proper-build validator.
The frozen P97 canonical validator checks the base ten owners. No staging/raw
review code is executed; raw/private exports and mutable caches are never read.
"""
import argparse
import json
import re
from pathlib import Path
import check_circuit_sources as base

ROOT = Path(__file__).resolve().parents[1]
BASE_VALIDATOR_SHA = '34ec61248025f101c9c401e928a6b9e66464ac5e08f016d944d24e4241935532'
SELECTION = 'docs/sources/P98_ORIGINAL_CIRCUIT_RETURN_SOURCE_SELECTION.json'
SELECTION_SHA = '04f18058d54c8a0c9c920a12278d824efd006c8d2757ec1e0c10ba60455b2684'
PROMOTION = 'docs/sources/P98_ORIGINAL_CIRCUIT_RETURN_PROMOTION.json'
PROMOTION_SHA = '3bfdd6e0f3f7c5aa0ea4bf73854287f7f2a6f46746b57023ab1b4e8edcc02321'
STAGE = 'review/execution/P98_STAGE.py'
STAGE_SHA = 'af350f7a495077121f6731a3658f12f3bbd748b7cd875d56d218e8f400d25dbd'
BUILD = 'review/execution/P98_OWNED_BUILD_CHECK.json'
PAIRS = (
    ('P96_CUT_DIAGRAM', 'SixBirdsBH.Evaporation.OriginalCircuitReturn.Cut', 5),
    ('P96_ENTROPY_RETURN', 'SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy', 8),
)
OWN_IMPORTS = {raw: owned for raw, owned, _ in PAIRS}
IMPORTS = dict(base.IMPORTS, **OWN_IMPORTS)
NAMESPACES = dict(base.NAMESPACES, **{
    'SixBirdsBH.Exploration.OriginalCircuitReturn': 'SixBirdsBH.Evaporation.OriginalCircuitReturn',
})
need = base.need


def relocate(text):
    for old, new in NAMESPACES.items():
        text = text.replace(old, new)
    return text


def adapted(source):
    return '\n'.join('import ' + IMPORTS.get(line[7:], line[7:]) if line.startswith('import ')
                     else relocate(line) for line in source.splitlines()) + '\n'


def verify_sources(require_build=True):
    e = base.Evidence()
    e.checked('scripts/check_circuit_sources.py', BASE_VALIDATOR_SHA)
    base_report = base.verify_sources()  # The base proper10/68/50 is always required.
    e.bindings.update(base_report['source_sha256'])
    selection = e.json(SELECTION, SELECTION_SHA)
    promotion = e.json(PROMOTION, PROMOTION_SHA)
    e.checked(STAGE, STAGE_SHA)  # Hash evidence only; never import/execute staging.
    need(selection['schema'] == 'p98-original-circuit-return-source-selection-v1' and
         selection['status'] == 'FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED' and
         selection['module_count'] == 2 and selection['curated_root_count'] == 13,
         'exact frozen two-source selection')
    need(promotion['schema'] == 'p98-original-circuit-return-ownership-v1' and promotion['status'] == 'STAGED' and
         promotion['module_count'] == 2 and promotion['curated_root_count'] == 13, 'two actual staged owners')
    need(selection['own_import_map'] == promotion['own_import_module_map'] == OWN_IMPORTS and
         selection['foreign_import_map'] == promotion['foreign_import_module_map'] == base.IMPORTS and
         promotion['import_module_map'] == IMPORTS and selection['namespace_map'] == promotion['namespace_map'] == NAMESPACES,
         'independently declared exact own/foreign imports and namespaces')
    need(promotion['source_selection'] == SELECTION and promotion['source_selection_sha256'] == SELECTION_SHA and
         promotion['staging_script'] == STAGE and promotion['staging_script_sha256'] == STAGE_SHA,
         'exact selection and staging source pins')
    for doc in [selection, promotion]:
        need(doc['mathematical_body_changes'] is False and doc['existing_owned_files_modified'] == [] and
             doc['canonical_validator_requires_private_exports_or_sibling_paths'] is False and
             all(doc[k] is False for k in ['original_rows_promoted', 'full_checkpoint_complete', 'full_goal_complete']),
             'exact new-owner scope without row/full-goal claims')
    need(promotion['frozen_evidence'] == selection['frozen_evidence'] and
         promotion['proper_dependency_authority'] == selection['proper_dependency_authority'],
         'complete frozen evidence and base proper authority protocol')
    for mapping in [selection['frozen_evidence'], selection['proper_dependency_authority']]:
        for path, digest in mapping.items():
            e.checked(path, digest)
    e.checked(promotion['process_monitor'], promotion['process_monitor_sha256'])
    review = selection['independent_final_review']
    need(review['review_helper_executed_by_canonical_validator'] is False,
         'raw review helper may not be executed canonically')
    e.checked(review['review'], review['review_sha256'])
    accepted = e.json(review['check'], review['check_sha256'])
    need(accepted['status'] == 'PASS_RAW_KERNEL_AND_INTERFACE' and accepted['leaf_count'] == 2 and
         accepted['queried_root_count'] == 13 and accepted['named_original_S_entropy_return_paid'] is True and
         accepted['arbitrary_correlated_cut_return_paid'] is True and
         accepted['desired_cut_source_or_entropy_condition_assumed'] is False, 'actual independent P99 scope return')
    need(len(selection['leaves']) == len(promotion['files']) == 2, 'all two selected leaves')
    seen = set(base.IMPORTS)
    root_map, raw_roots, owned_roots = [], {}, {}
    for (raw_module, owned_module, count), selected, row in zip(PAIRS, selection['leaves'], promotion['files'], strict=True):
        source = 'review/exploration/' + raw_module + '.lean'
        target = 'lean/' + owned_module.replace('.', '/') + '.lean'
        need(selected['raw_module'] == row['raw_module'] == raw_module and selected['owned_module'] == row['owned_module'] == owned_module and
             selected['source'] == row['source'] == source and row['target'] == target, 'literal declared ownership pair')
        src = e.checked(source, selected['source_sha256'])
        dst = e.checked(target, row['target_sha256'])
        need(row['source_sha256'] == selected['source_sha256'] and dst.read_text() == adapted(src.read_text()) and
             row['mathematical_body_changes'] is False, 'import/namespace relocation only')
        need(not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b', src.read_text(), re.M), 'unpaid source proof')
        rawdeps = [m for m in base.imports(src.read_text()) if m in IMPORTS]
        need(all(m in seen for m in rawdeps) and row['raw_dependencies'] == rawdeps and
             row['owned_dependencies'] == [IMPORTS[m] for m in rawdeps], 'topological exact raw and owned dependencies')
        seen.add(raw_module)
        need(selected['receipt'] == row['source_receipt'] and selected['receipt_sha256'] == row['source_receipt_sha256'],
             'selected raw receipt binding')
        r = e.json(selected['receipt'], selected['receipt_sha256'])
        need(r['status'] == 'PASS' and type(r['terminal_exit_code']) is int and r['terminal_exit_code'] == 0 and
             r['sources_stable'] is True and selected['actual_controller_exit'] == selected['actual_lean_child_exit'] == 0,
             'observed actual raw terminal required')
        need(r['source'] == source and r['source_sha256'] == selected['source_sha256'], 'raw source receipt identity')
        need(row['raw_snapshot'] == selected['snapshot'] == r['snapshot'] and
             row['raw_snapshot_sha256'] == selected['snapshot_sha256'] == r['snapshot_sha256'], 'raw snapshot identity')
        need(e.checked(r['snapshot'], r['snapshot_sha256']).read_bytes() == src.read_bytes(), 'compiled snapshot equals current raw source')
        need(row['raw_log'] == selected['log'] == r['log'] and row['raw_log_sha256'] == selected['log_sha256'] == r['log_sha256'],
             'actual raw log identity')
        actual = base.actual_roots(e.checked(r['log'], r['log_sha256']).read_text())
        need(actual == r['queried_roots'] == selected['queried_roots'] == row['raw_queried_roots'] and
             set(actual) == set(r['expected_roots']) and len(actual) == count, 'complete actual raw root set')
        base.resolve_queries(src.read_text(), actual)
        need(row['recorded_source_bindings'] == selected['source_bindings'] == r['source_bindings'], 'complete raw source pins')
        for path, digest in r['source_bindings'].items():
            e.checked(path, digest)
        need(row['raw_controller'] == selected['controller'] and
             row['raw_controller_sha256'] == selected['controller_sha256'] == r['controller_sha256'], 'observed raw controller source')
        e.checked(row['raw_controller'], row['raw_controller_sha256'])
        e.checked(selected['controller_log'], selected['controller_log_sha256'])
        # Raw exports and direct dependency exports are only historical data.
        need(row['raw_export_sha256'] == selected['raw_export_sha256'] == r['export_sha256'] and
             base.SHA_RE.fullmatch(row['raw_export_sha256']) is not None, 'historical raw export digest')
        for dependency in selected['direct_dependencies']:
            if 'source' in dependency:
                descriptor = dependency['source']
                e.checked(descriptor['path'], descriptor['sha256'])
        relocated = {relocate(name): axes for name, axes in actual.items()}
        need(row['owned_queried_roots'] == relocated, 'exact owned root names and axioms')
        base.resolve_queries(dst.read_text(), relocated)
        need(not set(actual) & set(raw_roots), 'distinct selected roots')
        raw_roots.update(actual)
        owned_roots[target] = relocated
        root_map += [{'raw': name, 'owned': relocate(name), 'raw_source': source, 'owned_source': target} for name in actual]
    need(len(raw_roots) == 13 and raw_roots == accepted['queried_roots'] and promotion['root_relocations'] == root_map,
         'all thirteen independently accepted root relocations')
    raw_local, external = base.source_closure(e, list(IMPORTS))
    owned_local, owned_external = base.source_closure(e, list(IMPORTS.values()))
    need(len(raw_local) == len(owned_local) == 168 and external == owned_external,
         'actual full twelve-owner source closures')
    expected_owned = {}
    for module, data in raw_local.items():
        owned = IMPORTS.get(module, module)
        name = 'lean/' + owned.replace('.', '/') + '.lean' if module in IMPORTS else data['source']
        expected_owned[owned] = {'source': name, 'sha256': e.bindings[name]}
    need(owned_local == expected_owned and 'SixBirdsBH' not in raw_local and 'SixBirdsBH' not in owned_local,
         'actual import graph is precisely the relocation, with no umbrella dependency')
    b = None
    if require_build:
        b = e.json(BUILD)
        need(b['schema'] == 'p98-proper-owned-original-circuit-return-build-v1' and b['status'] == 'PASS' and
             b['module_count'] == 2 and b['queried_root_count'] == 13 and b['exception'] is None and
             b['source_edits_during_build'] is False and len(b['modules']) == 2 and
             all(b[k] is False for k in ['original_rows_promoted', 'full_checkpoint_complete', 'full_goal_complete']),
             'complete observed proper two-target return without row promotion')
        need(b['promotion_manifest'] == PROMOTION and b['promotion_manifest_sha256'] == PROMOTION_SHA and
             b['staging_script_sha256'] == STAGE_SHA, 'proper report uses exact current promotion/controller')
        expected_pins = dict(selection['frozen_evidence'])
        expected_pins.update(selection['proper_dependency_authority'])
        expected_pins.update({r['target']: r['target_sha256'] for r in promotion['files']})
        expected_pins.update({PROMOTION: PROMOTION_SHA, SELECTION: SELECTION_SHA, STAGE: STAGE_SHA})
        need(b['frozen_source_bindings'] == expected_pins, 'exact complete proper before/after source protocol')
        for path, digest in b['frozen_source_bindings'].items():
            e.checked(path, digest)
        expected_snapshots = {'review/execution/P98_STAGE_v01_snapshot.py': STAGE_SHA,
            'review/execution/P98_SELECTION_v01_snapshot.json': SELECTION_SHA,
            'review/execution/P98_PROMOTION_v01_snapshot.json': PROMOTION_SHA}
        need(b['before_run_snapshots'] == expected_snapshots, 'actual immutable before-run controller/config snapshots')
        for path, digest in expected_snapshots.items():
            e.checked(path, digest)
        total = artifacts = 0
        for (_, module, _), row, promoted in zip(PAIRS, b['modules'], promotion['files'], strict=True):
            target = promoted['target']
            need(row['module'] == module and row['source'] == target and type(row['exit_code']) is int and row['exit_code'] == 0 and
                 row['command'] == ['lake', 'build', '+' + module] and row['monitor_exception'] is None,
                 'actual successful qualified proper terminal, no abandoned monitor')
            need(row['source_sha256'] == promoted['target_sha256'] and row['snapshot_sha256'] == promoted['target_sha256'],
                 'proper source/snapshot body binding')
            need(e.checked(row['snapshot'], row['snapshot_sha256']).read_bytes() == e.checked(target, row['source_sha256']).read_bytes(),
                 'actual proper before-run source snapshot')
            need(type(row['maximum_descendant_compilers_observed']) is int and 0 <= row['maximum_descendant_compilers_observed'] <= 1 and
                 type(row['maximum_repo_compilers_observed']) is int and 0 <= row['maximum_repo_compilers_observed'] <= 2,
                 'observed coordinated compiler bounds')
            need(row['environment_overrides'] == {'LEAN_NUM_THREADS': '1'} and row['compiler_samples'] and
                 all(s['LEAN_NUM_THREADS'] in {'1', 'process exited before environment sample'} for s in row['compiler_samples']),
                 'observed single-thread proper compiler')
            observed = base.actual_roots(e.checked(row['log'], row['log_sha256']).read_text())
            want = owned_roots[target]
            need(row['queried_roots'] == want and set(want) <= set(observed) and all(observed[n] == axes for n, axes in want.items()),
                 'proper actual curated root coverage')
            total += len(want)
            tail = module.replace('.', '/')
            expected_artifacts = {f'lean/.lake/build/lib/lean/{tail}{suffix}' for suffix in ['.olean', '.ilean', '.trace']}
            expected_artifacts |= {f'lean/.lake/build/ir/{tail}{suffix}' for suffix in ['.c', '.setup.json']}
            need(set(row['lake_artifacts']) == expected_artifacts and
                 all(type(h) is str and base.SHA_RE.fullmatch(h) is not None for h in row['lake_artifacts'].values()),
                 'five documented proper artifact kinds per new module')
            artifacts += len(row['lake_artifacts'])  # Never open mutable artifacts.
        need(total == 13 and artifacts == 10, 'complete new proper13/10 return')
    return {'schema': 'p103-independent-original-circuit-source-validation-v1',
        'status': 'PASS' if require_build else 'PASS_SOURCES_ONLY',
        'new_proper_build_required': require_build, 'new_proper_build_verified': b is not None,
        'base_proper_build_verified': base_report['proper_build_verified'],
        'new_module_count': 2, 'new_curated_root_count': 13, 'new_documented_artifact_count': 10 if b else 0,
        'combined_module_count': 12, 'combined_curated_root_count': 81,
        'combined_documented_artifact_count': 60 if b else 50,
        'actual_raw_module_closure_count': len(raw_local), 'actual_owned_module_closure_count': len(owned_local),
        'source_sha256': dict(sorted(e.bindings.items())), 'private_exports_or_mutable_cache_read': False,
        'staging_or_raw_review_code_executed': False, 'compiler_invocations': 0,
        'named_original_S_entropy_return_paid': True, 'original_rows_promoted': False,
        'uniform_all_size_Clifford_sampling_paid': False, 'full_checkpoint_complete': False, 'full_goal_complete': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true', help='leave new proper build unaccepted; base proper evidence remains mandatory')
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    report = verify_sources(require_build=not args.sources_only)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(report['status'] + ': original cut/entropy sources2/13; base10/68 verified; ' +
              ('combined proper12/81/60' if report['new_proper_build_verified'] else 'new proper build pending'))


if __name__ == '__main__':
    main()
