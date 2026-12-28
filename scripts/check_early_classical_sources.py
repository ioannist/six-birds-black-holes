"""Validate fifteen owned original early-classical recovery proofs and their proper base.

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
BASE_HELPER = 'scripts/check_uniform_purity_sources.py'
BASE_HELPER_SHA = '90dae10a9d82adbfa5270ea628ae74400bc54e375d22f00a74a5ca9ca90b57d4'
SELECTION = 'docs/sources/P164_EARLY_CLASSICAL_SOURCE_SELECTION.json'
SELECTION_SHA = '3b55bd565e7f0a2e19cdb5ba9a403c3f20f1a832613216c8992deeeaaf12743d'
PROMOTION = 'docs/sources/P164_EARLY_CLASSICAL_PROMOTION.json'
BUILD = 'review/execution/P164_OWNED_BUILD_CHECK.json'
NAMESPACE = {'SixBirdsBH.Research.EarlyClassical': 'SixBirdsBH.Limits.EarlyClassical', 'SixBirdsBH.Research.FinalChannelSource': 'SixBirdsBH.Evaporation.FinalChannelSource', 'SixBirdsBH.Research.OriginalSaturation': 'SixBirdsBH.Prediction.OriginalSaturation', 'SixBirdsBH.Research.UniformPurity': 'SixBirdsBH.Limits.UniformPurity'}
OWN = {'P153_CLASSICAL_COMMUTING': 'SixBirdsBH.Limits.EarlyClassical.Commuting', 'P153_CLASSICAL_PAIR': 'SixBirdsBH.Limits.EarlyClassical.Pair', 'P153_CLASSICAL_ACTION': 'SixBirdsBH.Limits.EarlyClassical.Action', 'P153_CLASSICAL_COUNTS': 'SixBirdsBH.Limits.EarlyClassical.Counts', 'P153_CLASSICAL_SOURCE': 'SixBirdsBH.Limits.EarlyClassical.Source', 'P153_CLASSICAL_CUT': 'SixBirdsBH.Limits.EarlyClassical.Cut', 'P153_CLASSICAL_INCIDENCE': 'SixBirdsBH.Limits.EarlyClassical.Incidence', 'P153_CLASSICAL_TIME': 'SixBirdsBH.Prediction.OriginalSaturation', 'P153_CLASSICAL_SECOND': 'SixBirdsBH.Limits.EarlyClassical.Second', 'P153_CLASSICAL_WITNESS': 'SixBirdsBH.Limits.EarlyClassical.Witness', 'P153_CLASSICAL_SCALAR': 'SixBirdsBH.Limits.EarlyClassical.Scalar', 'P153_CLASSICAL_CALIBRATION': 'SixBirdsBH.Limits.EarlyClassical.Calibration', 'P153_CLASSICAL_FINAL': 'SixBirdsBH.Limits.EarlyClassical.Final', 'P153_CLASSICAL_RETURN': 'SixBirdsBH.Limits.EarlyClassical.Return', 'P153_CLASSICAL_LIMIT': 'SixBirdsBH.Limits.EarlyClassical.Limit'}
FOREIGN = {'P136_FINAL_CHANNEL': 'SixBirdsBH.Evaporation.FinalChannelSource.Channels', 'P136_FINAL_ENTROPY': 'SixBirdsBH.Evaporation.FinalChannelSource.Entropy', 'P136_FINAL_LAW': 'SixBirdsBH.Evaporation.FinalChannelSource.Law', 'P136_FINAL_SCHEDULE': 'SixBirdsBH.Evaporation.FinalChannelSource.Schedule', 'P136_FINAL_SOURCE': 'SixBirdsBH.Evaporation.FinalChannelSource.Retained', 'P140_PURITY_CODEC': 'SixBirdsBH.Limits.UniformPurity.Codec', 'P140_PURITY_COEFFICIENT': 'SixBirdsBH.Limits.UniformPurity.Coefficient', 'P140_PURITY_CUT': 'SixBirdsBH.Limits.UniformPurity.Cut', 'P140_PURITY_EVENT': 'SixBirdsBH.Limits.UniformPurity.Event', 'P140_PURITY_GEOMETRIC': 'SixBirdsBH.Limits.UniformPurity.Geometric', 'P140_PURITY_MOMENT': 'SixBirdsBH.Limits.UniformPurity.Moment', 'P140_PURITY_OBSERVABLE': 'SixBirdsBH.Limits.UniformPurity.Observable', 'P140_PURITY_ORIGINAL': 'SixBirdsBH.Limits.UniformPurity.Original', 'P140_PURITY_PARSEVAL': 'SixBirdsBH.Limits.UniformPurity.Parseval', 'P140_PURITY_PRIMARY': 'SixBirdsBH.Limits.UniformPurity.Primary', 'P140_PURITY_PROFILE': 'SixBirdsBH.Limits.UniformPurity.Profile', 'P140_PURITY_RADIATION': 'SixBirdsBH.Limits.UniformPurity.Radiation', 'P140_PURITY_SCALAR': 'SixBirdsBH.Limits.UniformPurity.Scalar', 'P140_PURITY_TRANSITIVE': 'SixBirdsBH.Limits.UniformPurity.Transitive'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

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

def raw_fields(h, raw, row, leaf, names):
    need(raw['schema'] == 'p153-early-classical-focused-kernel-check-v1', 'literal early-classical raw receipt schema')
    need(raw['status'] == 'PASS' and type(raw['terminal_exit_code']) is int and raw['terminal_exit_code'] == 0 and raw['bindings_stable'] is True, 'actual stable raw terminal')
    need(row['receipt_kind'] == leaf['receipt_kind'] == 'P153_FOCUSED_SCALAR_SOURCE_HASH', 'explicit focused receipt kind')
    module = row['raw_module']
    source = 'review/exploration/' + module + '.lean'
    snapshot = 'review/exploration/' + module + '_' + leaf['version'] + '.lean'
    controller = 'review/exploration/P153_CLASSICAL_BUILD.py'
    bindings = raw['source_bindings']
    need(raw['source'] == source == row['source'] and raw['snapshot'] == snapshot, 'exact raw source and snapshot roles')
    need(type(raw['source_sha256']) is str and raw['source_sha256'] == raw['snapshot_sha256'] == bindings[source] == leaf['source_sha256'], 'scalar raw source hash and actual closure')
    need('-j1' in ' '.join(raw['command']) and 'LEAN_NUM_THREADS=1' in ' '.join(raw['command']), 'actual raw single-thread invocation; no invented process samples')
    need(row['raw_controller_snapshot'] is None and row['raw_controller_snapshot_sha256'] is None, 'no invented raw controller snapshot')
    roles = [(snapshot, 'raw_snapshot', raw['snapshot_sha256']), (controller, 'raw_controller_source', bindings[controller]), (raw['log'], 'raw_log', raw['log_sha256'])]
    for path, role, digest in roles:
        need(path == row[role] and digest == row[role + '_sha256'], 'explicit raw documentary role')
        h.verify({path: digest})
        names.add(path)
    need(h.safe(snapshot).read_bytes() == h.safe(source).read_bytes(), 'actual raw source and snapshot equality')
    return bindings, raw['expected_roots']

def historical_registration(h, selection, manifest, names):
    history = selection['historical_registration_evidence']
    need(history == manifest['historical_registration_evidence'], 'same explicit historical registration evidence')
    need(selection['historical_registration_current_path_not_required'] is True and manifest['historical_registration_current_path_not_required'] is True, 'registration is archive-only')
    index = 'review/execution/P164_REGISTRATION_BEFORE.json'
    archive = 'review/execution/P164_REGISTRATION_BEFORE/Theory.lean'
    need(set(history) == {index, archive}, 'exact registration archive roles')
    h.verify(history)
    record = h.read(index)
    need(record['schema'] == 'p164-historical-registration-archive-v1' and record['original_path'] == 'lean/SixBirdsBH/Theory.lean' and record['archive'] == archive, 'actual historical registration identity')
    need(record['sha256'] == history[archive] and record['P161_P162_registration_maps_consumed'] is False, 'archive bytes bound; no execution maps as theorem premises')
    names.update(history)
    return history

def check(sources_only=False):
    base_guard = bootstrap()
    base_status = base_guard.check(False)
    need(base_status['combined_modules'] == 57 and base_status['combined_roots'] == 318, 'actual proper uniform-purity base')
    h = base_guard.bootstrap().bootstrap().bootstrap().bootstrap().bootstrap()
    names, base_complete = h.proper_sources(True)
    need(base_complete, 'mandatory actual17/91 proper dependency')
    names.update([BASE_HELPER, base_guard.BASE_HELPER])
    names.update(['scripts/check_uniform_channel_sources.py', 'scripts/primary_clifford/source_protocol.py'])
    for tag in ['P123_UNIFORM_CHANNEL', 'P129_PACKED_FRAME', 'P143_FINAL_CHANNEL', 'P146_QUANTUM_PREFIX', 'P152_UNIFORM_PURITY']:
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
    need(h.sha(h.safe(SELECTION)) == SELECTION_SHA, 'exact independently reviewed early-classical selection')
    selection, manifest = (h.read(SELECTION), h.read(PROMOTION))
    foreign = {r['raw_module']: r['owned_module'] for r in h.read('docs/sources/P143_FINAL_CHANNEL_PROMOTION.json')['files'] + h.read('docs/sources/P152_UNIFORM_PURITY_PROMOTION.json')['files'] if r['raw_module'].startswith(('P136_', 'P140_'))}
    need(foreign == FOREIGN, 'exact nineteen proper foreign aliases')
    imports = dict(foreign, **OWN)
    namespaces = dict(NAMESPACE)
    need(selection['import_module_map'] == manifest['import_module_map'] == imports, 'exact complete module maps')
    need(selection['own_import_module_map'] == manifest['own_import_module_map'] == OWN and selection['foreign_import_module_map'] == manifest['foreign_import_module_map'] == foreign, 'exact own and proper foreign import maps')
    need(selection['namespace_map'] == manifest['namespace_map'] == namespaces, 'exact full namespace maps')
    need([r['raw_module'] for r in selection['leaves']] == list(OWN), 'exact fifteen selected leaves')
    need(type(manifest['module_count']) is int and manifest['module_count'] == 15 and (type(manifest['curated_root_count']) is int) and (manifest['curated_root_count'] == 88), 'exact15/88 ownership')
    need(manifest['source_selection'] == SELECTION and manifest['source_selection_sha256'] == SELECTION_SHA, 'selected ownership chain')
    need(manifest['mathematical_body_changes'] is False and manifest['existing_owned_files_modified'] == [], 'exact relocation scope')
    need(manifest['canonical_validator_requires_private_exports_or_sibling_paths'] is False, 'standalone proof authority')
    h.verify(selection['frozen_evidence'])
    h.verify(manifest['frozen_evidence'])
    need(selection['frozen_evidence'] == manifest['frozen_evidence'], 'complete selected evidence retained')
    need(all(n != 'lean/SixBirdsBH/Theory.lean' and not n.startswith(('review/execution/P161', 'review/execution/P162')) for n in selection['frozen_evidence']), 'no live registration in mathematical freeze')
    history = historical_registration(h, selection, manifest, names)
    names.update(selection['frozen_evidence'])
    names.update([SELECTION, PROMOTION, BASE_HELPER])
    owners = manifest['files']
    need(len(owners) == 15 and [r['raw_module'] for r in owners] == list(OWN), 'exact fifteen ordered owners')
    selected = {r['raw_module']: r for r in selection['leaves']}
    raw_modules = {r['raw_module']: r['source'] for r in h.read('docs/sources/P143_FINAL_CHANNEL_PROMOTION.json')['files'] + h.read('docs/sources/P152_UNIFORM_PURITY_PROMOTION.json')['files'] + owners}
    roots = {}
    for row in owners:
        leaf = selected[row['raw_module']]
        need(row['owned_module'] == OWN[row['raw_module']] and row['target'] == 'lean/' + row['owned_module'].replace('.', '/') + '.lean', 'literal module/source identity')
        need((row['source'], row['source_sha256'], row['source_receipt'], row['source_receipt_sha256']) == (leaf['source'], leaf['source_sha256'], leaf['receipt'], leaf['receipt_sha256']), 'selected raw receipt identity')
        h.verify({row['source']: row['source_sha256'], row['target']: row['target_sha256'], leaf['receipt']: leaf['receipt_sha256']})
        need(h.safe(row['target']).read_text() == h.relocated_lean(row['source'], manifest), 'namespace/import-only body')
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
            for before, after in namespaces.items():
                name = name.replace(before, after)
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
    need(len(roots) == 88, 'exact88 curated new roots')
    raw_graph = h.repository_closure([r['source'] for r in owners], raw_modules)
    owned_graph = h.repository_closure([r['target'] for r in owners], {})
    need(len(raw_graph) == len(owned_graph) == 270, 'actual source dependency graph')
    need(manifest['raw_and_owned_Lean_source_closure'] == {n: h.sha(h.safe(n)) for n in raw_graph | owned_graph}, 'exact recorded raw and proper source closure')
    need('lean/SixBirdsBH/Theory.lean' not in raw_graph | owned_graph, 'registration root absent from actual mathematical graphs')
    need(raw_graph <= set(selection['frozen_evidence']), 'selected actual raw dependency closure')
    if not (ROOT / BUILD).is_file():
        need(sources_only, 'new proper early-classical gate pending')
        return dict(status='EARLY_CLASSICAL_PROPER_BUILD_PENDING', sources=len(names), base_modules=57, base_roots=318, new_proper_verified=False, full_goal_complete=False)
    report = h.read(BUILD)
    need(report['status'] == 'PASS' and report['exception'] is None and (report['source_edits_during_build'] is False), 'actual stable proper early-classical gate')
    need(type(report['module_count']) is int and report['module_count'] == 15 and (type(report['queried_root_count']) is int) and (report['queried_root_count'] == 88), 'proper15/88 counts')
    need(report['promotion_manifest'] == PROMOTION and report['promotion_manifest_sha256'] == h.sha(h.safe(PROMOTION)), 'proper ownership binding')
    need(report['staging_script_sha256'] == manifest['staging_script_sha256'] == h.sha(h.safe(manifest['staging_script'])), 'proper controller identity')
    need(report['historical_registration_bindings'] == history, 'proper historical archive coverage')
    h.verify(report['historical_registration_bindings'])
    need(all(n != 'lean/SixBirdsBH/Theory.lean' and not n.startswith(('review/execution/P161', 'review/execution/P162')) for n in report['frozen_source_bindings']), 'proper freeze excludes live registration')
    h.verify(report['frozen_source_bindings'])
    required = dict(selection['frozen_evidence'])
    required.update(manifest['raw_and_owned_Lean_source_closure'])
    need(manifest['staging_script'] == 'review/execution/P164_STAGE.py' and manifest['process_monitor'] == 'review/execution/P71_STAGE.py', 'exact proper controller and observer roles')
    required.update({SELECTION: SELECTION_SHA, PROMOTION: h.sha(h.safe(PROMOTION)),
                     manifest['staging_script']: manifest['staging_script_sha256'],
                     manifest['process_monitor']: manifest['process_monitor_sha256']})
    need(all(report['frozen_source_bindings'].get(n) == digest for n, digest in required.items()), 'complete actual proper evidence freeze')
    names.update(report['frozen_source_bindings'])
    need(raw_graph | owned_graph <= set(report['frozen_source_bindings']), 'proper actual import closure')
    roles = {'review/execution/P164_STAGE_v01_snapshot.py': manifest['staging_script'], 'review/execution/P164_SELECTION_v01_snapshot.json': SELECTION, 'review/execution/P164_PROMOTION_v01_snapshot.json': PROMOTION}
    need(set(report['before_run_snapshots']) == set(roles), 'exact before-run evidence roles')
    h.verify(report['before_run_snapshots'])
    names.update(report['before_run_snapshots'])
    need(all((h.safe(a).read_bytes() == h.safe(b).read_bytes() for a, b in roles.items())), 'before-run source equality')
    need(len(report['modules']) == 15, 'every proper new leaf')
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
    need(seen == set(wanted) and artifacts == 75, 'proper15/88/75 complete')
    names.add(BUILD)
    return dict(status='PASS_OWNED_EARLY_CLASSICAL_SOURCES', sources=len(names), new_modules=15, new_roots=88, new_documentary_artifacts=75, combined_modules=72, combined_roots=406, new_proper_verified=True, scientific_reconstruction_performed=False, full_goal_complete=False)
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.sources_only), sort_keys=True))
