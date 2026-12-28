"""Validate the six owned packed-frame proofs and their proper base.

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
BASE_HELPER = 'scripts/check_uniform_channel_sources.py'
BASE_HELPER_SHA = '659168bea5e726c5b4dd4bdd1e3aa644bccff1b9ac513a1bafc3f559a69bcb7b'
SELECTION = 'docs/sources/P129_PACKED_FRAME_SOURCE_SELECTION.json'
SELECTION_SHA = 'f0d152f306993a97bb10f7ace80ca11a4263b39ecc39453e8637a2769a6ade65'
PROMOTION = 'docs/sources/P129_PACKED_FRAME_PROMOTION.json'
BUILD = 'review/execution/P129_OWNED_BUILD_CHECK.json'
NAMESPACE = {'SixBirdsBH.Research.PackedNormalizerFrames': 'SixBirdsBH.Evaporation.PackedNormalizerFrames'}
OWN = {'P125_PACKED_CODEC': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.Codec', 'P125_PACKED_ORDER': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.Order', 'P125_PACKED_POPCOUNT': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.Popcount', 'P125_PACKED_VALIDITY': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.Validity', 'P125_PACKED_WORD': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.Word', 'P125_PACKED_CHANNEL_RETURN': 'SixBirdsBH.Evaporation.PackedNormalizerFrames.ChannelReturn'}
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

def check(sources_only=False):
    base_guard = bootstrap()
    base_status = base_guard.check(False)
    need(base_status['combined_modules'] == 21 and base_status['combined_roots'] == 116, 'actual proper uniform-channel base')
    h = base_guard.bootstrap()
    names, base_complete = h.proper_sources(True)
    need(base_complete, 'mandatory actual17/91 proper dependency')
    names.update([BASE_HELPER, base_guard.BASE_HELPER])
    need(h.sha(h.safe(SELECTION)) == SELECTION_SHA, 'exact independently reviewed packed-frame selection')
    selection, manifest = (h.read(SELECTION), h.read(PROMOTION))
    base = h.read('docs/sources/P123_UNIFORM_CHANNEL_PROMOTION.json')
    imports = dict(base['import_module_map'], **OWN)
    namespaces = dict(base['namespace_map'], **NAMESPACE)
    need(selection['import_module_map'] == manifest['import_module_map'] == imports, 'exact complete module maps')
    need(selection['namespace_map'] == manifest['namespace_map'] == namespaces, 'exact full namespace maps')
    need([r['raw_module'] for r in selection['leaves']] == list(OWN), 'exact six selected leaves')
    need(type(manifest['module_count']) is int and manifest['module_count'] == 6 and (type(manifest['curated_root_count']) is int) and (manifest['curated_root_count'] == 38), 'exact6/38 ownership')
    need(manifest['source_selection'] == SELECTION and manifest['source_selection_sha256'] == SELECTION_SHA, 'selected ownership chain')
    need(manifest['mathematical_body_changes'] is False and manifest['existing_owned_files_modified'] == [], 'exact relocation scope')
    need(manifest['canonical_validator_requires_private_exports_or_sibling_paths'] is False, 'standalone proof authority')
    h.verify(selection['frozen_evidence'])
    h.verify(manifest['frozen_evidence'])
    need(selection['frozen_evidence'] == manifest['frozen_evidence'], 'complete selected evidence retained')
    names.update(selection['frozen_evidence'])
    names.update([SELECTION, PROMOTION, BASE_HELPER])
    owners = manifest['files']
    need(len(owners) == 6 and [r['raw_module'] for r in owners] == list(OWN), 'exact six ordered owners')
    selected = {r['raw_module']: r for r in selection['leaves']}
    raw_modules = {r['raw_module']: r['source'] for r in h.read(h.PROMOTION)['files'] + base['files'] + owners}
    roots = {}
    for row in owners:
        leaf = selected[row['raw_module']]
        need(row['owned_module'] == OWN[row['raw_module']] and row['target'] == 'lean/' + row['owned_module'].replace('.', '/') + '.lean', 'literal module/source identity')
        need((row['source'], row['source_sha256'], row['source_receipt'], row['source_receipt_sha256']) == (leaf['source'], leaf['source_sha256'], leaf['receipt'], leaf['receipt_sha256']), 'selected raw receipt identity')
        h.verify({row['source']: row['source_sha256'], row['target']: row['target_sha256'], leaf['receipt']: leaf['receipt_sha256']})
        need(h.safe(row['target']).read_text() == h.relocated_lean(row['source'], manifest), 'namespace/import-only body')
        raw = h.read(leaf['receipt'])
        need(raw['status'] == 'PASS' and type(raw['terminal_exit_code']) is int and (raw['terminal_exit_code'] == 0) and (raw['bindings_stable'] is True), 'actual stable raw terminal')
        need(raw['source'] == leaf['source'] and raw['source_sha256'] == leaf['source_sha256'], 'raw source return')
        for key in ['snapshot', 'log']:
            need(raw[key] == row['raw_' + key] and raw[key + '_sha256'] == row['raw_' + key + '_sha256'], 'raw documentary role')
            h.verify({raw[key]: raw[key + '_sha256']})
            names.add(raw[key])
        need(h.safe(raw['snapshot']).read_bytes() == h.safe(row['source']).read_bytes(), 'raw source/snapshot equality')
        need(raw['queried_roots'] == leaf['queried_roots'] == row['raw_queried_roots'], 'exact raw root map')
        need(len(raw['expected_roots']) == len(raw['queried_roots']) and set(raw['expected_roots']) == set(raw['queried_roots']), 'raw query coverage')
        printed = h.printed_axioms(h.safe(raw['log']))
        need(all((printed.get(n) == set(axes) and set(axes) <= ALLOWED for n, axes in raw['queried_roots'].items())), 'actual raw standard roots')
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
        h.verify(raw['source_bindings'])
        names.update(raw['source_bindings'])
        need(h.repository_closure([row['source']], raw_modules) <= set(raw['source_bindings']), 'raw actual import coverage')
        names.update([leaf['receipt'], row['source'], row['target']])
    need(len(roots) == 38, 'exact38 curated new roots')
    raw_graph = h.repository_closure([r['source'] for r in owners], raw_modules)
    owned_graph = h.repository_closure([r['target'] for r in owners], {})
    need(len(raw_graph) == len(owned_graph) == 249, 'actual source dependency graph')
    need(raw_graph <= set(selection['frozen_evidence']), 'selected actual raw dependency closure')
    if not (ROOT / BUILD).is_file():
        need(sources_only, 'new proper packed-frame gate pending')
        return dict(status='PACKED_PROPER_BUILD_PENDING', sources=len(names), base_modules=21, base_roots=116, new_proper_verified=False, full_goal_complete=False)
    report = h.read(BUILD)
    need(report['status'] == 'PASS' and report['exception'] is None and (report['source_edits_during_build'] is False), 'actual stable proper packed-frame gate')
    need(type(report['module_count']) is int and report['module_count'] == 6 and (type(report['queried_root_count']) is int) and (report['queried_root_count'] == 38), 'proper6/38 counts')
    need(report['promotion_manifest'] == PROMOTION and report['promotion_manifest_sha256'] == h.sha(h.safe(PROMOTION)), 'proper ownership binding')
    need(report['staging_script_sha256'] == manifest['staging_script_sha256'] == h.sha(h.safe(manifest['staging_script'])), 'proper controller identity')
    h.verify(report['frozen_source_bindings'])
    names.update(report['frozen_source_bindings'])
    need(raw_graph | owned_graph <= set(report['frozen_source_bindings']), 'proper actual import closure')
    roles = {'review/execution/P129_STAGE_v01_snapshot.py': manifest['staging_script'], 'review/execution/P129_SELECTION_v01_snapshot.json': SELECTION, 'review/execution/P129_PROMOTION_v01_snapshot.json': PROMOTION}
    need(set(report['before_run_snapshots']) == set(roles), 'exact before-run evidence roles')
    h.verify(report['before_run_snapshots'])
    names.update(report['before_run_snapshots'])
    need(all((h.safe(a).read_bytes() == h.safe(b).read_bytes() for a, b in roles.items())), 'before-run source equality')
    need(len(report['modules']) == 6, 'every proper new leaf')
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
    need(seen == set(wanted) and artifacts == 30, 'proper6/38/30 complete')
    names.add(BUILD)
    return dict(status='PASS_OWNED_PACKED_FRAME_SOURCES', sources=len(names), new_modules=6, new_roots=38, new_documentary_artifacts=30, combined_modules=27, combined_roots=154, new_proper_verified=True, scientific_reconstruction_performed=False, full_goal_complete=False)
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.sources_only), sort_keys=True))
