#!/usr/bin/env python3
"""Independent P94 source/relocation and proper-build validator.

Default requires all ten observed proper Lake terminals. --sources-only checks
frozen source ownership while that report is pending. No staging/review code is
imported or executed; private exports and mutable Lake artifacts are data only.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SELECTION = 'docs/sources/P94_CIRCUIT_SOURCE_SELECTION.json'
SELECTION_SHA = '312176f94651358703a9d3a4c0bffed074139e54d14807b43dd009c988d21bf3'
PROMOTION = 'docs/sources/P94_CIRCUIT_PROMOTION.json'
PROMOTION_SHA = '0d258e5c3dbbb679dd091cd303d92882339bd99d6fd514f3cc2585322a07764f'
STAGE = 'review/execution/P94_STAGE.py'
STAGE_SHA = '1998881f6738e605c1108411f8434281d0726ba05e68188c891645f3b50fb015'
BUILD = 'review/execution/P94_OWNED_BUILD_CHECK.json'
CLOSURE = 'review/execution/P94_HISTORICAL_INPUTS/P89_IMPORT_CLOSURE.json'
ARCHIVE = 'review/execution/P94_HISTORICAL_INPUTS/lean/SixBirdsBH.lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
NAMESPACES = {
    'SixBirdsBH.Exploration.PackedConjugation': 'SixBirdsBH.Evaporation.PackedConjugation',
    'SixBirdsBH.Exploration.FreshSlot': 'SixBirdsBH.Evaporation.FreshSlot',
    'SixBirdsBH.Exploration.CanonicalPreparation': 'SixBirdsBH.Evaporation.CanonicalPreparation',
}
# Literal independent ownership declaration, in the required compilation order.
PAIRS = (
    ('P86_PACKED_CONJUGATION', 'SixBirdsBH.Evaporation.Packed.Conjugation', 7),
    ('P86_PACKED_RETURN', 'SixBirdsBH.Evaporation.Packed.Return', 6),
    ('P89_FRESH_SLOT', 'SixBirdsBH.Evaporation.FreshSlot', 6),
    ('P90_CANONICAL_BLOCKS', 'SixBirdsBH.Evaporation.CanonicalPreparation.Blocks', 3),
    ('P90_CANONICAL_BASIS', 'SixBirdsBH.Evaporation.CanonicalPreparation.Basis', 3),
    ('P90_CANONICAL_SOURCES', 'SixBirdsBH.Evaporation.CanonicalPreparation.Sources', 4),
    ('P90_CANONICAL_INDICES', 'SixBirdsBH.Evaporation.CanonicalPreparation.Indices', 11),
    ('P90_CANONICAL_PRODUCTION', 'SixBirdsBH.Evaporation.CanonicalPreparation.Production', 11),
    ('P90_CANONICAL_PREFIX', 'SixBirdsBH.Evaporation.CanonicalPreparation.Prefix', 7),
    ('P90_CANONICAL_RETURN', 'SixBirdsBH.Evaporation.CanonicalPreparation.Return', 10),
)
IMPORTS = {raw: owned for raw, owned, _ in PAIRS}
SHA_RE = re.compile(r'[0-9a-f]{64}\Z')


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key: ' + key)
        result[key] = value
    return result


class Evidence:
    def __init__(self):
        self.bindings = {}

    def path(self, name):
        need(type(name) is str and bool(name), 'repository-relative source path required')
        p = Path(name)
        need(not p.is_absolute() and '..' not in p.parts and str(p) == name,
             'canonical repository-relative path required: ' + name)
        need('.lake' not in p.parts, 'mutable Lake artifacts are documentary only')
        target = (ROOT / p).resolve()
        need(target.is_relative_to(ROOT), 'source escapes repository: ' + name)
        return target

    def checked(self, name, expected=None):
        target = self.path(name)
        data = target.read_bytes()
        actual = digest(data)
        if expected is not None:
            need(type(expected) is str and SHA_RE.fullmatch(expected) is not None,
                 'invalid source digest: ' + name)
            need(actual == expected, 'changed frozen source: ' + name)
        self.bindings[name] = actual
        return target

    def json(self, name, expected=None):
        return json.loads(self.checked(name, expected).read_text(), object_pairs_hook=no_duplicates)


def actual_roots(text):
    need(re.search(r'error:|sorryAx|Lean\.ofReduceBool', text) is None, 'unaccepted kernel log')
    result = {}
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.S)
    entries += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", text)]
    for name, body in entries:
        axes = [x.strip() for x in body.split(',') if x.strip()]
        need(set(axes) <= STANDARD, 'nonstandard axioms: ' + name)
        need(name not in result or result[name] == axes, 'inconsistent query replay: ' + name)
        result[name] = axes
    return result


def resolve_queries(source, roots):
    queries = re.findall(r'^#print axioms\s+(\S+)', source, re.M)
    resolved = []
    for query in queries:
        candidates = [n for n in roots if n == query or n.endswith('.' + query)]
        need(len(candidates) == 1, 'ambiguous or absent actual query: ' + query)
        resolved.append(candidates[0])
    need(len(resolved) == len(set(resolved)) == len(roots) and set(resolved) == set(roots),
         'exact source query set required')


def relocate(text):
    for old, new in NAMESPACES.items():
        text = text.replace(old, new)
    return text


def adapted(raw):
    lines = []
    for line in raw.splitlines():
        if line.startswith('import '):
            lines.append('import ' + IMPORTS.get(line[7:], line[7:]))
        else:
            lines.append(relocate(line))
    return '\n'.join(lines) + '\n'


def imports(text):
    return re.findall(r'^import\s+([\w.]+)', text, re.M)


def source_closure(evidence, modules):
    search = [ROOT / 'review/exploration', ROOT / 'lean']
    search += [p for p in (ROOT / 'lean/vendor').iterdir() if p.is_dir()]
    found, external = {}, set()

    def visit(module):
        if module in found or module in external:
            return
        candidates = [p.joinpath(*module.split('.')).with_suffix('.lean') for p in search]
        candidates = [p for p in candidates if p.is_file()]
        if not candidates:
            need(module.startswith(('Mathlib', 'Std', 'Lean', 'Init', 'Batteries', 'Aesop')),
                 'unresolved local module: ' + module)
            external.add(module)
            return
        need(len(candidates) == 1, 'duplicate qualified source owners: ' + module)
        name = str(candidates[0].relative_to(ROOT))
        path = evidence.checked(name)
        found[module] = {'source': name, 'sha256': evidence.bindings[name]}
        for dependency in imports(path.read_text()):
            visit(dependency)

    for module in modules:
        visit(module)
    return found, sorted(external)


def verify_sources(require_build=True):
    e = Evidence()
    selection = e.json(SELECTION, SELECTION_SHA)
    promotion = e.json(PROMOTION, PROMOTION_SHA)
    e.checked(STAGE, STAGE_SHA)  # Source evidence only: never imported or executed.
    need(selection['status'] == 'FROZEN' and selection['module_count'] == 10 and
         selection['curated_root_count'] == 68, 'fixed ten-owner selection required')
    need(promotion['schema'] == 'p94-original-circuit-source-ownership-v1' and
         promotion['status'] == 'STAGED' and promotion['module_count'] == 10 and
         promotion['curated_root_count'] == 68, 'exact source promotion required')
    need(all(selection[k] is False and promotion[k] is False for k in
             ['original_rows_promoted', 'full_checkpoint_complete', 'full_goal_complete']),
         'scope flags must not claim original-row or whole-goal completion')
    need(promotion['namespace_map'] == NAMESPACES and promotion['import_module_map'] == IMPORTS,
         'exact independent namespace and module maps required')
    need(promotion['source_selection'] == SELECTION and promotion['source_selection_sha256'] == SELECTION_SHA,
         'frozen source selection binding')
    need(promotion['staging_script'] == STAGE and promotion['staging_script_sha256'] == STAGE_SHA,
         'exact staged controller source binding')
    need(promotion['mathematical_body_changes'] is False and selection['mathematical_body_changes'] is False
         and promotion['existing_owned_files_modified'] == [] and
         promotion['canonical_validator_requires_private_exports_or_sibling_paths'] is False,
         'new owners with unchanged proof bodies and standalone sources required')
    need(promotion['historical_broad_source_archives'] == {'lean/SixBirdsBH.lean': ARCHIVE}
         and selection['historical_umbrella_archive'] == ARCHIVE
         and selection['historical_umbrella_not_actual_import'] is True,
         'only the documented unused umbrella archive is allowed')
    need(selection['frozen_evidence'] == promotion['frozen_evidence'], 'complete fixed source protocol')
    for name, sha in selection['frozen_evidence'].items():
        e.checked(name, sha)
    need(len(selection['leaves']) == len(promotion['files']) == 10, 'all ten leaves required')
    seen, root_map, owned_roots, raw_roots = set(), [], {}, {}
    for (raw_module, owned_module, count), selected, row in zip(PAIRS, selection['leaves'], promotion['files'], strict=True):
        source = 'review/exploration/' + raw_module + '.lean'
        target = 'lean/' + owned_module.replace('.', '/') + '.lean'
        need(row['source'] == selected['source'] == source and row['target'] == target and
             row['raw_module'] == raw_module and row['owned_module'] == owned_module,
             'exact declared source/target ownership pair')
        src = e.checked(source, selected['source_sha256'])
        dst = e.checked(target, row['target_sha256'])
        need(row['source_sha256'] == selected['source_sha256'] and row['mathematical_body_changes'] is False,
             'unchanged original source binding')
        need(dst.read_text() == adapted(src.read_text()), 'nonmechanical proof relocation: ' + target)
        need(not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b', src.read_text(), re.M),
             'unpaid source proof: ' + source)
        dependencies = set(imports(src.read_text())) & set(IMPORTS)
        need(dependencies <= seen, 'topological selected source order')
        seen.add(raw_module)
        need(row['source_receipt'] == selected['receipt'] and
             row['source_receipt_sha256'] == selected['receipt_sha256'], 'exact raw receipt binding')
        receipt = e.json(selected['receipt'], selected['receipt_sha256'])
        need(receipt['status'] == 'PASS' and receipt['terminal_exit_code'] == 0 and
             receipt['sources_stable'] is True, 'observed successful raw terminal required')
        need(receipt['source'] == source and receipt['source_sha256'] == row['source_sha256'],
             'successful raw source identity')
        snapshot = e.checked(receipt['snapshot'], receipt['snapshot_sha256'])
        need(snapshot.read_bytes() == src.read_bytes(), 'raw compiler snapshot must equal selected source')
        need(row['raw_snapshot'] == receipt['snapshot'] and row['raw_snapshot_sha256'] == receipt['snapshot_sha256'],
             'raw snapshot protocol')
        need(row['raw_log'] == receipt['log'] and row['raw_log_sha256'] == receipt['log_sha256'], 'actual raw log binding')
        roots = actual_roots(e.checked(receipt['log'], receipt['log_sha256']).read_text())
        need(roots == receipt['queried_roots'] == selected['queried_roots'] == row['raw_queried_roots']
             and set(roots) == set(receipt['expected_roots']) and len(roots) == count,
             'exact raw actual axiom roots')
        resolve_queries(src.read_text(), roots)
        need(row['recorded_source_bindings'] == receipt['source_bindings'], 'all recorded raw source bindings')
        for name, sha in receipt['source_bindings'].items():
            if name == 'lean/SixBirdsBH.lean':
                need(raw_module == 'P89_FRESH_SLOT', 'archive exemption belongs only to P89 documentary context')
                e.checked(ARCHIVE, sha)
            else:
                e.checked(name, sha)
        need(type(row['raw_export_sha256']) is str and SHA_RE.fullmatch(row['raw_export_sha256']) is not None
             and row['raw_export_sha256'] == receipt['export_sha256'], 'historical export digest format/binding')
        # receipt['export'] is deliberately NOT reopened.
        relocated = {relocate(name): axes for name, axes in roots.items()}
        need(row['owned_queried_roots'] == relocated, 'exact owned root relocation')
        resolve_queries(dst.read_text(), relocated)
        owned_roots[target] = relocated
        need(not set(raw_roots) & set(roots), 'duplicate raw selected root')
        raw_roots.update(roots)
        root_map += [{'raw': name, 'owned': relocate(name), 'raw_source': source, 'owned_source': target} for name in roots]
    need(len(root_map) == len(raw_roots) == 68 and promotion['root_relocations'] == root_map,
         'all 68 ordered explicit root relocations required')
    raw_local, raw_external = source_closure(e, [raw for raw, _, _ in PAIRS])
    owned_local, owned_external = source_closure(e, [owned for _, owned, _ in PAIRS])
    need(len(raw_local) == len(owned_local) == 166 and raw_external == owned_external,
         'actual complete current source closures')
    expected_owned = {}
    for module, data in raw_local.items():
        destination = IMPORTS.get(module, module)
        if module in IMPORTS:
            name = 'lean/' + destination.replace('.', '/') + '.lean'
            expected_owned[destination] = {'source': name, 'sha256': e.bindings[name]}
        else:
            expected_owned[destination] = data
    need(owned_local == expected_owned, 'actual owned dependency graph must be the exact raw relocation')
    need('SixBirdsBH' not in raw_local and 'SixBirdsBH' not in owned_local,
         'umbrella must not be an actual source dependency')
    documented = e.json(CLOSURE)
    direct = imports((ROOT / 'review/exploration/P89_FRESH_SLOT.lean').read_text())
    original_closure, original_external = source_closure(e, direct)
    need(documented['leaf'] == 'review/exploration/P89_FRESH_SLOT.lean' and
         documented['direct_imports'] == direct and documented['module_sources'] == original_closure and
         documented['external_pinned_package_imports'] == original_external and
         documented['umbrella_is_actual_dependency'] is False and len(original_closure) == 149,
         'recomputed actual P89 dependency graph must exclude historical umbrella')
    need(all(item['source'] != 'lean/SixBirdsBH.lean' for item in original_closure.values()),
         'never archive an actual mathematical dependency')
    e.checked(promotion['process_monitor'], promotion['process_monitor_sha256'])
    report = None
    if require_build:
        report = e.json(BUILD)
        need(report['schema'] == 'p94-proper-owned-circuit-build-v1' and report['status'] == 'PASS' and
             report['module_count'] == 10 and report['queried_root_count'] == 68 and report['exception'] is None and
             report['source_edits_during_build'] is False and len(report['modules']) == 10,
             'all ten observed proper build terminals required')
        need(all(report[k] is False for k in ['original_rows_promoted', 'full_checkpoint_complete', 'full_goal_complete']),
             'proper source build is not original-row or full-checkpoint acceptance')
        need(report['promotion_manifest'] == PROMOTION and report['promotion_manifest_sha256'] == PROMOTION_SHA and
             report['staging_script_sha256'] == STAGE_SHA, 'proper build uses this exact frozen promotion')
        expected_pins = dict(selection['frozen_evidence'])
        expected_pins.update({r['target']: r['target_sha256'] for r in promotion['files']})
        expected_pins.update({PROMOTION: PROMOTION_SHA, SELECTION: SELECTION_SHA, STAGE: STAGE_SHA})
        need(report['frozen_source_bindings'] == expected_pins, 'exact source-stable proper build protocol')
        for name, sha in report['frozen_source_bindings'].items():
            e.checked(name, sha)
        total, artifact_total = 0, 0
        for (_, module, _), row, promoted in zip(PAIRS, report['modules'], promotion['files'], strict=True):
            target = promoted['target']
            need(row['module'] == module and row['source'] == target and row['exit_code'] == 0 and
                 row['command'] == ['lake', 'build', '+' + module], 'actual proper qualified Lake terminal')
            need(row['source_sha256'] == promoted['target_sha256'], 'proper source body binding')
            e.checked(target, row['source_sha256'])
            need(type(row['maximum_descendant_compilers_observed']) is int and
                 0 <= row['maximum_descendant_compilers_observed'] <= 1 and
                 type(row['maximum_repo_compilers_observed']) is int and
                 0 <= row['maximum_repo_compilers_observed'] <= 2, 'coordinated compiler bounds')
            samples = row['compiler_samples']
            need(type(samples) is list and bool(samples) and
                 all(sample['LEAN_NUM_THREADS'] in {'1', 'process exited before environment sample'} for sample in samples),
                 'actual single-thread compiler evidence')
            observed = actual_roots(e.checked(row['log'], row['log_sha256']).read_text())
            want = owned_roots[target]
            need(row['queried_roots'] == want and set(want) <= set(observed) and
                 all(observed[n] == axes for n, axes in want.items()), 'proper current curated root return')
            total += len(want)
            tail = module.replace('.', '/')
            expected_artifacts = {f'lean/.lake/build/lib/lean/{tail}{suffix}' for suffix in ['.olean', '.ilean', '.trace']}
            expected_artifacts |= {f'lean/.lake/build/ir/{tail}{suffix}' for suffix in ['.c', '.setup.json']}
            need(set(row['lake_artifacts']) == expected_artifacts and
                 all(type(sha) is str and SHA_RE.fullmatch(sha) is not None for sha in row['lake_artifacts'].values()),
                 'five documented proper artifact hashes per module')
            # No mutable artifact or raw/private export is read here.
            artifact_total += len(row['lake_artifacts'])
        need(total == 68 and artifact_total == 50, 'all proper roots and documented artifact kinds')
    return {
        'schema': 'p97-independent-circuit-source-validation-v1',
        'status': 'PASS' if require_build else 'PASS_SOURCES_ONLY',
        'proper_build_required': require_build, 'proper_build_verified': report is not None,
        'module_count': 10, 'curated_root_count': 68, 'actual_raw_module_closure_count': len(raw_local),
        'actual_owned_module_closure_count': len(owned_local), 'P89_import_closure_count': len(original_closure),
        'documented_proper_artifact_count': 50 if report is not None else 0,
        'source_sha256': dict(sorted(e.bindings.items())),
        'staging_or_raw_review_code_executed': False, 'private_exports_or_mutable_cache_read': False,
        'compiler_invocations': 0, 'named_S_entropy_return_in_this_packet': False,
        'original_P1_complete': False, 'full_checkpoint_complete': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources-only', action='store_true', help='do not accept or require pending proper build')
    parser.add_argument('--json', action='store_true', help='print narrow validation result as JSON')
    args = parser.parse_args()
    result = verify_sources(require_build=not args.sources_only)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(result['status'] + ': independent circuit ownership10/68; current closures166; P89 actual149; ' +
              ('proper ten-target/50-artifact receipt verified' if result['proper_build_verified'] else 'proper build pending'))


if __name__ == '__main__':
    main()
