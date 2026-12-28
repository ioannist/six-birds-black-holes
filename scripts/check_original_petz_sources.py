#!/usr/bin/env python3
"""Check exact P2 source transport and additive audit inputs; no kernel authority."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SELECTION = 'docs/sources/P2_PETZ_CANONICAL_SOURCE_SELECTION_v01.json'
SELECTION_SHA = '9fdb1a6fd8ed99c9f222aa65f19f6c4add81f483551ff17feee98c390b0a5b6c'
PUBLIC = 'SixBirdsBH.Adequacy.OriginalPetz.original_P2_Petz_public_return'
DECL = re.compile(r'^(?P<mods>(?:(?:private|protected|noncomputable)\s+)*)(?P<kind>theorem|lemma|def|abbrev|instance|structure)\s+(?P<name>[^\s(:{]+)', re.M)
META = ('st_dev', 'st_ino', 'st_mode', 'st_nlink', 'st_uid', 'st_gid',
        'st_size', 'st_mtime_ns', 'st_ctime_ns')


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def strict_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=reject)


def source_bytes(name, expected):
    need(type(name) is str and not Path(name).is_absolute()
         and '..' not in Path(name).parts, 'ordinary relative source path')
    p = ROOT / name
    need(p.resolve() == p and not p.is_symlink(), 'source symlink or escape')
    with p.open('rb') as stream:
        initial_stat = os.fstat(stream.fileno())
        before = {k: getattr(initial_stat, k) for k in META}
        raw = stream.read()
        final_stat = os.fstat(stream.fileno())
        after = {k: getattr(final_stat, k) for k in META}
    need(before == after == {k: getattr(p.stat(), k) for k in META}, 'source FD/path changed')
    need(hashlib.sha256(raw).hexdigest() == expected, 'source SHA mismatch: ' + name)
    return raw


def main():
    need(sys.flags.optimize == 0 and sys.dont_write_bytecode, 'use python3 -B without optimization')
    selection = strict_json(source_bytes(SELECTION, SELECTION_SHA))
    need(selection['schema'] == 'p2-petz-canonical-integration-owned-source-selection-v2', 'selection schema')
    need(selection['canonical_installation'] is False and selection['kernel_pass_claim'] is False
         and selection['original_row_promoted'] is False
         and selection['new_private_provider_license'] is False, 'prospective selection has no acceptance authority')
    files = selection['files']
    modules = selection['module_order']
    need(type(files) is list and len(files) == len(set(modules)) == 17
         and modules == [r['owned_module'] for r in files], 'exact seventeen source modules')
    need(modules[-1] == 'SixBirdsBH.Adequacy.Petz'
         and all(m.startswith('SixBirdsBH.Recovery.PetzComponents.') for m in modules[:-1]), 'owned paths')
    inverse = {r['owned_module']: r['old_private_module'] for r in files}
    need(len(set(inverse.values())) == 17, 'unique old module names')
    prefixes = selection['retained_component_namespace_prefixes']
    need(len(prefixes) == len(set(prefixes)) == 16
         and all(p.startswith('P2Original') for p in prefixes)
         and set(prefixes) == {row['namespace_unchanged'] for row in files[:-1]}, 'exact retained namespace scope')
    public, private, edges, edits = [], [], {}, 0
    for index, row in enumerate(files):
        target = 'lean/' + row['owned_module'].replace('.', '/') + '.lean'
        need(row['canonical_target'] == target, 'canonical module/source alias')
        raw = source_bytes(target, row['candidate_sha256'])
        original = source_bytes(row['source'], row['source_sha256'])
        text = raw.decode('utf-8')
        imports = re.findall(r'^import ([\w.]+)[ \t]*$', text, re.M)
        need(imports == row['direct_imports_after'], 'literal full direct import sequence')
        need(not set(imports).intersection(inverse.values()), 'old private module import')
        private_imports = [m for m in imports if m in inverse]
        need(all(modules.index(m) < index for m in private_imports), 'nonpreceding new source dependency')
        edges[row['owned_module']] = private_imports
        restored = re.sub(r'^import ([\w.]+)$', lambda match: 'import ' + inverse.get(match.group(1), match.group(1)), text, flags=re.M)
        need(restored.encode() == original, 'whole import-only inverse')
        need(hashlib.sha256(restored.encode()).hexdigest() == row['whole_import_inverse_sha256'], 'inverse SHA')
        need(re.findall(r'^namespace (\S+)', text, re.M) == [row['namespace_unchanged']], 'declaration namespace changed')
        declarations = list(DECL.finditer(text))
        need(len(declarations) == len(row['explicit_declarations']), 'explicit declaration inventory')
        for match, declared in zip(declarations, row['explicit_declarations']):
            name = row['namespace_unchanged'] + '.' + match.group('name')
            is_private = 'private' in match.group('mods').split()
            need(name == declared['name'] and match.group('kind') == declared['kind']
                 and is_private is declared['private'], 'declaration name/kind/visibility')
            need(text.count('\n', 0, match.start()) + 1 == declared['source_line'], 'declaration source line')
            header = declared['complete_header']
            need(hashlib.sha256(header.encode()).hexdigest() == declared['header_sha256']
                 and text[match.start():].startswith(header), 'complete header changed')
            tail = text[match.start() + len(header):].lstrip()
            need(tail.startswith(declared['body_delimiter']), 'complete header/body join')
            (private if is_private else public).append(name)
        need(re.findall(r'^#print axioms ([\w.]+)[ \t]*$', text, re.M) == row['source_query_tail'], 'retained inline query tail')
        edits += len(row['import_edits'])
    need(len(public) == len(set(public)) == 243 and len(private) == 1 and edits == 21, 'exact source/root counts')
    need(public == selection['public_query_roots'] and selection['proper_public_roots'] == [PUBLIC]
         and selection['component_public_coverage'] == 242, 'proper1 and separate component coverage')
    reached, todo = set(), [modules[-1]]
    while todo:
        module = todo.pop()
        if module in reached:
            continue
        reached.add(module)
        todo.extend(edges[module])
    need(reached == set(modules), 'all seventeen reached from public module')
    old_modules, old_roots = [], set()
    need(len(selection['historical_packets']) == 19
         and len(selection['historical_promotions_sha256']) == 19, 'all historical manifests')
    for packet in selection['historical_packets']:
        name = 'docs/sources/' + packet + '_PROMOTION.json'
        old = strict_json(source_bytes(name, selection['historical_promotions_sha256'][name]))
        for row in old['files']:
            old_modules.append(row['owned_module'])
            need(not old_roots.intersection(row['owned_queried_roots']), 'duplicate historical curated root')
            old_roots.update(row['owned_queried_roots'])
    need(len(old_modules) == len(set(old_modules)) == 197 and len(old_roots) == 1201, 'historical197/1201 baseline')
    need(old_modules == selection['historical_post_P128_module_order']
         and old_roots == set(selection['historical_curated_roots'])
         and not old_roots.intersection(public), 'historical baseline/coverage partition')
    for name, expected in selection['historical_unmodified_sources_sha256'].items():
        source_bytes(name, expected)
    antecedent = selection['source_antecedent']
    source_bytes(antecedent['freeze'], antecedent['freeze_sha256'])
    source_bytes(antecedent['genuine_review'], antecedent['genuine_review_sha256'])
    query = source_bytes(selection['query_source'], selection['query_source_sha256']).decode()
    need(re.findall(r'^import ([\w.]+)$', query, re.M) == ['SixBirdsBH.Adequacy.Petz', 'Lean'], 'query imports including Lean')
    need(re.findall(r'^#print axioms ([\w.]+)$', query, re.M) == public
         and query.count(selection['query_marker']) == 1, 'exact243 query order/one inventory marker')
    need('env.header.mainModule.toString' in query and 'env.header.moduleNames.toList' in query
         and '("main", Lean.toJson' in query and '("imports", Lean.toJson' in query, 'actual environment inventory instrumentation')
    print('PASS_SOURCE_ONLY: exact17 P2 source transports,243 public roots,1 private raw declaration; all19 historical manifests/197modules/1201curated roots retained. No kernel or original-row acceptance inferred.')


if __name__ == '__main__':
    main()
