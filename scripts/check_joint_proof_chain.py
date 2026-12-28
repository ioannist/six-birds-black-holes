#!/usr/bin/env python3
"""Observe two fresh full proof branches and verify their qualified owner union.

No guard/observer body is changed and no predecessor success is cached. The
primary numerical source gate and global Theory/import/axiom audits remain
separate duties. Only the frozen canonical endpoint configuration is accepted.
"""
from pathlib import Path
import ast
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
EXTENDED = 'scripts/check_extended_proof_chain.py'
EXTENDED_SHA = '4e1da9cd45ac56af47e516f2200be0600d879b72e83390440c7172da44af3e79'
LEGACY = 'scripts/check_current_proof_chain.py'
LEGACY_SHA = '46701c2e2c1e57416d9b485b75b1712b7068fec60f6e5993b4c15d138f791418'
OBSERVER = 'scripts/observe_proof_chain.py'
OBSERVER_SHA = '955bc4627ae6312fd9568aeae455bd36322002a22c999b317a2b98ac6a6bb8f9'
PROTOCOL = 'scripts/primary_clifford/source_protocol.py'
SELF = 'scripts/check_joint_proof_chain.py'
GEOMETRIC = 'scripts/check_geometric_frontier_sources.py'
GEOMETRIC_SHA = 'cc43eba52ca8335a0c4e0934488e5e1cdb08e45b8706322825aed14d1e25acae'
GEOMETRIC_EXPECTED = ('PASS_OWNED_GEOMETRIC_FRONTIER_SOURCES', 136, 796)
MARGINS = 'scripts/check_grid_margin_sources.py'
MARGINS_SHA = '013c793e0e6be8ca43926c2da71bc7cea956ae8ecdf98943213b2de2cee5aa69'
MARGINS_EXPECTED = ('PASS_OWNED_GRID_MARGIN_SOURCES', 145, 857)
# Actual P224 source supplied by the parent. Execution still requires parent
# acceptance of this candidate and BOTH complete component gates. No run has
# been authorized merely by filling these reviewed source identities.
AMBIGUITY = 'scripts/check_entropy_ambiguity_sources.py'
AMBIGUITY_SHA = 'cb0bce2d4ef02139b766877d3b1e7def54c49ba422b0e0baf5be2c7b1d661d46'
AMBIGUITY_STATUS = 'PASS_OWNED_ENTROPY_AMBIGUITY_SOURCES'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(name):
    require(type(name) is str and name and not Path(name).is_absolute()
            and str(Path(name)) == name and '..' not in Path(name).parts
            and '.lake' not in Path(name).parts, 'repository source/evidence path')
    p = ROOT / name
    require(p.resolve() == p and p.is_file(), 'exact repository file: ' + name)
    return p


def digest(name):
    return hashlib.sha256(source(name).read_bytes()).hexdigest()


def pinned(name, expected):
    require(type(expected) is str and len(expected) == 64
            and all(c in '0123456789abcdef' for c in expected), 'real frozen SHA256')
    require(digest(name) == expected, 'frozen proof-chain source: ' + name)
    return source(name)


def literals(name):
    tree = ast.parse(source(name).read_text())
    result = {}
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name)):
            require(node.targets[0].id not in result, 'single module literal assignment')
            result[node.targets[0].id] = node.value
    return result


def literal_table(name, expected_size):
    values = literals(name)
    top = ast.literal_eval(values['TOP'])
    table = values['EXPECTED']
    require(isinstance(table, ast.Dict), 'literal historical guard dictionary')
    result = {}
    for key, value in zip(table.keys, table.values):
        key = top if isinstance(key, ast.Name) and key.id == 'TOP' else ast.literal_eval(key)
        value = ast.literal_eval(value)
        require(type(key) is str and key not in result and type(value) is tuple
                and len(value) == 3 and type(value[0]) is str
                and type(value[1]) is int and type(value[2]) is int,
                'unique typed historical guard tuple')
        result[key] = value
    require(len(result) == expected_size and top in result, 'complete historical guard table')
    return result


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, 'duplicate JSON authority key')
        result[key] = value
    return result


def json_record(name, bindings):
    h = digest(name)
    require(name not in bindings or bindings[name] == h, 'authority changed during union')
    bindings[name] = h
    result = json.loads(source(name).read_text(), object_pairs_hook=unique_object,
                        parse_constant=lambda value: (_ for _ in ()).throw(
                            ValueError('nonfinite JSON authority: ' + value)))
    require(type(result) is dict, 'authority object: ' + name)
    return result


def read_binding(name, expected, bindings):
    pinned(name, expected)
    require(name not in bindings or bindings[name] == expected, 'stable repeated source')
    bindings[name] = expected


def axes(roots):
    require(type(roots) is dict and roots, 'nonempty actual qualified query map')
    result = {}
    for name, values in roots.items():
        require(type(name) is str and name.startswith('SixBirdsBH.')
                and not any(c.isspace() for c in name), 'qualified owned root')
        require(type(values) is list and all(type(x) is str for x in values)
                and len(values) == len(set(values)) and set(values) <= ALLOWED_AXIOMS,
                'actual standard-axiom root query')
        result[name] = frozenset(values)
    return result


def packet(descriptor, bindings):
    """Read actual proper owners/root queries; never open cache artifacts."""
    keys = {'promotion_manifest', 'proper_build', 'source_selection', 'module_count',
            'curated_root_count', 'documentary_artifact_count'}
    require(type(descriptor) is dict and set(descriptor) == keys, 'explicit packet descriptor')
    require(all(type(descriptor[k]) is int and descriptor[k] > 0
                for k in ['module_count', 'curated_root_count', 'documentary_artifact_count']),
            'typed packet counts')
    manifest = json_record(descriptor['promotion_manifest'], bindings)
    selection = json_record(descriptor['source_selection'], bindings)
    report = json_record(descriptor['proper_build'], bindings)
    require(manifest['source_selection'] == descriptor['source_selection']
            and manifest['source_selection_sha256'] == bindings[descriptor['source_selection']],
            'actual packet selection authority')
    require(report['promotion_manifest'] == descriptor['promotion_manifest']
            and report['promotion_manifest_sha256'] == bindings[descriptor['promotion_manifest']]
            and report['staging_script_sha256'] == manifest['staging_script_sha256'],
            'actual proper report to manifest/controller')
    require(report['status'] == 'PASS' and report['exception'] is None
            and report['source_edits_during_build'] is False, 'observed successful proper packet')
    rows = manifest['files']
    require(type(rows) is list and len(rows) == descriptor['module_count']
            and type(report['modules']) is list and len(report['modules']) == len(rows),
            'actual owner and proper module arrays')
    require(type(manifest['module_count']) is int and manifest['module_count'] == len(rows)
            and type(selection['module_count']) is int and selection['module_count'] == len(rows)
            and type(report['module_count']) is int and report['module_count'] == len(rows),
            'packet module count from actual rows')
    builds = {}
    for row in report['modules']:
        require(type(row) is dict and row['module'] not in builds, 'unique observed proper module')
        builds[row['module']] = row
    owners, roots, documentary = {}, {}, {}
    for row in rows:
        module, target = row['owned_module'], row['target']
        require(type(module) is str and module.startswith('SixBirdsBH.')
                and target == 'lean/' + module.replace('.', '/') + '.lean'
                and module not in owners and module in builds, 'actual qualified module/owner path')
        build = builds[module]
        require(type(build['exit_code']) is int and build['exit_code'] == 0
                and build['monitor_exception'] is None
                and build['source'] == target
                and build['source_sha256'] == row['target_sha256'], 'actual observed owner terminal/source')
        read_binding(target, row['target_sha256'], bindings)
        read_binding(build['snapshot'], build['snapshot_sha256'], bindings)
        require(build['snapshot_sha256'] == row['target_sha256'], 'proper snapshot equals actual owner')
        read_binding(build['log'], build['log_sha256'], bindings)
        queries = axes(row['owned_queried_roots'])
        require(axes(build['queried_roots']) == queries, 'proper actual root queries equal owned manifest')
        owners[module] = {'target': target, 'source_sha256': row['target_sha256'],
                          'queried_roots': row['owned_queried_roots'],
                          'proper_query_axes': build['queried_roots'],
                          'proper_report': descriptor['proper_build'], 'proper_log': build['log']}
        for root, ax in queries.items():
            require(root not in roots, 'no duplicated curated root across actual owners')
            roots[root] = (module, tuple(sorted(ax)))
        # Artifact hashes are immutable historical metadata. Paths are validated
        # as qualified strings, never resolved/opened or required live.
        stem = module.replace('.', '/')
        expected = {'lean/.lake/build/lib/lean/' + stem + suffix
                    for suffix in ['.olean', '.ilean', '.trace']}
        expected |= {'lean/.lake/build/ir/' + stem + suffix for suffix in ['.c', '.setup.json']}
        actual = build['lake_artifacts']
        require(type(actual) is dict and set(actual) == expected, 'five exact module-qualified documentary keys')
        for name, h in actual.items():
            require(type(h) is str and len(h) == 64 and all(c in '0123456789abcdef' for c in h),
                    'documentary artifact digest')
            require(name not in documentary, 'unique documentary key')
            documentary[name] = h
    require(set(builds) == set(owners), 'all actual proper owners covered')
    for value in [manifest['curated_root_count'], selection['curated_root_count'], report['queried_root_count']]:
        require(type(value) is int and value == len(roots), 'qualified root set determines packet count')
    require(len(roots) == descriptor['curated_root_count']
            and len(documentary) == descriptor['documentary_artifact_count'], 'actual packet query/artifact set')
    return {'owners': owners, 'roots': roots, 'documentary': documentary}


def combine(cohorts):
    result = {'owners': {}, 'roots': {}, 'documentary': {}}
    for cohort in cohorts:
        for kind in result:
            for key, value in cohort[kind].items():
                require(key not in result[kind] or result[kind][key] == value,
                        'identical shared qualified record: ' + key)
                result[kind][key] = value
    return result


def count(cohort):
    return {'modules': len(cohort['owners']), 'roots': len(cohort['roots']),
            'documentary_artifacts': len(cohort['documentary'])}


def own_descriptor(manifest_path, build_path, selection_path, modules, roots):
    return dict(promotion_manifest=manifest_path, proper_build=build_path,
                source_selection=selection_path, module_count=modules,
                curated_root_count=roots, documentary_artifact_count=5 * modules)


def manifest_spec(guard, guard_sha):
    pinned(guard, guard_sha)
    nodes = literals(guard)
    names = {k: ast.literal_eval(nodes[k]) for k in ['PROMOTION', 'PROMOTION_SHA', 'SELECTION', 'SELECTION_SHA', 'BUILD']}
    pinned(names['PROMOTION'], names['PROMOTION_SHA'])
    pinned(names['SELECTION'], names['SELECTION_SHA'])
    return names


def proper_union(ambiguity, ambiguity_sha, bindings):
    geo = manifest_spec(GEOMETRIC, GEOMETRIC_SHA)
    amb = manifest_spec(ambiguity, ambiguity_sha)
    mar = manifest_spec(MARGINS, MARGINS_SHA)
    mgeo = json_record(geo['PROMOTION'], bindings)
    mamb = json_record(amb['PROMOTION'], bindings)
    mmar = json_record(mar['PROMOTION'], bindings)
    old = mgeo['base_proper_packets']
    require(type(old) is list and len(old) == 14, 'actual fourteen P217 proper packets')
    old_cohort = combine([packet(p, bindings) for p in old])
    require(count(old_cohort) == dict(modules=115, roots=661, documentary_artifacts=575),
            'P217 cohort from actual qualified owners and proper root queries')
    geo_desc = own_descriptor(geo['PROMOTION'], geo['BUILD'], geo['SELECTION'], 21, 135)
    require(mamb['base_proper_packets'] == old + [geo_desc]
            and mmar['base_proper_packets'] == old + [geo_desc], 'both peers have identical actual P221 base')
    shared = combine([old_cohort, packet(geo_desc, bindings)])
    a = combine([shared, packet(own_descriptor(amb['PROMOTION'], amb['BUILD'], amb['SELECTION'], 9, 62), bindings)])
    b = combine([shared, packet(own_descriptor(mar['PROMOTION'], mar['BUILD'], mar['SELECTION'], 9, 61), bindings)])
    union = combine([a, b])
    for kind in union:
        require(set(a[kind]) & set(b[kind]) == set(shared[kind]), 'exact shared intersection: ' + kind)
        require(len(union[kind]) == len(a[kind]) + len(b[kind]) - len(shared[kind]),
                'actual qualified inclusion-exclusion: ' + kind)
    require(count(shared) == dict(modules=136, roots=796, documentary_artifacts=680), 'actual shared P221 cohort')
    require(count(a) == dict(modules=145, roots=858, documentary_artifacts=725), 'actual ambiguity cohort')
    require(count(b) == dict(modules=145, roots=857, documentary_artifacts=725), 'actual margins cohort')
    require(count(union) == dict(modules=154, roots=919, documentary_artifacts=770), 'actual union cardinalities')
    new_owners = {k: v for k, v in union['owners'].items() if k not in old_cohort['owners']}
    new_roots = {k: v for k, v in union['roots'].items() if k not in old_cohort['roots']}
    new_artifacts = {k: v for k, v in union['documentary'].items() if k not in old_cohort['documentary']}
    require(len(new_owners) == 39 and len(new_roots) == 258 and len(new_artifacts) == 195,
            'actual post-P217 new owner/root/artifact sets')
    return dict(union, shared_counts=count(shared), branch_counts={'ambiguity': count(a), 'margins': count(b)},
                P217_counts=count(old_cohort), new_owners_after_P217=new_owners,
                new_roots_after_P217=new_roots, new_documentary_artifacts_after_P217=new_artifacts)


def branch_result(result, expected):
    require(type(result) is dict and result['status'] == 'PASS_MONITORED_FULL_PROOF_CHAIN', 'actual observer success')
    calls, returns = result['full_guard_calls'], result['full_guard_successful_returns']
    require(type(calls) is dict and type(returns) is dict and set(calls) == set(returns) == set(expected),
            'exact actual branch coverage keys')
    require(all(type(calls[n]) is int and type(returns[n]) is int and calls[n] == returns[n] == 1 for n in expected),
            'each real full guard runs and returns successfully exactly once in this branch')
    c, r = result['P119_required_proper_calls'], result['P119_successful_proper_returns']
    require(type(c) is int and type(r) is int and c >= 1 and c == r, 'actual proper=True calls and successful returns')
    require(type(result['tracked_code_object_count']) is int and result['tracked_code_object_count'] >= 16,
            'actual guard/proper code-object observation')
    require(result['monitor_slot_released'] is True and result['predecessor_success_cache_used'] is False
            and result['primary_numerical_source_check_included'] is False
            and result['scientific_reconstruction_performed'] is False and result['full_goal_complete'] is False,
            'actual observation cleanup/no cached success/no numerical or global claim')
    require(set(result['guard_source_sha256']) == set(expected) | {PROTOCOL}, 'actual full branch source coverage')


def check(ambiguity_guard=None, ambiguity_guard_sha256=None, ambiguity_status=None):
    """Execute only after parent freezes the real accepted P224 configuration."""
    ambiguity = AMBIGUITY if ambiguity_guard is None else ambiguity_guard
    ambiguity_sha = AMBIGUITY_SHA if ambiguity_guard_sha256 is None else ambiguity_guard_sha256
    status = AMBIGUITY_STATUS if ambiguity_status is None else ambiguity_status
    require((ambiguity, ambiguity_sha, status) == (AMBIGUITY, AMBIGUITY_SHA, AMBIGUITY_STATUS),
            'canonical frozen P224 endpoint tuple; no alternate branch authority')
    require(type(ambiguity) is str and type(status) is str and status,
            'P224 actual accepted guard path/SHA/status is not frozen yet')
    pinned(ambiguity, ambiguity_sha)
    before = {EXTENDED: EXTENDED_SHA, LEGACY: LEGACY_SHA, OBSERVER: OBSERVER_SHA,
              GEOMETRIC: GEOMETRIC_SHA, MARGINS: MARGINS_SHA, ambiguity: ambiguity_sha}
    for name, h in before.items():
        pinned(name, h)
    before[SELF] = digest(SELF)
    old13 = literal_table(EXTENDED, 13)
    old10 = literal_table(LEGACY, 10)
    require(all(old13.get(k) == v for k, v in old10.items()), 'all ten original guard expectations retained')
    require(GEOMETRIC not in old13 and ambiguity not in old13 and MARGINS not in old13
            and len({GEOMETRIC, ambiguity, MARGINS}) == 3, 'three distinct new guard sources')
    shared = dict(old13, **{GEOMETRIC: GEOMETRIC_EXPECTED})
    expected_a = dict(shared, **{ambiguity: (status, 145, 858)})
    expected_b = dict(shared, **{MARGINS: MARGINS_EXPECTED})
    require(len(shared) == 14 and len(expected_a) == len(expected_b) == 15, 'actual inherited guard sets')
    # Freeze actual evidence BEFORE either full run. This metadata-only read
    # establishes no guard success and never substitutes for either real branch.
    proper_before = {}
    qualified_before = proper_union(ambiguity, ambiguity_sha, proper_before)
    observed_before = {name: digest(name) for name in set(expected_a) | set(expected_b) | {PROTOCOL}}
    spec = importlib.util.spec_from_file_location('joint_unchanged_full_chain_observer', source(OBSERVER))
    observer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(observer)
    # Two FULL executions. No returned PASS from the first substitutes for any
    # predecessor in the second. The unchanged observer releases slot4 each time.
    a = observer.run(ambiguity, ambiguity_sha, expected_a)
    branch_result(a, expected_a)
    b = observer.run(MARGINS, MARGINS_SHA, expected_b)
    branch_result(b, expected_b)
    for actual, wanted in [(a['canonical_result'], expected_a[ambiguity]), (b['canonical_result'], MARGINS_EXPECTED)]:
        require(type(actual) is dict and actual.get('status') == wanted[0]
                and type(actual.get('combined_modules')) is int and actual['combined_modules'] == wanted[1]
                and type(actual.get('combined_roots')) is int and actual['combined_roots'] == wanted[2]
                and actual.get('new_proper_verified') is True, 'both actual peer endpoints verified full proper cohorts')
    calls, returns, sources = {}, {}, dict(before)
    for initial in [proper_before, observed_before]:
        for name, h in initial.items():
            require(name not in sources or sources[name] == h, 'same before-run source authority')
            sources[name] = h
    for result in [a, b]:
        for kind, merged in [('full_guard_calls', calls), ('full_guard_successful_returns', returns)]:
            for name, n in result[kind].items():
                merged[name] = merged.get(name, 0) + n
        for name, h in result['guard_source_sha256'].items():
            require(name not in sources or sources[name] == h, 'same actual source across independent branches')
            sources[name] = h
    require(len(calls) == len(returns) == 16 and sum(calls.values()) == sum(returns.values()) == 30
            and all(calls[n] == returns[n] == 2 for n in shared)
            and calls[ambiguity] == returns[ambiguity] == calls[MARGINS] == returns[MARGINS] == 1,
            'honest actual merged multiplicities: shared14 twice and peer endpoints once')
    observed_guards = {n: h for n, h in sources.items() if n in set(calls) | {PROTOCOL}}
    qualified = proper_union(ambiguity, ambiguity_sha, sources)
    require(qualified == qualified_before, 'identical actual qualified proper union before and after both branches')
    require(all(digest(n) == h for n, h in sources.items()), 'all observed source/proper union bindings unchanged')
    actual_counts = count(qualified)
    canonical = dict(status='PASS_OWNED_JOINT_PROOF_SOURCES', combined_modules=actual_counts['modules'],
                     combined_roots=actual_counts['roots'], documentary_artifacts=actual_counts['documentary_artifacts'],
                     new_proper_verified=True, qualified_owner_root_union_verified=True,
                     new_modules_after_P217=len(qualified['new_owners_after_P217']),
                     new_roots_after_P217=len(qualified['new_roots_after_P217']),
                     new_documentary_artifacts_after_P217=len(qualified['new_documentary_artifacts_after_P217']),
                     primary_numerical_source_check_included=False, global_Theory_import_or_axiom_audit_performed=False,
                     scientific_reconstruction_performed=False, full_goal_complete=False)
    return dict(status='PASS_JOINT_MONITORED_PROOF_SOURCE_CHAIN', canonical_result=canonical,
                branch_results={'ambiguity': a, 'margins': b}, full_guard_calls=calls,
                full_guard_successful_returns=returns, actual_guard_calls_total=sum(calls.values()),
                P119_required_proper_calls=a['P119_required_proper_calls'] + b['P119_required_proper_calls'],
                P119_successful_proper_returns=a['P119_successful_proper_returns'] + b['P119_successful_proper_returns'],
                tracked_code_object_counts_by_branch={n: r['tracked_code_object_count'] for n, r in [('ambiguity', a), ('margins', b)]},
                guard_source_sha256=observed_guards, wrapper_source_sha256=before,
                source_sha256=sources, qualified_proper_union=qualified,
                historical_guard_expectations_retained=10, extended_guard_expectations_retained=13,
                shared_guard_paths=14, distinct_guard_paths=16, predecessor_success_cache_used=False,
                canonical_endpoint_overrides_only=True, proper_evidence_frozen_before_both_branches=True,
                qualified_union_unchanged_across_both_branches=True,
                observer_sha256=OBSERVER_SHA, observer_implementation_unchanged=True,
                primary_numerical_source_check_included=False, global_Theory_import_or_axiom_audit_performed=False,
                scientific_reconstruction_performed=False, full_goal_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
