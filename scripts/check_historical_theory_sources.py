#!/usr/bin/env python3
"""Carry frozen proof-source checks across explicit additive configurations.

The legacy guards run unchanged in a temporary source tree. Every mathematical
file is a hard link to today's file; only the two old import prefixes and Lake
configuration are reconstructed. This is historical provenance validation,
not a kernel check of the current assembled theory. The latter runs separately
in the actual workspace, with its complete current configuration.
Four old generation inventories are also retained only after proving that the
current manifests added source listings and left every model artifact unchanged.
"""
import argparse
import ast
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SELECTION = 'docs/sources/P285_CURRENT_NATIVE_LAW_SOURCE_SELECTION.json'
SELECTION_SHA = 'a545e912813ae7b12f24e47f3c9b6ff2e2af902ecfbd67777dfa13beb4aa70ee'
SELF = 'scripts/check_historical_theory_sources.py'
THEORY = 'lean/SixBirdsBH/Theory.lean'
THEORY_PREFIX_SHA = '50578e8ea91b8477446e63b787e5522b4f148831768a94e2533434a894334d20'
CONFIG = {'lean/SixBirdsBH.lean', 'lean/lakefile.toml', THEORY}
MODEL_METADATA = {
    'certificates/small_v1/manifest.json': (
        'review/final_theory/historical_metadata/small_v1_manifest.json',
        '8e4b8132700318ffc9a32f8831c81d44f7ddac088a41384aa1ecc08dc960cfa7'),
    'certificates/physical_v1/manifest.json': (
        'review/final_theory/historical_metadata/physical_v1_manifest.json',
        '670f2e10bc2dd3045b425bb658ca8f34f31b9a944f32f5190185441da9db07d0'),
    'certificates/lifetime_exit_v1/manifest.json': (
        'review/final_theory/historical_metadata/lifetime_exit_v1_manifest.json',
        '7ad35af4b5608cfd5131fc23f1786e323b40f379bd4b5f83f754bf75484833d5'),
    'certificates/thermodynamics_v1/manifest.json': (
        'review/final_theory/historical_metadata/thermodynamics_v1_manifest.json',
        '2deb35dcc072e1bc0835e01800de548b8c8897da42146df4bbd5e84e7fb8d961'),
}
INVENTORY_DOMAINS = {
    'certificates/small_v1/manifest.json': [('src', '*.py', True)],
    'certificates/physical_v1/manifest.json': [('src', '*.py', True)],
    'certificates/lifetime_exit_v1/manifest.json': [
        ('lean/vendor/selfcarried', '*.lean', True),
        ('lean/SixBirdsBH/Singularity', '*.lean', False)],
    'certificates/thermodynamics_v1/manifest.json': [
        ('lean/SixBirdsBH/Thermodynamics', '*.lean', True)],
}
CHAIN_RECEIPT = 'review/final_theory/checks/HISTORICAL_SOURCE_GUARDS_a6.json'
CHAIN_RECEIPT_SHA = '0a8eb942048d63fe3355c7334bd79937ebfefdc7652f8e21b1f7a5681162f2f0'
GUARDS = ('check_circuit_sources.py', 'check_original_circuit_sources.py',
          'check_primary_clifford_sources.py',
          'check_current_native_law_proof_chain.py',
          'check_theory_integration.py', 'check_original_petz_sources.py')
CHAIN = 'check_current_native_law_proof_chain.py'
CHAIN_COUNTS = {'modules': 224, 'roots': 1355, 'documentary_artifacts': 1120}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def source(name):
    p = ROOT/name
    assert (not Path(name).is_absolute() and '..' not in Path(name).parts
            and '.lake' not in Path(name).parts and p.resolve() == p
            and p.is_file()), name
    return p


def historical_configs(pins):
    umbrella = source('lean/SixBirdsBH.lean').read_bytes()
    prefix = b''
    for line in umbrella.splitlines(keepends=True):
        prefix += line
        if sha(prefix) == pins['lean/SixBirdsBH.lean']:
            break
    assert sha(prefix) == pins['lean/SixBirdsBH.lean'], 'unchanged historical umbrella'
    suffix = umbrella[len(prefix):].decode()
    imports = suffix.splitlines()
    assert imports and all(re.fullmatch(r'import SixBirdsBH\.[\w.]+', s)
                           for s in imports), 'only additive owned imports'
    assert len(imports) == len(set(imports)), 'distinct added imports'
    for line in imports:
        source('lean/'+line[7:].replace('.', '/')+'.lean')
    lake = source('lean/lakefile.toml').read_text()
    radial = ('\n[[lean_lib]]\nname = "RadialPrototype"\n'
              'roots = ["P287_RADIAL_EXIT_OPERATIONAL", "P287_RADIAL_EXIT_MESH", '
              '"P287_RADIAL_EXIT_GEOMETRY", "P287_RADIAL_EXIT_LIMIT"]\n'
              'globs = ["P287_RADIAL_EXIT_OPERATIONAL", "P287_RADIAL_EXIT_MESH", '
              '"P287_RADIAL_EXIT_GEOMETRY", "P287_RADIAL_EXIT_LIMIT"]\n')
    assert lake.count(radial) == 1, 'exact separate radial library registration'
    old_lake = lake.replace(radial, '', 1).encode()
    assert sha(old_lake) == pins['lean/lakefile.toml'], 'all old Lake settings retained'
    for mod in ('OPERATIONAL', 'MESH', 'GEOMETRY', 'LIMIT'):
        source('lean/P287_RADIAL_EXIT_'+mod+'.lean')
    theory = source(THEORY).read_bytes()
    theory_prefix = b''.join(theory.splitlines(keepends=True)[:215])
    assert sha(theory_prefix) == THEORY_PREFIX_SHA, 'unchanged historical theory prefix'
    theory_imports = theory[len(theory_prefix):].decode().splitlines()
    assert theory_imports and all(re.fullmatch(r'import SixBirdsBH\.[\w.]+', s)
                                  for s in theory_imports), 'only additive owned theory imports'
    assert len(theory_imports) == len(set(theory_imports)), 'distinct added theory imports'
    for line in theory_imports:
        source('lean/'+line[7:].replace('.', '/')+'.lean')
    return {'lean/SixBirdsBH.lean': prefix, 'lean/lakefile.toml': old_lake,
            THEORY: theory_prefix}, imports


def carry_chain(before, configs):
    """Carry the actual a6 chain phase, never that run's failed overall status.

    The new Theory projection and this wrapper were not inputs of that chain.
    Every other materialized input and every actually returned consumed-source
    pin must still agree. The two pinned origin artifacts join the current
    source freeze and are therefore also frozen by the assembled kernel audit.
    """
    raw = source(CHAIN_RECEIPT).read_bytes()
    assert sha(raw) == CHAIN_RECEIPT_SHA, 'immutable actual chain-phase receipt'
    origin = json.loads(raw)
    assert origin['checks_pass'] is False, 'preserve original later integration failure'
    assert origin['workspace_inputs_unchanged'] is True
    assert origin['compiler_invocations'] == 0
    assert len(origin['historical_checks']) == 5
    assert all(row['exit_code'] == 0 for row in origin['historical_checks'][:4])
    assert origin['historical_checks'][4]['exit_code'] != 0
    previous = origin['source_sha256']
    extras = {CHAIN_RECEIPT, origin['log']} | {row[0] for row in MODEL_METADATA.values()}
    def same_origin(name, digest):
        old = origin['historical_configuration_sha256'].get(name, digest)
        current = sha(configs[name]) if name in configs else before.get(name)
        return current == old
    if (set(before) != set(previous) | extras or
            any(not same_origin(n, h) for n, h in previous.items() if n not in {SELF, THEORY})):
        changed = [n for n, h in previous.items() if n not in {SELF, THEORY}
                   and not same_origin(n, h)]
        print('HISTORICAL_SOURCE_CONTEXT: prior phase cannot carry: '+str({
            'changed': changed[:5], 'added': sorted(set(before)-(set(previous)|extras))[:5],
            'missing': sorted((set(previous)|extras)-set(before))[:5]}), flush=True)
        return None
    assert all(sha(configs[n]) == h for n, h in
               origin['historical_configuration_sha256'].items()), 'same original chain context'
    log = source(origin['log']).read_bytes()
    assert sha(log) == origin['log_sha256'], 'actual original chain log'
    marker = ('GUARD '+CHAIN+'\n').encode()
    assert log.count(marker) == 1
    block = log.split(marker, 1)[1].split(b'GUARD check_theory_integration.py\n', 1)[0]
    assert block.endswith(b'\n')
    output = block[:-1]
    row = origin['historical_checks'][3]
    assert row['guard'] == 'scripts/'+CHAIN and sha(output) == row['output_sha256']
    actual = json.loads(output)
    assert actual['status'] == 'PASS_CURRENT_NATIVE_LAW_MONITORED_PROOF_SOURCE_CHAIN'
    assert actual['combined_counts'] == CHAIN_COUNTS
    assert actual['actual_guard_calls_total'] == 35 and actual['distinct_guard_paths'] == 21
    assert actual['predecessor_success_cache_used'] is False
    assert THEORY not in actual['source_sha256'] and SELF not in actual['source_sha256']
    for name, digest in actual['source_sha256'].items():
        expected = sha(configs[name]) if name in configs else before[name]
        assert digest == expected, ('carried actual chain input', name)
    return output, {'receipt': CHAIN_RECEIPT, 'receipt_sha256': CHAIN_RECEIPT_SHA,
                    'log': origin['log'], 'log_sha256': origin['log_sha256'],
                    'actual_original_output_sha256': row['output_sha256'],
                    'actual_original_guard_calls': 35,
                    'new_chain_guard_calls': 0,
                    'later_failed_guard_not_carried': 'scripts/check_theory_integration.py'}


def historical_model_metadata():
    """Preserve exact old manifests when only their source inventory grew.

    Artifact hashes and every original source entry are identical. New entries
    must be actual current sources; a regenerated inventory is exactly its
    declared source directories plus the original fixed inputs. No model result
    is projected.
    """
    result = {}
    for name, (archive, digest) in MODEL_METADATA.items():
        old_raw = source(archive).read_bytes()
        assert sha(old_raw) == digest, ('exact historical inventory', name)
        old = json.loads(old_raw)
        raw = source(name).read_bytes()
        actual = json.loads(raw)
        assert raw == (json.dumps(actual, indent=2, sort_keys=True)+'\n').encode()
        assert set(actual) == set(old) and {'sources', 'artifacts'} <= set(old)
        assert {k: v for k, v in actual.items() if k != 'sources'} == {
            k: v for k, v in old.items() if k != 'sources'}, ('unchanged model artifacts and metadata', name)
        assert set(old['sources']) <= set(actual['sources'])
        assert all(actual['sources'][n] == h for n, h in old['sources'].items())
        assert all(sha(source(n).read_bytes()) == h for n, h in actual['sources'].items())
        assert all(sha(source(n).read_bytes()) == h for n, h in actual['artifacts'].items())
        if raw != old_raw:
            domain = set()
            for folder, pattern, recursive in INVENTORY_DOMAINS[name]:
                directory = ROOT/folder
                entries = directory.rglob(pattern) if recursive else directory.glob(pattern)
                domain.update(str(p.relative_to(ROOT)) for p in entries)
            fixed = set(old['sources']) - domain
            assert set(actual['sources']) == domain | fixed, ('exact current inventory', name)
        result[name] = old_raw
    return result


@contextmanager
def passed_model_context(writable_files):
    """Stage an unchanged numerical family at an already passed source epoch.

    This does not assert a new whole-source gate or a kernel audit. Every input
    of that epoch is rehashed; the selected model's own unchanged source guard
    still runs in the view. Only its two output files are writable copies.
    """
    configs, _ = historical_configs(json.loads(source(SELECTION).read_text())['frozen_evidence'])
    configs.update(historical_model_metadata())
    candidates = sorted((ROOT/'review/final_theory/checks').glob('HISTORICAL_SOURCE_GUARDS_a*.json'),
                        key=lambda p: int(p.stem.rsplit('_a', 1)[1]), reverse=True)
    selected = None
    for path in candidates:
        receipt = json.loads(path.read_text())
        if (receipt.get('checks_pass') is True
                and receipt.get('source_sha256', {}).get(SELF) == sha(source(SELF).read_bytes())
                and receipt.get('historical_projection_sha256') == {n: sha(v) for n, v in configs.items()}
                and [r['guard'] for r in receipt['historical_checks']] == ['scripts/'+n for n in GUARDS]
                and all(r['exit_code'] == 0 for r in receipt['historical_checks'])
                and sha(source(receipt['log']).read_bytes()) == receipt['log_sha256']):
            selected = path, receipt
            break
    assert selected is not None, 'run the current source gate before the numerical family'
    receipt_path, receipt = selected
    before = receipt['source_sha256']
    assert all(sha(source(n).read_bytes()) == h for n, h in before.items())
    with tempfile.TemporaryDirectory(prefix='.historical-model-', dir=ROOT/'review/final_theory') as directory:
        view = Path(directory)
        for name in sorted(set(before) | set(writable_files)):
            target = view/name
            target.parent.mkdir(parents=True, exist_ok=True)
            if name in configs:
                target.write_bytes(configs[name])
            elif name in writable_files:
                if (ROOT/name).exists():
                    target.write_bytes(source(name).read_bytes())
            else:
                os.link(source(name), target)
        assert not (view/'lean/.lake').exists(), 'numerical view has no compiler cache'
        yield view, str(receipt_path.relative_to(ROOT)), sha(receipt_path.read_bytes())
    assert all(sha(source(n).read_bytes()) == h for n, h in before.items()), 'model view altered actual inputs'


def referenced_files(value, paths):
    """Add literal repository files mentioned in the newer Petz selection."""
    if isinstance(value, dict):
        for k, v in value.items():
            referenced_files(k, paths)
            referenced_files(v, paths)
    elif isinstance(value, list):
        for v in value:
            referenced_files(v, paths)
    elif (isinstance(value, str) and '/' in value and len(value) < 512
          and re.fullmatch(r'[A-Za-z0-9_.+/@-]+', value)
          and all(len(part.encode()) <= 255 for part in Path(value).parts)
          and '\n' not in value and not Path(value).is_absolute()
          and '..' not in Path(value).parts and '.lake' not in Path(value).parts):
        if (ROOT/value).is_file():
            source(value)
            paths.add(value)


def check(reuse_unchanged=False):
    selection_raw = source(SELECTION).read_bytes()
    assert sha(selection_raw) == SELECTION_SHA, 'frozen historical source authority'
    selection = json.loads(selection_raw)
    pins = selection['frozen_evidence']
    configs, added_imports = historical_configs(pins)
    configs.update(historical_model_metadata())
    for name, digest in pins.items():
        raw = source(name).read_bytes()
        assert sha(configs.get(name, raw)) == digest, name
    paths = set(pins) | {SELECTION}
    paths.update(row[0] for row in MODEL_METADATA.values())
    chain_origin_raw = source(CHAIN_RECEIPT).read_bytes()
    assert sha(chain_origin_raw) == CHAIN_RECEIPT_SHA, 'actual passed chain phase authority'
    paths.update({CHAIN_RECEIPT, json.loads(chain_origin_raw)['log']})
    for folder, pattern in [('lean/SixBirdsBH', '*.lean'), ('lean/vendor', '*.lean'),
                            ('scripts', '*.py'), ('src', '*.py'),
                            ('review/execution', '*.py')]:
        paths.update(str(p.relative_to(ROOT)) for p in (ROOT/folder).rglob(pattern))
    paths.update(str(p.relative_to(ROOT)) for p in (ROOT/'lean').glob('*.lean'))
    petz = 'docs/sources/P2_PETZ_CANONICAL_SOURCE_SELECTION_v01.json'
    paths.add(petz)
    referenced_files(json.loads(source(petz).read_text()), paths)
    paths.update('scripts/'+name for name in GUARDS)
    # The direct P94/P98 guards consume older proper snapshots that the later
    # P285 union need not open. Add exactly those selections and terminals.
    # There is deliberately no recursive crawl through unrelated past attempts.
    documents = []
    for packet in ('P94_CIRCUIT', 'P98_ORIGINAL_CIRCUIT_RETURN', 'P119_CLIFFORD'):
        name = 'docs/sources/'+packet+'_SOURCE_SELECTION.json'
        paths.add(name)
        document = json.loads(source(name).read_text())
        documents.append(document)
        documents.extend(json.loads(source(row['receipt']).read_text())
                         for row in document['leaves'])
    for name in ('docs/sources/P94_CIRCUIT_PROMOTION.json',
                 'docs/sources/P98_ORIGINAL_CIRCUIT_RETURN_PROMOTION.json',
                 'docs/sources/P116_PRIMARY_CLIFFORD_CONSTRUCTION.json',
                 'docs/sources/P119_CLIFFORD_PROMOTION.json',
                 'review/execution/P94_OWNED_BUILD_CHECK.json',
                 'review/execution/P98_OWNED_BUILD_CHECK.json',
                 'review/execution/P119_OWNED_BUILD_CHECK.json'):
        paths.add(name)
        documents.append(json.loads(source(name).read_text()))
    for document in documents:
        referenced_files(document, paths)
    guard_sources = {n for n in paths if n.startswith('scripts/') and
                     (n.endswith('_sources.py') or n.endswith('_proof_chain.py'))}
    guard_sources.update('scripts/'+name for name in GUARDS)
    guard_sources.add('scripts/primary_clifford/source_protocol.py')
    references = set()
    for name in sorted(guard_sources):
        for node in ast.walk(ast.parse(source(name).read_text())):
            if isinstance(node, ast.Constant):
                referenced_files(node.value, references)
    paths.update(references)
    for name in sorted(references):
        if name.endswith(('_OWNED_BUILD_CHECK.json', '_PROMOTION.json')):
            referenced_files(json.loads(source(name).read_text()), paths)
    # Proper approvals can add a second layer of frozen review/snapshot data.
    # Follow only newly required JSON in the actual legacy P85--P285 families;
    # never expand live backlogs or the later campaign's attempt history.
    visited = set(pins)
    queue = [n for n in paths if n not in visited and n.endswith('.json')]
    hash_only_non_json = []
    while queue:
        name = queue.pop()
        if name in visited:
            continue
        visited.add(name)
        match = re.match(r'P(\d+)_', Path(name).name)
        if match is None or not 85 <= int(match[1]) <= 285:
            continue
        found = set()
        try:
            document = json.loads(source(name).read_text())
        except json.JSONDecodeError:
            # Failed-attempt output can be an immutable hash-only dependency.
            # The unchanged guard still decides whether this file must parse;
            # discovery itself does not grant it any validation/acceptance.
            hash_only_non_json.append(name)
            continue
        referenced_files(document, found)
        paths.update(found)
        queue.extend(n for n in found if n not in visited and n.endswith('.json'))
    print(f'HISTORICAL_SOURCE_CONTEXT: {len(paths)} bounded current source/evidence files',
          flush=True)
    before = {name: sha(source(name).read_bytes()) for name in sorted(paths)}
    carried = carry_chain(before, configs) if reuse_unchanged else None
    checks = []
    output_dir = ROOT/'review/final_theory/checks'
    output_dir.mkdir(parents=True, exist_ok=True)
    if reuse_unchanged:
        previous = sorted(output_dir.glob('HISTORICAL_SOURCE_GUARDS_a*.json'),
                          key=lambda p: int(p.stem.rsplit('_a', 1)[1]), reverse=True)
        for receipt_path in previous:
            candidate = json.loads(receipt_path.read_text())
            if (candidate.get('checks_pass') is True
                    and candidate.get('source_sha256') == before
                    and candidate.get('actual_added_imports') == added_imports
                    and candidate.get('historical_projection_sha256') ==
                        {n: sha(v) for n, v in configs.items()}
                    and candidate.get('legacy_chain_summary', {}).get('combined_counts') == CHAIN_COUNTS
                    and candidate.get('legacy_chain_summary', {}).get('actual_guard_calls_total') == 35
                    and candidate.get('legacy_chain_summary', {}).get('distinct_guard_paths') == 21
                    and candidate.get('legacy_chain_summary', {}).get('predecessor_success_cache_used') is False
                    and candidate.get('historical_checks') and
                        [row['guard'] for row in candidate['historical_checks']] ==
                        ['scripts/'+n for n in GUARDS]
                    and all(row['exit_code'] == 0 for row in candidate['historical_checks'])
                    and sha(source(candidate['log']).read_bytes()) == candidate['log_sha256']):
                print('HISTORICAL_SOURCE_CONTEXT: carry actual passed checks; '
                      'every current source/configuration byte unchanged', flush=True)
                return dict(candidate, receipt=str(receipt_path.relative_to(ROOT)),
                            receipt_sha256=sha(receipt_path.read_bytes()),
                            historical_guards_reexecuted_this_call=False)
    attempt = 1
    while (output_dir/f'HISTORICAL_SOURCE_GUARDS_a{attempt}.log').exists():
        attempt += 1
    stem = output_dir/f'HISTORICAL_SOURCE_GUARDS_a{attempt}'
    log_path = stem.with_suffix('.log')
    chain_summary = None
    with tempfile.TemporaryDirectory(prefix='.historical-context-',
                                     dir=ROOT/'review/final_theory') as tmp:
        view = Path(tmp)
        for name in sorted(paths):
            target = view/name
            target.parent.mkdir(parents=True, exist_ok=True)
            if name in configs:
                target.write_bytes(configs[name])
            else:
                os.link(source(name), target)
        assert not (view/'lean/.lake').exists(), 'no historical build cache'
        with log_path.open('wb') as log:
            for guard in GUARDS:
                command = ['python3', '-B', 'scripts/'+guard]
                if guard == CHAIN and carried is not None:
                    output = carried[0]
                    exit_code, executed = 0, False
                    log.write(('CARRIED_ACTUAL_PHASE_FROM '+CHAIN_RECEIPT+'\n').encode())
                else:
                    result = subprocess.run(command, cwd=view, stdout=subprocess.PIPE,
                                            stderr=subprocess.STDOUT)
                    output, exit_code, executed = result.stdout, result.returncode, True
                log.write(('GUARD '+guard+'\n').encode()+output+b'\n')
                log.flush()
                checks.append({'guard': 'scripts/'+guard, 'exit_code': exit_code,
                               'output_sha256': sha(output), 'executed_in_this_run': executed})
                detail = str(exit_code) if executed else 'carry actual a6 pass; zero new chain calls'
                print(f'HISTORICAL_SOURCE_CONTEXT: {guard}: {detail}', flush=True)
                if exit_code:
                    print(output.decode(errors='replace')[-3500:], flush=True)
                    break
                if guard == CHAIN:
                    actual = json.loads(output)
                    assert actual['status'] == 'PASS_CURRENT_NATIVE_LAW_MONITORED_PROOF_SOURCE_CHAIN'
                    assert actual['actual_guard_calls_total'] == 35
                    assert actual['distinct_guard_paths'] == 21
                    assert actual['combined_counts'] == CHAIN_COUNTS
                    assert actual['predecessor_success_cache_used'] is False
                    for name, digest in actual['source_sha256'].items():
                        assert name in before, ('unmaterialized chain input', name)
                        expected = sha(configs[name]) if name in configs else before[name]
                        assert digest == expected, ('chain input binding', name)
                    chain_summary = {k: actual[k] for k in
                        ('status', 'actual_guard_calls_total', 'distinct_guard_paths',
                         'combined_counts', 'predecessor_success_cache_used')}
    after = {name: sha(source(name).read_bytes()) for name in before}
    assert before == after, 'actual workspace inputs changed during historical checks'
    receipt = {'schema': 'bh-historical-source-context-v1',
               'checks_pass': len(checks) == len(GUARDS) and
                              all(c['exit_code'] == 0 for c in checks),
               'historical_checks': checks, 'source_sha256': before,
               'legacy_chain_summary': chain_summary,
               'carried_chain_evidence': carried[1] if carried is not None else None,
               'chain_guard_reexecuted_this_run': carried is None,
               'hash_only_non_json_discovery_inputs': sorted(hash_only_non_json),
               'historical_projection_sha256': {n: sha(v) for n, v in configs.items()},
               'historical_configuration_sha256': {n: sha(configs[n]) for n in CONFIG},
               'historical_metadata_sha256': {n: sha(configs[n]) for n in MODEL_METADATA},
               'actual_configuration_sha256': {n: before[n] for n in CONFIG},
               'actual_added_imports': added_imports,
               'actual_added_theory_imports': source(THEORY).read_bytes()[len(configs[THEORY]):].decode().splitlines(),
               'all_other_files_hard_linked_to_current_workspace': True,
               'workspace_inputs_unchanged': True, 'compiler_invocations': 0,
               'current_assembled_kernel_audit_required_separately': True,
               'log': str(log_path.relative_to(ROOT)), 'log_sha256': sha(log_path.read_bytes()),
               'full_goal_complete': False}
    stem.with_suffix('.json').write_text(
        json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    assert receipt['checks_pass'], 'historical source-context guard failure'
    return dict(receipt, receipt=str(stem.with_suffix('.json').relative_to(ROOT)),
                receipt_sha256=sha(stem.with_suffix('.json').read_bytes()),
                historical_guards_reexecuted_this_call=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-unchanged', action='store_true',
                        help='Carry one actual passed run only when every input byte matches.')
    args = parser.parse_args()
    result = check(args.reuse_unchanged)
    print('SOURCE_CONTEXT_RECEIPT: '+result['receipt'])


if __name__ == '__main__':
    main()
