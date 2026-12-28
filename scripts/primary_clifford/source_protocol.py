"""Durable source/AST/proper-proof ownership checks; no raw helper execution."""
from pathlib import Path
import ast
import hashlib
import json
import re
import math

ROOT=Path(__file__).resolve().parents[2]
CONSTRUCTION='docs/sources/P116_PRIMARY_CLIFFORD_CONSTRUCTION.json'
PROMOTION='docs/sources/P119_CLIFFORD_PROMOTION.json'
SELECTION='docs/sources/P119_CLIFFORD_SOURCE_SELECTION.json'
BUILD='review/execution/P119_OWNED_BUILD_CHECK.json'
ALLOWED={'propext','Classical.choice','Quot.sound'}
SELECTION_SHA='6eb0aaf934d9fb47ebaef15767b16b916fb4f316ec4b254e35a5e90bee16445d'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def unique_pairs(pairs):
    value={}
    for name,entry in pairs:
        if name in value:raise ValueError('duplicate documentary JSON key')
        value[name]=entry
    return value


def documentary_float(text):
    value=float(text)
    if not math.isfinite(value):raise ValueError('nonfinite documentary scalar')
    return value


def reject_constant(text):
    raise ValueError('nonfinite documentary constant '+text)


def read(name):
    return json.loads(safe(name).read_text(),object_pairs_hook=unique_pairs,
                      parse_float=documentary_float,parse_constant=reject_constant)


def safe(name):
    if type(name) is not str or Path(name).is_absolute() or '..' in Path(name).parts or '.lake' in Path(name).parts:
        raise ValueError('immutable repository-relative path required')
    path=ROOT/name
    if not path.is_file():raise ValueError('missing local source '+name)
    resolved=path.resolve()
    if not resolved.is_relative_to(ROOT) or '.lake' in resolved.relative_to(ROOT).parts:
        raise ValueError('resolved source escapes immutable repository boundary')
    return path


def verify(bindings):
    for name,digest in bindings.items():
        if type(digest) is not str or sha(safe(name))!=digest:
            raise ValueError('source binding '+name)


def definitions(path,replacements=()):
    text=Path(path).read_text()
    for old,new in replacements:text=text.replace(old,new)
    return {node.name:hashlib.sha256(ast.dump(node,annotate_fields=True,
            include_attributes=False).encode()).hexdigest()
        for node in ast.parse(text).body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}


def numerical_sources():
    cfg=read(CONSTRUCTION)
    if cfg['schema']!='p116-owned-primary-clifford-construction-v1':raise ValueError('construction version')
    verify(cfg['frozen_archival_sources'])
    verify(cfg['owned_source_sha256'])
    for row in cfg['arithmetic_relocations']:
        before=definitions(safe(row['source']))
        after=definitions(safe(row['target']),row['reverse_literal_path_relocations'])
        for name,digest in row['unchanged_declarations'].items():
            if before.get(name)!=digest or after.get(name)!=digest:
                raise ValueError('changed arithmetic body '+row['target']+':'+name)
    names={CONSTRUCTION}|set(cfg['frozen_archival_sources'])|set(cfg['owned_source_sha256'])
    for row in cfg['arithmetic_relocations']:names.update([row['source'],row['target']])
    for name in names:safe(name)
    return names


def relocated_lean(source,manifest):
    text=safe(source).read_text()
    for old,new in manifest['namespace_map'].items():text=text.replace(old,new)
    mapping=manifest['import_module_map']
    lines=[]
    for line in text.splitlines(keepends=True):
        if line.startswith('import '):
            ending='\n' if line.endswith('\n') else ''
            line='import '+' '.join(mapping.get(token,token) for token in line.strip()[7:].split())+ending
        lines.append(line)
    return ''.join(lines)


def imports(path):
    # The selected source corpus uses ordinary import commands. Strip nested
    # Lean block and line comments before scanning; never inspect build caches.
    text=Path(path).read_text();clean=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2;continue
        if depth and text.startswith('-/',i):depth-=1;i+=2;continue
        if depth:
            if text[i]=='\n':clean.append('\n')
            i+=1;continue
        if text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j;continue
        clean.append(text[i]);i+=1
    return [token for line in ''.join(clean).splitlines() if line.strip().startswith('import ')
            for token in line.strip()[7:].split()]


def repository_closure(starts,raw_modules):
    closure=set();pending=list(starts)
    vendors=[p for p in (ROOT/'lean/vendor').iterdir() if p.is_dir()]
    external={'Mathlib','Lean','Std','Batteries','Aesop','Qq','ImportGraph','ProofWidgets','Cli','Plausible','LeanSearchClient'}
    while pending:
        name=pending.pop()
        if name in closure:continue
        path=safe(name);closure.add(name)
        for module in imports(path):
            if module in raw_modules:
                pending.append(raw_modules[module]);continue
            suffix=Path(module.replace('.','/')).with_suffix('.lean')
            candidates=[p for p in [ROOT/'lean'/suffix]+[v/suffix for v in vendors] if p.is_file()]
            if len(candidates)>1:raise ValueError('ambiguous repository import '+module)
            if candidates:pending.append(str(candidates[0].relative_to(ROOT)))
            elif module.split('.')[0] not in external:raise ValueError('unresolved repository import '+module)
    return closure


def printed_axioms(path):
    text=Path(path).read_text();found={}
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
    rows += [(name,'') for name in re.findall(r"'([^']+)' does not depend on any axioms",text)]
    for name,body in rows:
        axioms={term.strip() for term in body.split(',') if term.strip()}
        if not axioms<=ALLOWED or (name in found and found[name]!=axioms):
            raise ValueError('nonstandard or inconsistent printed axiom replay')
        found[name]=axioms
    return found


def selected_raw_evidence(selection,manifest):
    if sha(safe(SELECTION))!=SELECTION_SHA:raise ValueError('exact independently reviewed proof selection')
    if selection['import_module_map']!=manifest['import_module_map'] or selection['namespace_map']!=manifest['namespace_map']:
        raise ValueError('reviewed literal import/namespace maps')
    leaves=selection['leaves']
    if len(leaves)!=17 or len({r['raw_module'] for r in leaves})!=17:raise ValueError('exact17 selected raw leaves')
    by_raw={row['raw_module']:row for row in manifest['files']}
    if set(by_raw)!={row['raw_module'] for row in leaves}:raise ValueError('selection/ownership raw map')
    names=set()
    for leaf in leaves:
        owner=by_raw[leaf['raw_module']]
        if (leaf['source'],leaf['source_sha256'],leaf['owned_module'],leaf['receipt'],leaf['receipt_sha256'])!=(
            owner['source'],owner['source_sha256'],owner['owned_module'],owner['source_receipt'],owner['source_receipt_sha256']):
            raise ValueError('selected literal raw/owned/receipt row')
        if sha(safe(leaf['receipt']))!=leaf['receipt_sha256']:raise ValueError('raw receipt binding')
        raw=read(leaf['receipt'])
        if raw['status']!='PASS' or type(raw['terminal_exit_code']) is not int or raw['terminal_exit_code']!=0 or raw['bindings_stable'] is not True:
            raise ValueError('actual stable raw observed terminal')
        if raw['source']!=leaf['source'] or raw['source_sha256']!=leaf['source_sha256'] or sha(safe(raw['source']))!=raw['source_sha256']:
            raise ValueError('raw source receipt')
        if raw['snapshot']!=owner['raw_snapshot'] or raw['snapshot_sha256']!=owner['raw_snapshot_sha256'] or sha(safe(raw['snapshot']))!=raw['snapshot_sha256']:
            raise ValueError('actual raw snapshot receipt')
        if safe(raw['source']).read_bytes()!=safe(raw['snapshot']).read_bytes():raise ValueError('raw source/snapshot equality')
        if raw['log']!=owner['raw_log'] or raw['log_sha256']!=owner['raw_log_sha256'] or sha(safe(raw['log']))!=raw['log_sha256']:
            raise ValueError('actual raw terminal log')
        queries=leaf['queried_roots']
        if raw['queried_roots']!=queries or owner['raw_queried_roots']!=queries or set(raw['expected_roots'])!=set(queries) or len(raw['expected_roots'])!=len(queries) or raw['queried_root_count']!=len(queries):
            raise ValueError('raw exact source/query/root receipt')
        printed=printed_axioms(safe(raw['log']))
        if any(not set(a)<=ALLOWED or printed.get(n)!=set(a) for n,a in queries.items()):
            raise ValueError('actual raw standard-three log return')
        verify(raw['source_bindings']);names.update(raw['source_bindings'])
        names.update([leaf['receipt'],raw['source'],raw['snapshot'],raw['log']])
        closure=repository_closure([raw['source']],{r['raw_module']:r['source'] for r in leaves})
        if not closure<=set(raw['source_bindings']):raise ValueError('raw receipt omits actual imported source')
    verify(selection['frozen_evidence']);names.update(selection['frozen_evidence'])
    if any(manifest['frozen_evidence'].get(n)!=h for n,h in selection['frozen_evidence'].items()):
        raise ValueError('manifest omits selected frozen evidence')
    return names


def proper_sources(require=True):
    available=all((ROOT/name).is_file() for name in [PROMOTION,SELECTION,BUILD])
    if not available:
        if require:raise ValueError('P119 proper owned gate pending; sources-only is not proof acceptance')
        return set(),False
    m,b=read(PROMOTION),read(BUILD)
    selection=read(SELECTION)
    selected_names=selected_raw_evidence(selection,m)
    if any(type(owner.get(key)) is not int for owner,key in [(m,'module_count'),(m,'curated_root_count'),(b,'module_count'),(b,'queried_root_count')]):
        raise ValueError('typed proper module/root counts')
    if (m.get('module_count'),m.get('curated_root_count'),b.get('module_count'),
        b.get('queried_root_count'))!=(17,91,17,91):raise ValueError('exact17 proof owners/91 roots')
    if b['status']!='PASS' or b['source_edits_during_build'] is not False or b['exception'] is not None:
        raise ValueError('actual stable proper owned terminal required')
    if m['mathematical_body_changes'] is not False or m['canonical_validator_requires_private_exports_or_sibling_paths'] is not False:
        raise ValueError('exact standalone mathematical ownership required')
    if m['source_selection']!=SELECTION or m['source_selection_sha256']!=sha(safe(SELECTION)):
        raise ValueError('exact selected proof configuration')
    if m['staging_script_sha256']!=sha(safe(m['staging_script'])):
        raise ValueError('proper staging controller binding')
    if b['staging_script_sha256']!=m['staging_script_sha256']:
        raise ValueError('actual proper controller hash chain')
    if b['promotion_manifest_sha256']!=sha(safe(PROMOTION)):
        raise ValueError('proper report/promotion binding')
    rows=m['files']
    if len(rows)!=17 or len({r['target'] for r in rows})!=17:raise ValueError('seventeen distinct owners')
    roots={};names={PROMOTION,SELECTION,BUILD,m['staging_script']}|selected_names
    verify(b['frozen_source_bindings']);names.update(b['frozen_source_bindings'])
    before_roles={
        'review/execution/P119_STAGE_v01_snapshot.py':m['staging_script'],
        'review/execution/P119_SELECTION_v01_snapshot.json':SELECTION,
        'review/execution/P119_PROMOTION_v01_snapshot.json':PROMOTION}
    if set(b['before_run_snapshots'])!=set(before_roles):raise ValueError('exact three proper before-run copies')
    verify(b['before_run_snapshots']);names.update(b['before_run_snapshots'])
    if any(safe(snapshot).read_bytes()!=safe(source).read_bytes() for snapshot,source in before_roles.items()):
        raise ValueError('proper before-run copies must equal selected controller/config')
    for row in rows:
        source,target=row['source'],row['target']
        if target!='lean/'+row['owned_module'].replace('.','/')+'.lean':
            raise ValueError('owned source must be the actual module path')
        if sha(safe(source))!=row['source_sha256'] or sha(safe(target))!=row['target_sha256']:
            raise ValueError('proof source ownership')
        if safe(target).read_text()!=relocated_lean(source,m):raise ValueError('proof body relocation')
        if set(roots)&set(row['owned_queried_roots']):raise ValueError('duplicate proof root')
        queries=[]
        for token in re.findall(r'^#print axioms (\S+)\s*$',safe(target).read_text(),re.M):
            matches=[name for name in row['owned_queried_roots'] if name==token or name.endswith('.'+token)]
            if len(matches)!=1:raise ValueError('unrecognized/ambiguous source axiom query')
            queries.append(matches[0])
        if len(queries)!=len(set(queries)) or set(queries)!=set(row['owned_queried_roots']):
            raise ValueError('exact curated source axiom query map')
        roots.update(row['owned_queried_roots']);names.update([source,target])
    if len(roots)!=91 or any(not set(a)<=ALLOWED for a in roots.values()):raise ValueError('91 standard-three queried roots')
    if len(b['modules'])!=17:raise ValueError('every proper module needs its actual terminal')
    checked={};artifact_count=0
    by_module={row['owned_module']:row for row in rows}
    if len(by_module)!=17:raise ValueError('distinct proper module names')
    seen_modules=set()
    for row in b['modules']:
        module=row['module']
        if module not in by_module or module in seen_modules:raise ValueError('proper module coverage')
        seen_modules.add(module)
        owner=by_module[module]
        if row['source']!=owner['target'] or row['source_sha256']!=owner['target_sha256']:
            raise ValueError('proper terminal actual source binding')
        stem=module.replace('.','/')
        exact_artifacts={'lean/.lake/build/lib/lean/'+stem+suffix for suffix in ['.olean','.ilean','.trace']}
        exact_artifacts.update('lean/.lake/build/ir/'+stem+suffix for suffix in ['.c','.setup.json'])
        if set(row['lake_artifacts'])!=exact_artifacts or any(type(digest) is not str or
            re.fullmatch('[0-9a-f]{64}',digest) is None for digest in row['lake_artifacts'].values()):
            raise ValueError('exact module-qualified five documentary artifacts')
        artifact_count+=len(exact_artifacts)
        if any(type(row[key]) is not int for key in ['exit_code','maximum_descendant_compilers_observed','maximum_repo_compilers_observed']) or row['exit_code']!=0 or row['monitor_exception'] is not None or row['maximum_descendant_compilers_observed']>1 or row['maximum_repo_compilers_observed']>2:
            raise ValueError('proper terminal/compiler evidence')
        if not row['compiler_samples'] or any(s['LEAN_NUM_THREADS'] not in
            {'1','process exited before environment sample'} for s in row['compiler_samples']):
            raise ValueError('proper compiler thread evidence')
        if sha(safe(row['log']))!=row['log_sha256']:raise ValueError('proper log binding')
        printed=printed_axioms(safe(row['log']))
        if {n:set(a) for n,a in row['queried_roots'].items()}!={n:set(a) for n,a in owner['owned_queried_roots'].items()} or any(
            printed.get(name)!=set(axioms) for name,axioms in row['queried_roots'].items()):
            raise ValueError('actual proper log/root axiom return')
        if row['command']!=['lake','build','+'+row['module']]:raise ValueError('proper Lake module mechanism')
        checked.update(row['queried_roots']);names.add(row['log'])
        if sha(safe(row['snapshot']))!=row['snapshot_sha256'] or safe(row['snapshot']).read_bytes()!=safe(owner['target']).read_bytes():
            raise ValueError('mandatory proper snapshot/source equality')
        names.add(row['snapshot'])
    if {n:set(a) for n,a in checked.items()}!={n:set(a) for n,a in roots.items()} or seen_modules!=set(by_module) or artifact_count!=85:
        raise ValueError('proper actual17/91/85 coverage')
    raw_modules={row['raw_module']:row['source'] for row in m['files']}
    raw_closure=repository_closure(list(raw_modules.values()),raw_modules)
    owned_closure=repository_closure([row['target'] for row in m['files']],{})
    if len(raw_closure)!=232 or len(owned_closure)!=232:
        raise ValueError('actual selected raw/owned repository import graphs')
    if not raw_closure<=set(selection['frozen_evidence']) or not (raw_closure|owned_closure)<=set(b['frozen_source_bindings']):
        raise ValueError('proper evidence omits actual dependency closure')
    names.update(raw_closure|owned_closure)
    # Mutable cache artifact hashes/private exports in the reports are historical, never read.
    verify(m['frozen_evidence']);names.update(m['frozen_evidence'])
    return names,True


def required_sources(require_proper=True):
    names=numerical_sources()
    proof,_=proper_sources(require_proper);names.update(proof)
    return names


def check_sources(sources_only=False):
    names=numerical_sources()
    proof,complete=proper_sources(not sources_only);names.update(proof)
    return dict(status='PASS_OWNED_PRIMARY_SOURCES' if complete else 'SOURCES_ONLY_PROPER_BUILD_PENDING',
        source_count=len(names),proper_gate_verified=complete,
        scientific_reconstruction_performed=False,full_checkpoint_complete=False,full_goal_complete=False)
