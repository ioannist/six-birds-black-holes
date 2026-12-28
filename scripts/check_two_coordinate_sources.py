#!/usr/bin/env python3
"""Independently verify five owned B.4 leaves and exact numeric ownership.

Only immutable in-repo source/log/receipt bytes are reopened. Historical private
exports/cache hashes remain documentary fields; raw review code is never run.
"""
import ast
import hashlib
import re
from pathlib import Path
from check_two_coordinate_models import (ROOT,PROMOTION,BUILD,TOY,CHECKER,EXPECTED_PAIRS,
    promotion,required_sources,read_authority_json)
STANDARD={'propext','Classical.choice','Quot.sound'}
NAMESPACES={'SixBirdsBH.Exploration.TwoCoordinate':'SixBirdsBH.Recovery.TwoCoordinate'}
MARKER='# P83 metadata-only expected-value adapter; original scientific functions remain verbatim.'

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def checked(name,digest):
    if type(name) is not str or Path(name).is_absolute() or '..' in Path(name).parts or name.startswith('lean/.lake/'):
        raise ValueError('immutable repo-relative source evidence only')
    path=ROOT/name
    if type(digest) is not str or re.fullmatch('[0-9a-f]{64}',digest) is None or sha(path)!=digest:
        raise ValueError('changed frozen source: '+name)
    return path

def actual_roots(log):
    if re.search(r'error:|sorryAx|Lean.ofReduceBool',log):raise ValueError('unaccepted kernel log')
    out={}
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S)
    entries.extend((name,'') for name in re.findall(r"'([^']+)' does not depend on any axioms",log))
    for name,body in entries:
        xs=[s.strip() for s in body.split(',') if s.strip()]
        if not set(xs)<=STANDARD:raise ValueError('nonstandard dependency '+name)
        if name in out and set(out[name])!=set(xs):raise ValueError('inconsistent query replay')
        out[name]=xs
    return out

def relocate(text):
    for old,new in NAMESPACES.items():text=text.replace(old,new)
    return text

def verify_promotion(require_build=True):
    p=promotion()
    imports={Path(src).stem:dst.removeprefix('lean/').removesuffix('.lean').replace('/','.') for src,dst in EXPECTED_PAIRS.items()}
    if p['namespace_map']!=NAMESPACES or p['import_module_map']!=imports:raise ValueError('exact proof namespace/import map')
    if p['mathematical_body_changes'] is not False or p['existing_owned_files_modified']!=[] or p['private_exports_required_by_canonical_validator'] is not False:
        raise ValueError('unchanged exact new-owner proof relocation')
    checked(p['staging_script'],p['staging_script_sha256'])
    for name,digest in p['frozen_evidence'].items():checked(name,digest)
    owned={};allroots=[];seen=set()
    for row in p['files']:
        src=checked(row['source'],row['source_sha256']);dst=checked(row['target'],row['target_sha256'])
        raw=src.read_text()
        expected='\n'.join('import '+imports.get(line[7:],line[7:]) if line.startswith('import ') else relocate(line) for line in raw.splitlines())+'\n'
        if expected!=dst.read_text() or row['mathematical_body_changes'] is not False:raise ValueError('mathematical body changed '+row['target'])
        if re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b',raw,re.M):raise ValueError('unpaid proof source')
        dependencies=set(re.findall(r'^import (P77_\S+)',raw,re.M))
        if not dependencies<=seen:raise ValueError('proof topological order')
        seen.add(row['raw_module'])
        for name,digest in row['direct_import_sources'].items():checked(name,digest)
        receipt=read_authority_json(checked(row['source_receipt'],row['source_receipt_sha256']))
        if receipt['status']!='PASS' or receipt['terminal_exit_code']!=0 or receipt['source']!=row['source'] or receipt['source_sha256']!=row['source_sha256']:
            raise ValueError('actual raw source terminal')
        if receipt['log']!=row['raw_log'] or receipt['log_sha256']!=row['raw_log_sha256']:raise ValueError('raw log receipt binding')
        queries=actual_roots(checked(row['raw_log'],row['raw_log_sha256']).read_text())
        if receipt['direct_import_sources']!=row['direct_import_sources'] or receipt['export_sha256']!=row['raw_export_sha256']:
            raise ValueError('historical raw direct-import/export hash accounting')
        if queries!=row['raw_queried_roots'] or queries!=receipt['queried_roots'] or set(re.findall(r'^#print axioms\s+(\S+)',raw,re.M))!=set(queries):
            raise ValueError('actual complete raw curated root set')
        want={relocate(n):xs for n,xs in queries.items()}
        if want!=row['owned_queried_roots'] or row['owned_module']!=imports[row['raw_module']]:raise ValueError('exact qualified root ownership')
        if set(re.findall(r'^#print axioms\s+(\S+)',dst.read_text(),re.M))!=set(want):raise ValueError('owned source query coverage')
        owned[row['target']]=want
        allroots.extend((n,relocate(n),row['source'],row['target']) for n in queries)
        if re.fullmatch('[0-9a-f]{64}',row['raw_export_sha256']) is None:raise ValueError('historical export hash format')
    mapped={(r['raw'],r['owned'],r['raw_source'],r['owned_source']) for r in p['root_relocations']}
    if len(allroots)!=35 or len(set(allroots))!=35 or mapped!=set(allroots):raise ValueError('35 exact root relocations')
    if not require_build:return p
    b=read_authority_json(ROOT/BUILD)
    if b['status']!='PASS' or b['module_count']!=5 or b['queried_root_count']!=35 or b['source_edits_during_build'] is not False:
        raise ValueError('stable proper five-target terminal PASS required')
    checked(b['promotion_manifest'],b['promotion_manifest_sha256'])
    if b['staging_script_sha256']!=p['staging_script_sha256']:raise ValueError('proper controller version')
    for name,digest in b['frozen_source_bindings'].items():checked(name,digest)
    if len(b['modules'])!=5 or {r['source'] for r in b['modules']}!=set(EXPECTED_PAIRS.values()):raise ValueError('every owned proper terminal')
    total=0
    for row in b['modules']:
        module=row['source'].removeprefix('lean/').removesuffix('.lean').replace('/','.')
        if row['exit_code']!=0 or row['module']!=module or row['command']!=['lake','build','+'+module]:raise ValueError('actual qualified proper Lake command')
        if row['maximum_descendant_compilers_observed']>1 or row['maximum_repo_compilers_observed']>2:raise ValueError('proper serial compiler allocation')
        if not row['compiler_samples'] or any(sample['LEAN_NUM_THREADS']!='1' for sample in row['compiler_samples']):raise ValueError('single-thread actual compiler evidence')
        checked(row['source'],row['source_sha256'])
        reported=actual_roots(checked(row['log'],row['log_sha256']).read_text());want=owned[row['source']]
        if row['queried_roots']!=want or not set(want)<=set(reported):raise ValueError('proper exact curated root coverage')
        if any(set(reported[n])!=set(want[n]) for n in want):raise ValueError('proper current kernel dependencies')
        total+=len(want)
        artifacts=row['lake_artifacts'];suffixes={'.olean','.ilean','.trace','.c','.setup.json'}
        if len(artifacts)!=5 or {next((s for s in suffixes if name.endswith(s)),'') for name in artifacts}!=suffixes:
            raise ValueError('all five proper artifact kinds')
        if any(type(d) is not str or re.fullmatch('[0-9a-f]{64}',d) is None for d in artifacts.values()):raise ValueError('historical proper artifact hashes')
        # Mutable .lake caches and private raw exports are never reopened.
    if total!=35:raise ValueError('35 proper owned roots')
    return p

def function_hashes(text):
    return {n.name:hashlib.sha256(ast.get_source_segment(text,n).encode()).hexdigest()
            for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def ast_digest(text):return hashlib.sha256(ast.dump(ast.parse(text),include_attributes=False).encode()).hexdigest()

def verify_numerical(require_protocol=True):
    toy=read_authority_json(ROOT/TOY);core=read_authority_json(ROOT/CHECKER)
    pairs=[(toy,'review/exploration/P77_TWO_COORD_NUMERIC_PRODUCER.py','src/six_birds_bh/two_coordinate_repair.py'),
           (core,'review/exploration/P79_TWO_COORD_AUDIT.py','scripts/check_two_coordinate_core.py')]
    engine=core['matrix_engine_exact_copy']
    if (engine['source'],engine['target'])!=('review/exploration/P79_TWO_COORD_MATRIX_ENGINE.py','scripts/check_two_coordinate_matrix.py'):
        raise ValueError('independent exact matrix owner')
    if checked(engine['source'],engine['source_sha256']).read_bytes()!=checked(engine['target'],engine['target_sha256']).read_bytes():
        raise ValueError('matrix engine bytes changed')
    for doc,source,target in pairs:
        if doc['status']!='FROZEN' or doc['mathematical_scientific_function_changes'] is not False or doc['original_cli_removed'] is not True or doc['canonical_validation_requires_private_exports_or_live_sibling_paths'] is not False:
            raise ValueError('frozen exact standalone numerical scope')
        if (doc['source'],doc['target'])!=(source,target):raise ValueError('numeric ownership pair')
        raw=checked(source,doc['source_sha256']).read_text();text=checked(target,doc['target_sha256']).read_text()
        raw_body=raw.split('\ndef main():',1)[0]+'\n'
        if target.startswith('src/'):
            expected=raw_body
            for old in ['import argparse\n','import importlib.util\n','import sys\n']:expected=expected.replace(old,'')
            old="_spec = importlib.util.spec_from_file_location('p77_owned_gaussian_arithmetic', ARITHMETIC_PATH)\na = importlib.util.module_from_spec(_spec)\nsys.modules[_spec.name] = a\n_spec.loader.exec_module(a)"
            expected=expected.replace(old,'from six_birds_bh import partial_cut_arithmetic as a')
            expected+='\n# P83 owned API alias; numerical run() and all other original bodies are unchanged.\nproduce = run\n'
            prefix=text
        else:
            expected=raw_body.replace('ROOT = Path(__file__).resolve().parents[2]','ROOT = Path(__file__).resolve().parents[1]').replace('import P79_TWO_COORD_MATRIX_ENGINE as e','import check_two_coordinate_matrix as e')
            prefix=text.split(MARKER,1)[0]
            digest=sha(ROOT/'src/six_birds_bh/two_coordinate_repair.py')
            expected+='''\n{marker}\n_RAW_EXPECTED = expected\nOWNED_PRODUCER = 'src/six_birds_bh/two_coordinate_repair.py'\nOWNED_PRODUCER_SHA = {digest!r}\ndef expected_owned():\n    need(sha(ROOT/OWNED_PRODUCER) == OWNED_PRODUCER_SHA, '$authority', 'changed owned producer')\n    data = copy.deepcopy(_RAW_EXPECTED())\n    data['metadata']['producer_sha256'] = OWNED_PRODUCER_SHA\n    return data\nexpected = expected_owned\n'''.format(marker=MARKER,digest=digest)
        if text!=expected or ast_digest(text)!=doc['transformed_module_ast_sha256']:raise ValueError('exact metadata/import relocation')
        originals=function_hashes(raw_body)
        if function_hashes(prefix)!=originals or originals!=doc['original_functions_sha256']:raise ValueError('all scientific/guard bodies verbatim')
        if function_hashes(text)!=doc['all_owned_functions_sha256']:raise ValueError('owned function hash set')
        for name,digest in doc['frozen_review_evidence'].items():checked(name,digest)
        if require_protocol:
            names=required_sources()
            if doc['exact_manifest_source_paths']!=sorted(names) or set(doc['protocol_source_sha256'])!=names-{TOY,CHECKER}:
                raise ValueError('complete noncircular source protocol')
            for name,digest in doc['protocol_source_sha256'].items():checked(name,digest)
    for path in ['scripts/check_two_coordinate_core.py','scripts/check_two_coordinate_matrix.py']:
        tree=ast.parse((ROOT/path).read_text())
        for node in ast.walk(tree):
            names=[x.name for x in node.names] if isinstance(node,ast.Import) else [node.module or ''] if isinstance(node,ast.ImportFrom) else []
            if any(any(tag in name for tag in ('six_birds_bh','P77','P79')) for name in names):raise ValueError('independent engine imports producer/raw code')
            if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id in {'eval','exec','compile','__import__'}:
                raise ValueError('dynamic independent-engine execution')
    tree=ast.parse((ROOT/'src/six_birds_bh/two_coordinate_repair.py').read_text())
    allowed={'ZERO','ONE','add','mul','conj','neg','apply_word','reduced'}
    if any(isinstance(n,ast.Attribute) and isinstance(n.value,ast.Name) and n.value.id=='a' and n.attr not in allowed for n in ast.walk(tree)):
        raise ValueError('producer reuses budget/decoder/tableau criteria')
    report=read_authority_json(ROOT/'review/exploration/P79_TWO_COORD_AUDIT.json')
    if report['status']!='PASS' or report['mathematical_corruption_count']!=45 or report['parser_and_baseline_guard_count']!=10:
        raise ValueError('frozen 45+10 valid-baseline audit')
    receipt=read_authority_json(ROOT/'review/execution/P79_AUDIT_REPRODUCE_v01.json')
    if receipt['status']!='PASS' or receipt['exit_code']!=0 or receipt['reports_byte_identical'] is not True or receipt['sources_stable'] is not True:
        raise ValueError('actual fresh independent audit reproduction')
    for name,digest in receipt['source_bindings'].items():checked(name,digest)
    checked(receipt['log'],receipt['log_sha256'])
    checked(receipt['original_report'],receipt['original_report_sha256'])
    checked(receipt['regenerated_report'],receipt['regenerated_report_sha256'])
    return toy,core

def main():
    verify_promotion();verify_numerical()
    print(f'PASS: five exact proof owners/35 actual proper standard roots; unchanged scientific/guard functions; independent matrix engine; {len(required_sources())} repo-local source bindings; no private-cache dependency.')
if __name__=='__main__':main()
