#!/usr/bin/env python3
"""Validate exact P71 source relocation and P73 numerical ownership.

Only in-repo source/log/receipt evidence is reopened. Raw private export paths
and old .lake export bytes are historical fields, never live dependencies.
"""
import ast
import hashlib
import importlib.util
import re
from pathlib import Path
from check_partial_cut_decoder_models import (ROOT,PROMOTION,BUILD,EXPECTED_PAIRS,
    promotion,required_sources,read_authority_json)
STANDARD={'propext','Classical.choice','Quot.sound'}
NAMESPACES={'SixBirdsBH.Exploration.':'SixBirdsBH.Decoding.',
 'SixBirdsBH.Exploration.OriginalClassicalCompiler':'SixBirdsBH.Decoding.PartialCutClassicalCompiler',
 'SixBirdsBH.Exploration.OriginalCoherentCompiler':'SixBirdsBH.Decoding.PartialCutCoherentCompiler'}
TOY='docs/sources/P73_PARTIAL_CUT_TOY_CONSTRUCTION.json'
CHECKER='docs/sources/P73_PARTIAL_CUT_CHECKER_CONSTRUCTION.json'


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def checked(name,digest):
    p=ROOT/name
    if type(digest) is not str or re.fullmatch('[0-9a-f]{64}',digest) is None or sha(p)!=digest:
        raise ValueError('frozen in-repo binding: '+name)
    return p

def actual_roots(log):
    if re.search(r'error:|sorryAx|Lean.ofReduceBool',log):raise ValueError('unaccepted kernel log')
    out={}
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S)
    entries.extend((name,'') for name in re.findall(r"'([^']+)' does not depend on any axioms",log))
    for name,body in entries:
        xs=[s.strip() for s in body.split(',') if s.strip()]
        if not set(xs)<=STANDARD:raise ValueError('nonstandard proof dependency: '+name)
        if name in out and set(xs)!=set(out[name]):raise ValueError('inconsistent replay roots')
        out[name]=xs
    return out

def relocate(text):
    for old in sorted(NAMESPACES,key=len,reverse=True):text=text.replace(old,NAMESPACES[old])
    return text

def adapt(text,imports):
    out=[]
    for line in text.splitlines():
        if line.startswith('import '):line='import '+imports.get(line[7:],line[7:])
        else:line=relocate(line)
        out.append(line)
    return '\n'.join(out)+'\n'

def expected_import_map():
    return {Path(src).stem:dst.removeprefix('lean/').removesuffix('.lean').replace('/','.')
            for src,dst in EXPECTED_PAIRS.items()}

def verify_promotion(require_build=True):
    p=promotion();imports=expected_import_map()
    if p['import_module_map']!=imports or p['namespace_map']!=NAMESPACES:raise ValueError('exact module and namespace relocations')
    if p['mathematical_body_changes'] is not False or p['existing_owned_source_files_modified']!=[]:
        raise ValueError('exact new-owner relocation only')
    if p['canonical_validator_requires_private_exports_or_sibling_paths'] is not False:
        raise ValueError('private cache/sibling dependency forbidden')
    checked(p['staging_script'],p['staging_script_sha256'])
    for name,digest in p['frozen_evidence'].items():checked(name,digest)
    roots=[];owned_by_path={}
    for row in p['files']:
        src=checked(row['source'],row['source_sha256']);dst=checked(row['target'],row['target_sha256'])
        if row['mathematical_body_changes'] is not False or adapt(src.read_text(),imports)!=dst.read_text():
            raise ValueError('unchanged proof body relocation: '+row['target'])
        # Historical receipts/reviews/logs are fixed documentary evidence.
        # Some first leaves have no separate historical terminal/export receipt;
        # the proper owned build below is the fresh universal terminal gate.
        receipt=read_authority_json(checked(row['source_receipt'],row['source_receipt_sha256']))
        for key in row['receipt_locator']:receipt=receipt[key]
        if receipt['source']!=row['source'] or receipt['source_sha256']!=row['source_sha256']:
            raise ValueError('primary historical receipt source binding')
        if row['historical_separate_terminal_receipt_supplied'] and receipt.get('terminal_exit_code',receipt.get('exit_code',receipt.get('terminal_exit')))!=0:
            raise ValueError('historical supplied terminal is not zero')
        for evidence in row['supplemental_evidence']:checked(evidence['path'],evidence['sha256'])
        log=actual_roots(checked(row['raw_log'],row['raw_log_sha256']).read_text())
        if log!=row['raw_queried_roots'] or log!=receipt.get('queried_roots',receipt.get('exports')):
            raise ValueError('actual raw log / primary receipt query set')
        if any(set(log[n])!=set(xs) for n,xs in row['raw_queried_roots'].items()):raise ValueError('raw actual root axioms')
        want={relocate(n):xs for n,xs in row['raw_queried_roots'].items()}
        if want!=row['owned_queried_roots']:raise ValueError('exact owned root relocation')
        if row['owned_module']!=imports[row['raw_module']]:raise ValueError('qualified module owner')
        owned_by_path[row['target']]=want
        roots.extend((n,relocate(n),row['source'],row['target']) for n in row['raw_queried_roots'])
        if re.fullmatch('[0-9a-f]{64}',row['raw_export_sha256']) is None:raise ValueError('historical export hash field')
    actual={(r['raw'],r['owned'],r['raw_source'],r['owned_source']) for r in p['root_relocations']}
    if len(roots)!=191 or len(set(roots))!=191 or actual!=set(roots):raise ValueError('191 exact unique curated roots')
    if p['compile_order']!=[r['owned_module'] for r in p['files']]:raise ValueError('frozen topological targets')
    if not require_build:return p
    build=read_authority_json(ROOT/BUILD)
    if build['status']!='PASS' or build['module_count']!=41 or build['queried_root_count']!=191:
        raise ValueError('proper forty-one-target terminal PASS pending')
    if build['source_edits_during_build'] is not False or build['maximum_descendant_compilers_observed']>1:
        raise ValueError('stable one-compiler proper build')
    checked(build['promotion_manifest'],build['promotion_manifest_sha256'])
    if build['staging_script_sha256']!=p['staging_script_sha256']:raise ValueError('build/controller version binding')
    if len(build['modules'])!=41 or {r['source'] for r in build['modules']}!=set(EXPECTED_PAIRS.values()):
        raise ValueError('every owned terminal target')
    total=0
    for row in build['modules']:
        if row['exit_code']!=0 or row['command']!=['lake','build','+'+row['module']]:raise ValueError('proper actual Lake invocation')
        if row['module']!=row['source'].removeprefix('lean/').removesuffix('.lean').replace('/','.'):
            raise ValueError('proper build exact qualified source target')
        if row['environment_overrides']!={'LEAN_NUM_THREADS':'1'} or row['maximum_descendant_compilers_observed']>1 or row['maximum_repo_compilers_observed']>2:
            raise ValueError('proper per-target compiler allocation')
        checked(row['source'],row['source_sha256'])
        reported=actual_roots(checked(row['log'],row['log_sha256']).read_text());want=owned_by_path[row['source']]
        if set(row['queried_roots'])!=set(want) or not set(want)<=set(reported):raise ValueError('proper owned actual curated roots')
        for n in want:
            if set(row['queried_roots'][n])!=set(want[n]) or set(reported[n])!=set(want[n]):raise ValueError('proper owned actual axiom return')
        total+=len(want)
        artifacts=row['lake_artifacts']
        if len(artifacts)!=5 or any(type(d) is not str or re.fullmatch('[0-9a-f]{64}',d) is None for d in artifacts.values()):
            raise ValueError('five historical proper-build artifact hashes')
        suffixes={'.olean','.ilean','.trace','.c','.setup.json'}
        if {next((s for s in suffixes if name.endswith(s)),'') for name in artifacts}!=suffixes:
            raise ValueError('complete proper-build historical artifact kinds')
        # No live hash check on mutable cached exports. Final canonical axiom
        # audit independently recompiles/queries the current owned closure.
    if total!=191:raise ValueError('191 proper owned curated roots')
    return p

def function_hashes(text):
    return {n.name:hashlib.sha256(ast.get_source_segment(text,n).encode()).hexdigest()
            for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def ast_digest(text):return hashlib.sha256(ast.dump(ast.parse(text),include_attributes=False).encode()).hexdigest()

def staging_transforms():
    # This is the NEW pure metadata/import relocation helper, not a raw
    # numerical producer/engine. Its stage() writer is never invoked here.
    path=ROOT/'review/execution/P73_STAGE_PYTHON.py'
    spec=importlib.util.spec_from_file_location('_p73_metadata_transforms',path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def verify_numerical(require_protocol=True):
    toy=read_authority_json(ROOT/TOY);checker=read_authority_json(ROOT/CHECKER);stage=staging_transforms()
    pairs=[(toy,'review/exploration/P62_MULTI_ANCILLA_MODELS.py','src/six_birds_bh/partial_cut_decoders.py'),
           (checker,'review/exploration/P69_MULTI_ANCILLA_AUDIT.py','scripts/check_partial_cut_decoder_core.py')]
    engine=toy['arithmetic_exact_copy'];raw_engine=checked(engine['source'],engine['source_sha256'])
    owned_engine=checked(engine['target'],engine['target_sha256'])
    if raw_engine.read_bytes()!=owned_engine.read_bytes():raise ValueError('exact Gaussian-engine byte ownership')
    for doc,source,target in pairs:
        if (doc['source'],doc['target'])!=(source,target):raise ValueError('exact numeric ownership pair')
        src=checked(source,doc['source_sha256']).read_text();dst=checked(target,doc['target_sha256']).read_text()
        if target.startswith('src/'):
            expected=stage.producer_text(src)
        else:expected=stage.auditor_text(src,sha(ROOT/'src/six_birds_bh/partial_cut_decoders.py'),sha(owned_engine))
        if dst!=expected or ast_digest(dst)!=doc['transformed_module_ast_sha256']:raise ValueError('mechanical prefix plus metadata adapter')
        # Every original scientific function/class survives verbatim; source
        # ROOT changes are module metadata, not function body changes.
        raw_body=src.split('\ndef main():',1)[0]+'\n';raw_funcs=function_hashes(raw_body)
        marker=doc['adapter_marker'];prefix=dst.split(marker,1)[0]
        if function_hashes(prefix)!=raw_funcs or raw_funcs!=doc['original_functions_sha256']:
            raise ValueError('all original numerical/guard function bodies unchanged')
        if function_hashes(dst)!=doc['all_owned_functions_sha256']:raise ValueError('exact metadata adapter function hashes')
        if require_protocol:
            names=required_sources()
            if doc['exact_manifest_source_paths']!=sorted(names):raise ValueError('complete immutable protocol path set')
            if set(doc['protocol_source_sha256'])!=names-{TOY,CHECKER}:raise ValueError('noncircular construction protocol hashes')
            for name,digest in doc['protocol_source_sha256'].items():checked(name,digest)
        for key in ('raw_model','raw_audit','raw_audit_check','independent_model_review'):
            checked(doc[key],doc[key+'_sha256'])
    core=ast.parse((ROOT/'scripts/check_partial_cut_decoder_core.py').read_text())
    for n in ast.walk(core):
        names=[x.name for x in n.names] if isinstance(n,ast.Import) else [n.module or ''] if isinstance(n,ast.ImportFrom) else []
        if any('six_birds_bh' in name or 'P54' in name or 'P58' in name or 'P62' in name for name in names):
            raise ValueError('independent SymPy checker imports a producer/old engine')
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in {'eval','exec','compile','__import__'}:
            raise ValueError('independent checker dynamic execution')
    report=read_authority_json(ROOT/'review/exploration/P69_MULTI_ANCILLA_AUDIT.json')
    if report['status']!='PASS' or report['scientific_corruption_count']!=37 or report['parser_and_baseline_guard_count']!=9:
        raise ValueError('frozen valid-baseline 37+9 independent audit')
    return toy,checker

def main():
    verify_promotion();verify_numerical()
    print(f'PASS: 41 exact owned proof relocations/191 actual standard roots; byte-identical arithmetic and unchanged numerical functions; {len(required_sources())} source bindings; no /tmp dependency.')
if __name__=='__main__':main()
