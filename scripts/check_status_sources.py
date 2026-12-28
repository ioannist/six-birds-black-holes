#!/usr/bin/env python3
"""Check P51 proof relocation, exact numerical provenance, and source coverage."""
import ast
import hashlib
import re
from pathlib import Path
from check_status_models import ROOT, expected_pairs, required_sources, read_json

TOY='docs/sources/P51_STATUS_TOY_CONSTRUCTION.json'
CHECKER='docs/sources/P51_STATUS_CHECKER_CONSTRUCTION.json'
ALLOWED={'propext','Classical.choice','Quot.sound'}
NAMES={'P51Status':'Core','P51Nonorthogonal':'Nonorthogonal','P51Readout':'Readout',
       'P51Source':'Source','P51NativeStatus':'Native'}

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def checked(name,digest):
    p=ROOT/name
    if type(digest) is not str or sha(p)!=digest:raise ValueError('frozen source hash: '+name)
    return p

def relocate(text,imports,namespaces):
    lines=[]
    for line in text.splitlines():
        if line.startswith('import '):line='import '+imports.get(line[7:],line[7:])
        else:
            for old in sorted(namespaces,key=len,reverse=True):line=line.replace(old,namespaces[old])
        lines.append(line)
    return '\n'.join(lines)+'\n'

def actual_roots(log):
    roots={}
    for full,txt in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S):
        if full in roots:raise ValueError('duplicate queried declaration')
        roots[full]=[a.strip() for a in txt.split(',') if a.strip()]
    for full in re.findall(r"'([^']+)' does not depend on any axioms",log):
        if full in roots:raise ValueError('duplicate queried declaration')
        roots[full]=[]
    if re.search(r'error:|sorryAx|Lean.ofReduceBool',log) or any(not set(v)<=ALLOWED for v in roots.values()):
        raise ValueError('failed or unaccepted proof log')
    return roots

def verify_promotion():
    p=read_json(ROOT/'docs/sources/P51_PROMOTION.json');pairs=expected_pairs()
    imports={Path(src).stem:dst.removeprefix('lean/').removesuffix('.lean').replace('/','.') for src,dst in pairs.items()}
    namespaces={}
    for old,new in NAMES.items():
        namespaces[old]='SixBirdsBH.Decoding.Status.'+new
        namespaces['SixBirdsBH.Research.'+old]=namespaces[old]
    if p['import_module_map']!=imports or p['namespace_map']!=namespaces:raise ValueError('exact P51 relocation maps')
    if p['explicit_root_accounting']!={'owned_relocated_roots':70,'proof_leaves':11,'raw_roots':70}:
        raise ValueError('eleven leaves/seventy roots')
    if len(p['files'])!=11 or {r['source']:r['target'] for r in p['files']}!=pairs:
        raise ValueError('all eleven source/target bindings')
    checked(p['staging_script'],p['staging_script_sha256'])
    for name,digest in p['frozen_receipts_and_reviews'].items():checked(name,digest)
    expected_relocations=[];raw_roots_by_source={}
    for row in p['files']:
        src=checked(row['source'],row['source_sha256']);dst=checked(row['target'],row['target_sha256'])
        if row['proof_body_changes'] is not False or relocate(src.read_text(),imports,namespaces)!=dst.read_text():
            raise ValueError('exact proof relocation: '+row['target'])
        receipt=read_json(checked(row['receipt'],row['receipt_sha256']))
        if receipt['terminal_exit']!=0 or receipt['source_sha256']!=row['source_sha256']:
            raise ValueError('raw source check receipt')
        log=checked(receipt['log'],receipt['log_sha256']).read_text();checked(receipt['olean'],receipt['olean_sha256'])
        roots=actual_roots(log);declared=receipt['queried_roots']
        if len(roots)!=len(declared):raise ValueError('raw root count')
        resolved=[]
        for name in declared:
            matches=[r for r in roots if r==name or ('.' not in name and r.rsplit('.',1)[-1]==name)]
            if len(matches)!=1:raise ValueError('raw root resolution: '+name)
            resolved.append(matches[0])
        raw_roots_by_source[row['source']]=roots
        owned=[relocate(name,{},namespaces).strip() for name in resolved]
        if row['owned_queried_roots']!=owned:raise ValueError('owned root relocation order')
        expected_relocations.extend({'raw':old,'owned':new,'raw_source':row['source'],'owned_source':row['target']}
                                    for old,new in zip(resolved,owned))
    if p['root_relocations']!=expected_relocations:raise ValueError('exact seventy declaration relocations')
    build=read_json(ROOT/'review/execution/P51_OWNED_BUILD_CHECK.json')
    if build['status']!='PASS' or build['queried_root_count']!=70 or build['owned_module_count']!=11:
        raise ValueError('owned build acceptance')
    checked(build['promotion_manifest'],build['promotion_manifest_sha256'])
    if len(build['modules'])!=11 or {r['source'] for r in build['modules']}!=set(pairs.values()):
        raise ValueError('all eleven owned terminal checks')
    for row in build['modules']:
        if row['exit_code']!=0:raise ValueError('owned module terminal')
        checked(row['source'],row['source_sha256'])
        # Owned .lake exports are a mutable build cache: Lake may regenerate
        # their bytes. The immutable focused receipt/log binds its historical
        # export digest; the current full owned audit is a separate gate.
        if type(row['olean_sha256']) is not str or re.fullmatch(r'[0-9a-f]{64}',row['olean_sha256']) is None:
            raise ValueError('historical owned export digest')
        roots=actual_roots(checked(row['log'],row['log_sha256']).read_text())
        if roots!=row['queried_roots']:raise ValueError('owned actual root axioms')
        src=next(k for k,v in pairs.items() if v==row['source'])
        want={relocate(k,{},namespaces).strip():v for k,v in raw_roots_by_source[src].items()}
        if roots!=want:raise ValueError('same raw and owned standard-three declarations')
    deps=read_json(ROOT/'review/exploration/P51_STATUS_BINDINGS.json')['existing_owned_dependencies']
    for name,digest in deps.items():checked(name,digest)
    rootcheck=read_json(ROOT/'review/exploration/P51_ROOT_ACCEPTANCE_CHECK.json')
    if rootcheck['status']!='PASS' or rootcheck['queried_root_count']!=70:raise ValueError('root source acceptance')
    checked('review/exploration/P51_ROOT_ACCEPTANCE_CHECK.py',rootcheck['checker_sha256'])
    checked(rootcheck['checkpoint'],rootcheck['checkpoint_sha256'])
    return p

def functions(text):
    return {n.name:hashlib.sha256(ast.get_source_segment(text,n).encode()).hexdigest()
            for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}

def ast_digest(text):return hashlib.sha256(ast.dump(ast.parse(text),include_attributes=False).encode()).hexdigest()

def verify_numerical():
    docs=[read_json(ROOT/TOY),read_json(ROOT/CHECKER)]
    for d in docs:
        src=checked(d['source'],d['source_sha256']).read_text();dst=checked(d['target'],d['target_sha256']).read_text()
        if src.count(d['cli_marker'])!=1:raise ValueError('exact single CLI boundary')
        body=src.split(d['cli_marker'],1)[0]+'\n'
        for old,new in d['metadata_replacements'].items():
            if old not in body:raise ValueError('metadata transform absent')
            body=body.replace(old,new)
        if dst!=body or ast_digest(dst)!=d['transformed_module_ast_sha256']:
            raise ValueError('numerical body adaptation')
        if functions(dst)!=d['functions_sha256']:raise ValueError('numeric function bodies')
        if d['exact_manifest_source_paths']!=sorted(required_sources()):raise ValueError('complete source protocol')
        for kind in ('raw_model','raw_audit'):checked(d[kind],d[kind+'_sha256'])
        for name,digest in d['protocol_source_sha256'].items():checked(name,digest)
    if docs[0]['metadata_replacements']!={}:raise ValueError('producer numerical body unchanged')
    replacements={'ROOT = Path(__file__).resolve().parents[2]':'ROOT = Path(__file__).resolve().parents[1]',
                  'review/exploration/P51_STATUS_MODELS.py':'src/six_birds_bh/statuses.py'}
    if docs[1]['metadata_replacements']!=replacements:raise ValueError('only root/producer metadata adaptations')
    for n in ast.walk(ast.parse((ROOT/docs[1]['target']).read_text())):
        names=[a.name for a in n.names] if isinstance(n,ast.Import) else [n.module or ''] if isinstance(n,ast.ImportFrom) else []
        if any('sympy' in s or 'six_birds_bh' in s or 'P51_STATUS_MODELS' in s for s in names):
            raise ValueError('independent checker imports producer')
    report=read_json(ROOT/docs[1]['raw_audit'])
    if report['status']!='PASS' or report['valid_baseline_passed_before_mutations'] is not True:
        raise ValueError('valid raw baseline')
    if report['corruption_tests_rejected']!=16 or len(report['corruption_tests'])!=16 or not all(r['rejected'] is True for r in report['corruption_tests']):
        raise ValueError('sixteen meaningful corruptions')
    checked(docs[1]['source'],report['auditor_sha256']);checked(docs[0]['source'],report['producer_sha256'])
    checked(docs[0]['raw_model'],report['models_sha256'])
    if set(report['proof_sources'])!=set(expected_pairs()):raise ValueError('raw audit eleven proof source pins')
    for name,row in report['proof_sources'].items():
        checked(name,row['sha256']);checked(row['check_receipt'],row['check_sha256'])
    return docs

def main():
    verify_promotion();verify_numerical()
    print(f'PASS: eleven exact proof relocations/seventy actual roots; unchanged independent arithmetic; {len(required_sources())} source protocol.')

if __name__=='__main__':main()
