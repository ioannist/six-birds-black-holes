#!/usr/bin/env python3
"""Verify owned P53 proof relocation and independent numerical provenance."""
import ast
import hashlib
import re
from pathlib import Path
from check_synthesis_oracle_models import ROOT,UPSTREAM,expected_pairs,required_sources,read_json

TOY='docs/sources/P53_ORACLE_TOY_CONSTRUCTION.json'
CHECKER='docs/sources/P53_ORACLE_CHECKER_CONSTRUCTION.json'
ALLOWED={'propext','Classical.choice','Quot.sound'}


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def checked(name,digest):
    p=ROOT/name
    if type(digest) is not str or sha(p)!=digest:raise ValueError('frozen binding: '+name)
    return p

def relocate(text,imports,namespaces):
    out=[]
    for line in text.splitlines():
        if line.startswith('import '):line='import '+imports.get(line[7:],line[7:])
        else:
            for old in sorted(namespaces,key=len,reverse=True):line=line.replace(old,namespaces[old])
        out.append(line)
    return '\n'.join(out)+'\n'

def actual_roots(log):
    if re.search(r'error:|sorryAx|Lean.ofReduceBool',log):raise ValueError('failed kernel log')
    roots={}
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S)
    entries.extend((name,'') for name in re.findall(r"'([^']+)' does not depend on any axioms",log))
    for name,axes in entries:
        axioms=[a.strip() for a in axes.split(',') if a.strip()]
        if not set(axioms)<=ALLOWED:raise ValueError('unexpected kernel axiom')
        if name in roots and set(roots[name])!=set(axioms):raise ValueError('inconsistent dependency replay')
        roots[name]=axioms
    return roots

def verify_promotion():
    p=read_json(ROOT/'docs/sources/P53_PROMOTION.json');pairs=expected_pairs()
    imports={('ResourceAccessibility.'+tail.replace('/','.')):('SixBirdsBH.Decoding.OracleSource.'+tail.replace('/','.')) for tail in UPSTREAM}
    imports.update({'P53_ORACLE_TREE':'SixBirdsBH.Decoding.OracleQueries','P53_ORACLE_NATIVE':'SixBirdsBH.Decoding.SynthesisOracle'})
    namespaces={'ResourceAccessibility':'SixBirdsBH.Decoding.OracleSource',
      'P53Oracle':'SixBirdsBH.Decoding.OracleQueries','P53NativeOracle':'SixBirdsBH.Decoding.SynthesisOracle',
      'SixBirdsBH.Research.P53Oracle':'SixBirdsBH.Decoding.OracleQueries',
      'SixBirdsBH.Research.P53NativeOracle':'SixBirdsBH.Decoding.SynthesisOracle'}
    if p['import_module_map']!=imports or p['namespace_map']!=namespaces:raise ValueError('exact module/namespace maps')
    if (p['selected_source_adapters'],p['reviewed_proof_leaves'],p['explicit_relocated_roots'])!=(8,2,36):
        raise ValueError('eight sources/two leaves/thirty-six roots')
    if p['existing_owned_files_modified']!=[]:raise ValueError('no existing owner mutation')
    if len(p['files'])!=10 or {r['source']:r['target'] for r in p['files']}!=pairs:raise ValueError('exact ten source ownership pairs')
    checked(p['staging_script'],p['staging_script_sha256'])
    for name,digest in p['frozen_evidence'].items():checked(name,digest)
    checked(p['primary_archive']['path'],p['primary_archive']['sha256'])
    selected=read_json(ROOT/'review/exploration/P53_SOURCE_CHECK.json')
    if selected['status']!='PASS' or len(selected['modules'])!=8:raise ValueError('fresh selected closure check')
    selected_by_path={r['source']:r for r in selected['modules']};relocations=[];raw_roots={}
    for row in p['files']:
        src=checked(row['source'],row['source_sha256']);dst=checked(row['target'],row['target_sha256'])
        if row['proof_body_changes'] is not False or relocate(src.read_text(),imports,namespaces)!=dst.read_text():
            raise ValueError('proof body relocation: '+row['target'])
        if re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide|sorryAx)\b',dst.read_text(),re.M):
            raise ValueError('unaccepted proof primitive')
        receipt=read_json(checked(row['source_receipt'],row['source_receipt_sha256']))
        if row['kind']=='selected_source_owned_adapter':
            c=selected_by_path[row['source']]
            if c['exit_code']!=0 or c['source_sha256']!=row['source_sha256'] or row['source_sha256']!=row['original_sha256']:
                raise ValueError('unchanged selected source receipt')
            actual_roots(checked(c['log'],c['log_sha256']).read_text());checked(c['olean'],c['olean_sha256'])
            roots={}
        elif row['kind']=='reviewed_proof_leaf':
            if receipt['terminal_exit']!=0 or receipt['status']!='PASS' or receipt['source_sha256']!=row['source_sha256']:
                raise ValueError('raw proof source receipt')
            roots=actual_roots(checked(receipt['log'],receipt['log_sha256']).read_text())
            checked(receipt['olean'],receipt['olean_sha256'])
            if roots!=receipt['queried_roots']:raise ValueError('raw actual axiom root set')
            for name,digest in receipt['imports'].items():checked(name,digest)
        else:raise ValueError('exact source/proof adapter kinds')
        raw_roots[row['target']]=roots
        mapped=[relocate(name,{},namespaces).strip() for name in roots]
        if mapped!=row['owned_queried_roots']:raise ValueError('exact ordered root mapping')
        relocations.extend({'raw':old,'owned':new,'raw_source':row['source'],'owned_source':row['target']} for old,new in zip(roots,mapped))
    if relocations!=p['root_relocations'] or len(relocations)!=36:raise ValueError('all thirty-six declaration relocations')
    build=read_json(ROOT/'review/execution/P53_OWNED_BUILD_CHECK.json')
    if build['status']!='PASS' or build['module_count']!=10 or build['queried_root_count']!=36:
        raise ValueError('proper ten-target owned build receipt')
    if build['first_target_maximum_compilers_observed']!=1 or build['source_edits_during_build'] is not False:
        raise ValueError('serial stable proper build')
    checked(build['promotion_manifest'],build['promotion_manifest_sha256'])
    if build['staging_script_sha256']!=p['staging_script_sha256']:raise ValueError('build/stage identity')
    if len(build['modules'])!=10 or {r['source'] for r in build['modules']}!=set(pairs.values()):
        raise ValueError('all ten proper module terminals')
    total=0
    for row in build['modules']:
        if row['exit_code']!=0 or row['command']!=['lake','build','+'+row['module']]:raise ValueError('actual proper Lake target')
        checked(row['source'],row['source_sha256'])
        reported=actual_roots(checked(row['log'],row['log_sha256']).read_text())
        roots=row['queried_roots'];total+=len(roots)
        want={relocate(name,{},namespaces).strip():axes for name,axes in raw_roots[row['source']].items()}
        if set(want)!=set(roots) or not set(roots)<=set(reported):raise ValueError('owned curated queried roots')
        if any(set(want[n])!=set(roots[n]) or set(roots[n])!=set(reported[n]) for n in roots):raise ValueError('owned actual standard-three axioms')
        # The immutable proper report records these artifacts historically.
        # .lake bytes may regenerate in the final audit, so do not impose an
        # old cache hash on a current build. Source/log/root identity is fixed.
        suffixes={'.olean','.ilean','.trace','.c','.setup.json'}
        artifacts=row['lake_artifacts']
        if len(artifacts)!=5 or any(type(v) is not str or re.fullmatch('[0-9a-f]{64}',v) is None for v in artifacts.values()):
            raise ValueError('historical proper build artifact receipt')
        if {next((s for s in suffixes if name.endswith(s)),'') for name in artifacts}!=suffixes:
            raise ValueError('all five proper build artifacts recorded')
    if total!=36:raise ValueError('thirty-six queried owned roots')
    root=read_json(ROOT/'review/exploration/P53_ROOT_PROOF_CHECK.json')
    checked('review/exploration/P53_ROOT_PROOF_CHECK.py',root['checker_sha256'])
    checked(root['packet'],root['packet_sha256'])
    if root['status']!='PASS' or root['queried_root_count']!=36 or root['roots']!={k:v for rs in raw_roots.values() for k,v in rs.items()}:
        raise ValueError('independent root proof check')
    return p


def functions(text):
    return {n.name:hashlib.sha256(ast.get_source_segment(text,n).encode()).hexdigest() for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def ast_digest(text):return hashlib.sha256(ast.dump(ast.parse(text),include_attributes=False).encode()).hexdigest()

def verify_numerical():
    docs=[read_json(ROOT/TOY),read_json(ROOT/CHECKER)]
    expected_numeric_pairs=[('review/exploration/P53_ORACLE_MODELS.py','src/six_birds_bh/synthesis_oracle.py'),
                            ('review/exploration/P53_ORACLE_AUDIT.py','scripts/check_synthesis_oracle_core.py')]
    for d,(source,target) in zip(docs,expected_numeric_pairs):
        if (d['source'],d['target'])!=(source,target):raise ValueError('exact numerical source/owner pair')
        src=checked(d['source'],d['source_sha256']).read_text();dst=checked(d['target'],d['target_sha256']).read_text()
        if src.count(d['cli_marker'])!=1:raise ValueError('unique CLI boundary')
        body=src.split(d['cli_marker'],1)[0]+'\n'
        for old,new in d['metadata_replacements'].items():
            if old not in body:raise ValueError('explicit metadata transform absent')
            body=body.replace(old,new)
        if body!=dst or ast_digest(dst)!=d['transformed_module_ast_sha256'] or functions(dst)!=d['functions_sha256']:
            raise ValueError('unchanged numerical body/AST/function hashes')
        if d['exact_manifest_source_paths']!=sorted(required_sources()):raise ValueError('complete synthesis oracle protocol')
        if set(d['protocol_source_sha256'])!=required_sources()-{TOY,CHECKER}:raise ValueError('complete noncircular construction hash map')
        for name,digest in d['protocol_source_sha256'].items():checked(name,digest)
        for kind in ('raw_model','raw_audit'):checked(d[kind],d[kind+'_sha256'])
    if docs[0]['metadata_replacements']!={}:raise ValueError('producer body only loses CLI')
    transforms={'ROOT=Path(__file__).resolve().parents[2]':'ROOT=Path(__file__).resolve().parents[1]',
      "PRODUCER='review/exploration/P53_ORACLE_MODELS.py'":"PRODUCER='src/six_birds_bh/synthesis_oracle.py'"}
    if docs[1]['metadata_replacements']!=transforms:raise ValueError('only root/producer auditor metadata changes')
    for n in ast.walk(ast.parse((ROOT/docs[1]['target']).read_text())):
        names=[x.name for x in n.names] if isinstance(n,ast.Import) else [n.module or ''] if isinstance(n,ast.ImportFrom) else []
        if any('sympy' in s or 'six_birds_bh' in s or 'P53_ORACLE_MODELS' in s for s in names):raise ValueError('independent checker imports producer')
    report=read_json(ROOT/docs[1]['raw_audit'])
    if report['status']!='PASS' or report['valid_baseline_passed_before_mutations'] is not True:raise ValueError('valid frozen audit baseline')
    if report['corruption_tests_rejected']!=40 or len(report['corruption_tests'])!=40 or not all(r['rejected'] is True for r in report['corruption_tests']):
        raise ValueError('forty corruption tests')
    if report['parser_and_baseline_controls_rejected']!=9 or len(report['parser_and_baseline_controls'])!=9 or not all(r['rejected'] is True for r in report['parser_and_baseline_controls']):
        raise ValueError('nine parser and baseline controls')
    checked(docs[1]['source'],report['auditor_sha256']);checked(docs[0]['source'],report['producer_sha256'])
    checked(docs[0]['raw_model'],report['models_sha256'])
    if report['queried_standard_three_roots']!=36 or report['exact_selected_modules']!=8:raise ValueError('exact proof/source counts')
    return docs

def main():
    verify_promotion();verify_numerical()
    print(f'PASS: ten exact proof adapters/thirty-six actual roots; unchanged numerical functions; {len(required_sources())} source protocol.')

if __name__=='__main__':main()
