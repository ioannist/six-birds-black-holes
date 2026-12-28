#!/usr/bin/env python3
"""Verify exact counting proof relocation and independent numerical provenance."""
import ast
import hashlib
import re
from pathlib import Path
from check_counting_core import read_json
from check_counting_models import ROOT, PROOF_NAMES, expected_pairs, required_sources

TOY = 'docs/sources/P50_COUNT_TOY_CONSTRUCTION.json'
CHECKER = 'docs/sources/P50_COUNT_CHECKER_CONSTRUCTION.json'
NAMESPACE_NAMES = ('P50Count','P50Permutation','P50Admissible','P50Fidelity','P50Formation',
    'P50RunBridge','P50NativeZero','P50NativeSource','P50NativeCount','P50Reference',
    'P50NativeCNOT','P50NativeReduction','P50NativeReadout','P50ProjectedClassical')
NAMESPACE_TARGETS = ('Core','Permutation','Admissible','Fidelity','Formation','RunBridge',
    'NativeZero','Source','NativeCount','Reference','CNOT','Reduction','Readout','Classical')


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def checked(name, digest):
    path = ROOT/name
    if type(digest) is not str or sha(path) != digest:
        raise ValueError('frozen binding: '+name)
    return path


def relocate(text, imports, namespaces):
    lines = []
    for line in text.splitlines():
        if line.startswith('import '):
            line = 'import '+imports.get(line[7:],line[7:])
        else:
            for old in sorted(namespaces,key=len,reverse=True):
                line = line.replace(old,namespaces[old])
        lines.append(line)
    return '\n'.join(lines)+'\n'


def ast_dump(text):
    return ast.dump(ast.parse(text),include_attributes=False)


def functions(text):
    tree = ast.parse(text)
    return {node.name:hashlib.sha256(ast.get_source_segment(text,node).encode()).hexdigest()
            for node in tree.body if isinstance(node,ast.FunctionDef)}


def verify_promotion():
    manifest = read_json(ROOT/'docs/sources/P50_PROMOTION.json')
    if manifest['new_owned_proof_leaves'] != 14 or manifest['explicit_queried_root_count'] != 128:
        raise ValueError('14-leaf/128-root promotion')
    if manifest['existing_owned_files_modified'] or manifest['sibling_sources_modified'] is not False:
        raise ValueError('ownership-safe promotion')
    checkpoint = read_json(checked(manifest['source_checkpoint'],manifest['source_checkpoint_sha256']))
    checked(manifest['staging_script'],manifest['staging_script_sha256'])
    if checkpoint['status'] != 'PASS' or checkpoint['queried_root_count'] != 128:
        raise ValueError('frozen source acceptance')
    root_check = read_json(checked(checkpoint['proof_check'],checkpoint['proof_check_sha256']))
    checked('review/exploration/P50_COUNT_ROOT_PROOF_CHECK.py',root_check['checker_sha256'])
    checked(root_check['source_packet'],root_check['source_packet_sha256'])
    if root_check['status'] != 'PASS' or root_check['queried_root_count'] != 128:
        raise ValueError('actual source proof receipt')
    pairs = expected_pairs()
    imports = {Path(source).stem:target.removeprefix('lean/').removesuffix('.lean').replace('/','.')
               for source,target in pairs.items()}
    namespaces = {}
    for old,new in zip(NAMESPACE_NAMES,NAMESPACE_TARGETS):
        namespaces[old] = 'SixBirdsBH.Decoding.Counting.'+new
        namespaces['SixBirdsBH.Research.'+old] = namespaces[old]
    if manifest['import_module_map'] != imports or manifest['namespace_map'] != namespaces:
        raise ValueError('exact independently specified module/namespace relocation')
    if {row['source']:row['target'] for row in manifest['files']} != pairs or len(manifest['files']) != 14:
        raise ValueError('complete proof source/owner map')
    records = {row['source']:row for row in checkpoint['sources']}
    if set(records) != set(pairs):
        raise ValueError('complete fourteen-source acceptance')
    total = 0
    for row in manifest['files']:
        source = checked(row['source'],row['source_sha256'])
        target = checked(row['target'],row['target_sha256'])
        if relocate(source.read_text(),imports,namespaces) != target.read_text():
            raise ValueError('proof body relocation: '+row['target'])
        if row['kind'] != 'proof_leaf' or row['owned_adaptation'] is not True or row['proof_body_changes'] is not False:
            raise ValueError('exact adaptation flags')
        if re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide|sorryAx)\b',target.read_text(),re.M):
            raise ValueError('unaccepted proof primitive')
        receipt = read_json(checked(row['receipt'],row['receipt_sha256']))
        if receipt['source_sha256'] != row['source_sha256'] or receipt['exit_code'] != 0:
            raise ValueError('source receipt mismatch')
        log = checked(receipt['log'],receipt['log_sha256']).read_text()
        checked(receipt['olean'],receipt['olean_sha256'])
        for name,digest in receipt.get('imports',{}).items():
            checked(name,digest)
        actual = {name:[a.strip() for a in axes.split(',') if a.strip()]
                  for name,axes in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S)}
        actual.update({name:[] for name in re.findall(r"'([^']+)' does not depend on any axioms",log)})
        declared = receipt.get('roots',receipt.get('queried_roots'))
        if set(actual) != set(declared) or len(actual) != row['queried_count']:
            raise ValueError('queried root coverage')
        for name,axes in actual.items():
            if set(axes) != set(declared[name]) or not set(axes) <= {'propext','Classical.choice','Quot.sound'}:
                raise ValueError('actual axiom set: '+name)
        if re.search(r'error:|sorryAx|Lean.ofReduceBool',log):
            raise ValueError('failed proof log')
        if row['roots'] != {name:relocate(name,{},namespaces).strip() for name in actual}:
            raise ValueError('exact 128-root relocation')
        if records[row['source']]['source_sha256'] != row['source_sha256']:
            raise ValueError('acceptance source binding')
        total += len(actual)
    if total != 128 or len(root_check['roots']) != 128:
        raise ValueError('all128 actual queried roots')
    return manifest


def verify_numerical():
    docs = [read_json(ROOT/TOY),read_json(ROOT/CHECKER)]
    for doc in docs:
        original = checked(doc['source'],doc['source_sha256']).read_text()
        target = checked(doc['target'],doc['target_sha256']).read_text()
        body = original.split(doc['cli_marker'],1)[0]+'\n'
        if body == original+'\n':
            raise ValueError('declared CLI boundary missing')
        for before,after in doc['metadata_replacements'].items():
            if body.count(before) != 1:
                raise ValueError('exact metadata replacement')
            body = body.replace(before,after)
        if body != target or ast_dump(body) != ast_dump(target):
            raise ValueError('numerical body changed')
        if hashlib.sha256(ast_dump(body).encode()).hexdigest() != doc['transformed_module_ast_sha256']:
            raise ValueError('AST provenance')
        if functions(target) != doc['functions_sha256']:
            raise ValueError('function-body provenance')
        if doc['exact_manifest_source_paths'] != sorted(required_sources()):
            raise ValueError('complete sixty-source provenance')
        for kind in ('raw_model','raw_audit'):
            checked(doc[kind],doc[kind+'_sha256'])
        for name,digest in doc['protocol_source_sha256'].items():
            checked(name,digest)
    if docs[0]['metadata_replacements'] != {}:
        raise ValueError('producer body must only lose CLI')
    expected_replacements = {
        'ROOT = Path(__file__).resolve().parents[2]':'ROOT = Path(__file__).resolve().parents[1]',
        "PRODUCER = ROOT/'review/exploration/P50_COUNT_MODELS.py'":"PRODUCER = ROOT/'src/six_birds_bh/counting.py'"}
    if docs[1]['metadata_replacements'] != expected_replacements:
        raise ValueError('only two auditor metadata changes allowed')
    for node in ast.walk(ast.parse((ROOT/docs[1]['target']).read_text())):
        if isinstance(node,ast.Import):
            names = [item.name for item in node.names]
        elif isinstance(node,ast.ImportFrom):
            names = [node.module or '']
        else:
            continue
        if any('sympy' in name or 'six_birds_bh' in name or 'P50_COUNT_MODELS' in name for name in names):
            raise ValueError('independent checker imports producer')
    report = read_json(ROOT/docs[1]['raw_audit'])
    if report['status'] != 'PASS' or report['mutation_count'] != 47 or len(report['mutations_rejected']) != 47:
        raise ValueError('frozen47-mutation audit')
    checked(docs[0]['source'],report['producer_sha256'])
    checked(docs[1]['source'],report['auditor_sha256'])
    checked(docs[1]['raw_model'],report['model_sha256'])
    if set(report['proof_source_sha256']) != set(expected_pairs()):
        raise ValueError('raw audit14proof coverage')
    for name,digest in report['proof_source_sha256'].items():
        checked(name,digest)


def main():
    verify_promotion()
    verify_numerical()
    print('PASS:14 exact counting proof relocations/128 actual roots; unchanged independent arithmetic; complete60source protocol.')


if __name__ == '__main__':
    main()
