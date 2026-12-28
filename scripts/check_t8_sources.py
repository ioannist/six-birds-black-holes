#!/usr/bin/env python3
"""Verify ownership-safe exact finite T8 proof relocation and source evidence."""
import ast
import hashlib
import json
import re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def checked(name,digest):
 p=ROOT/name
 assert sha(p)==digest,name
 return p

def relocate(text,m):
 lines=[]
 for line in text.splitlines():
  if line.startswith('import '):
   line='import '+m['import_module_map'].get(line[7:],line[7:])
  else:
   for old in sorted(m['namespace_map'],key=len,reverse=True):
    line=line.replace(old,m['namespace_map'][old])
  lines.append(line)
 return '\n'.join(lines)+'\n'

def main():
 m=json.loads((ROOT/'docs/sources/P49_PROMOTION.json').read_text())
 assert len(m['files'])==17 and m['new_owned_source_adapters']==7 and m['new_owned_proof_leaves']==10
 checked(m['source_selection'],m['source_selection_sha256'])
 checked(m['fresh_source_receipt'],m['fresh_source_receipt_sha256'])
 checked(m['staging_script'],m['staging_script_sha256'])
 owned=set();selected=0;leaves=0
 spt6=json.loads((ROOT/'review/exploration/P49_SPT6_CHECK.json').read_text())
 source_check=json.loads((ROOT/m['fresh_source_receipt']).read_text())
 for row in m['files']:
  source=checked(row['source'],row['source_sha256'])
  target=checked(row['target'],row['target_sha256'])
  assert relocate(source.read_text(),m)==target.read_text(),row['target']
  assert row['owned_adaptation'] and not row['proof_body_changes']
  assert not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide|sorryAx)\b',target.read_text(),re.M)
  assert 'SixBirdsBH.Research.' not in target.read_text() and not re.search(r'\bP49\w*',target.read_text())
  assert row['target'] not in owned
  owned.add(row['target'])
  if row['kind']=='selected_source_owned_adapter':
   selected+=1
   original=checked(row['raw'],row['raw_sha256']).read_text()
   for a in row['prior_adaptations']:original=original.replace(a['old'],a['new'])
   assert original==source.read_text(),row['source']
   receipt=next(r for r in source_check['checked'] if r['source']==row['source'])
   assert receipt['exit_code']==0 and receipt['source_sha256']==row['source_sha256']
  else:
   assert row['kind']=='proof_leaf';leaves+=1
   receipt=json.loads(checked(row['receipt'],row['receipt_sha256']).read_text())
   if 'checks' in receipt:receipt=next(r for r in receipt['checks'] if r['source']==row['source'])
   assert receipt['exit_code']==0 and receipt['source_sha256']==row['source_sha256']
 assert selected==7 and leaves==10
 expected={str(p.relative_to(ROOT)) for p in (ROOT/'lean/SixBirdsBH/Decoding/Surrogate').rglob('*.lean')}
 expected|={str(p.relative_to(ROOT)) for p in (ROOT/'lean/SixBirdsBH/Decoding/Memory').rglob('*.lean')}
 expected|={'lean/SixBirdsBH/Decoding/'+n+'.lean' for n in ['Address','AddressWitness','T8','T8Bridges','SweepAdapter','Sweep']}
 assert owned==expected and len(expected)==17
 previous=json.loads((ROOT/'review/execution/P48_T5_AXIOMS.json').read_text())
 for row in m['existing_atlas_owners_reused']:
  checked(row['owner'],row['owner_sha256']);checked(row['selected_raw'],row['selected_raw_sha256'])
  assert previous['source_sha256'][row['owner']]==row['owner_sha256']
 assert len(m['existing_atlas_owners_reused'])==3
 for row in m['unused_receipt_owners_preserved']:
  checked(row['existing_owner'],row['sha256'])
  assert not row['copied'] and not row['selected_by_minimal_closure']
 assert len(m['unused_receipt_owners_preserved'])==4
 lake=(ROOT/'lean/lakefile.toml').read_text()
 assert 'name = "SurrogatePackaging"' not in lake and 'name = "QuotientAtlas"' not in lake
 accounting=m['explicit_root_accounting']
 assert accounting['frozen_staged_total']==84 and accounting['proof_leaf_roots']==65 and accounting['selected_source_endpoints']==19
 toy_path=ROOT/'docs/sources/P49_T8_TOY_CONSTRUCTION.json'
 checker_path=ROOT/'docs/sources/P49_T8_CHECKER_CONSTRUCTION.json'
 if toy_path.exists() or checker_path.exists():
  assert toy_path.exists() and checker_path.exists(),'incomplete T8 model integration'
  toy=json.loads(toy_path.read_text());checker=json.loads(checker_path.read_text())
  def ast_dump(text):return ast.dump(ast.parse(text),include_attributes=False)
  source=checked(toy['source'],toy['source_sha256']).read_text()
  target=checked(toy['target'],toy['target_sha256']).read_text()
  prefix=source.split("\nif __name__==",1)[0]+'\n'
  assert ast_dump(prefix)==ast_dump(target),'producer arithmetic changed'
  assert hashlib.sha256(ast_dump(prefix).encode()).hexdigest()==toy['transformed_module_ast_sha256']
  source=checked(checker['source'],checker['source_sha256']).read_text()
  target=checked(checker['target'],checker['target_sha256']).read_text()
  prefix=source.split('\ndef main():',1)[0]+'\n'
  for before,after in checker['metadata_replacements'].items():
   assert before in prefix,before
   prefix=prefix.replace(before,after)
  assert ast_dump(prefix)==ast_dump(target),'checker arithmetic changed'
  assert hashlib.sha256(ast_dump(prefix).encode()).hexdigest()==checker['transformed_module_ast_sha256']
  for row in [toy,checker]:
   for kind in ['checkpoint','raw_model','raw_audit']:
    checked(row[kind],row[kind+'_sha256'])
   raw_check=json.loads((ROOT/row['checkpoint']).read_text())
   assert raw_check['status'].startswith('PASS') and raw_check['byte_identical_regeneration']
   assert raw_check['all_mutations_rejected'] and raw_check['mutation_count']==row['mutation_count']==46
   for name,digest in raw_check['files'].items():checked(name,digest)
   for run in raw_check['runs']:
    assert run['exit_code']==0
    checked(run['log'],run['log_sha256'])
   text=(ROOT/row['target']).read_text()
   functions={n.name:n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
   assert set(functions)==set(row['functions_sha256'])
   for name,digest in row['functions_sha256'].items():
    assert hashlib.sha256(ast.get_source_segment(text,functions[name]).encode()).hexdigest()==digest,name
   for name,digest in row['protocol_source_sha256'].items():checked(name,digest)
  assert len(toy['exact_manifest_source_paths'])==65
  assert toy['exact_manifest_source_paths']==checker['exact_manifest_source_paths']
  tree=ast.parse(target)
  for node in ast.walk(tree):
   if isinstance(node,ast.Import):names=[r.name for r in node.names]
   elif isinstance(node,ast.ImportFrom):names=[node.module or '']
   else:continue
   assert all('sympy' not in name and 'six_birds_bh' not in name and 'P49_T8_MODELS' not in name for name in names)
 print('PASS:17 exact owned T8 relocations,3 unchanged Atlas owners,4 uncopied common owners and84 root mappings; full checkpoint still required.')
if __name__=='__main__':main()
