#!/usr/bin/env python3
"""Validate finite T5 proof ownership and exact model/checker adaptations."""
import ast,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def checked(name,digest):
 p=ROOT/name;assert sha(p)==digest,name;return p
def dump(body):return ast.dump(ast.Module(body=body,type_ignores=[]),include_attributes=False)
def digest_ast(body):return hashlib.sha256(dump(body).encode()).hexdigest()
def main():
 m=json.loads((ROOT/'docs/sources/P48_T5_PROMOTION.json').read_text())
 def relocate(text):
  answer=[]
  for line in text.splitlines():
   if line.startswith('#print axioms '):continue
   if line.startswith('import '):line='import '+m['import_module_map'].get(line[7:],line[7:])
   else:
    for old in sorted(m['namespace_map'],key=len,reverse=True):line=line.replace(old,m['namespace_map'][old])
   answer.append(line)
  return '\n'.join(answer)+'\n'
 owned=set()
 for row in m['files']:
  source=checked(row['source'],row['source_sha256'])
  target=checked(row['target'],row['target_sha256'])
  assert relocate(source.read_text())==target.read_text(),row['target']
  receipt=json.loads(checked(row['source_receipt'],row['source_receipt_sha256']).read_text())
  assert receipt['status'].startswith('PASS') and receipt['exit_code']==0
  assert receipt['source_sha256']==row['source_sha256']
  assert row['owned_adaptation'] and not row['proof_body_changes']
  owned.add(row['target'])
 assert len(owned)==14
 for row in m['additional_owned_construction']:
  checked(row['target'],row['target_sha256']);owned.add(row['target'])
 actual={str(p.relative_to(ROOT)) for folder in ['Cech','Island']
         for p in (ROOT/'lean/SixBirdsBH/Access'/folder).rglob('*.lean')}
 actual.update(['lean/SixBirdsBH/Access/Cech.lean','lean/SixBirdsBH/Access/IslandGrowth.lean'])
 assert owned==actual and len(owned)==16
 checked(m['existing_owner_reused'],m['existing_owner_sha256'])
 for row in m['independent_reviews']:checked(row['path'],row['sha256'])
 toy=json.loads((ROOT/'docs/sources/P48_T5_TOY_CONSTRUCTION.json').read_text())
 assert len(toy['producer_adaptations'])==3
 for row in toy['producer_adaptations']:
  source=checked(row['source'],row['source_sha256']).read_text()
  target=checked(row['target'],row['target_sha256']).read_text()
  if 'source_numeric_statements_ast_sha256' in row:
   old=ast.parse(source).body;new=ast.parse(target).body
   imports=[n for n in old if isinstance(n,(ast.Import,ast.ImportFrom))]
   numeric=[n for n in old if not isinstance(n,(ast.Import,ast.ImportFrom))][:-3]
   assert dump(imports)==dump([n for n in new if isinstance(n,(ast.Import,ast.ImportFrom))])
   factories=[n for n in new if isinstance(n,ast.FunctionDef)]
   assert len(factories)==1 and factories[0].name=='produce'
   factory=factories[0]
   assert dump(numeric)==dump(factory.body[:-1])
   assert isinstance(factory.body[-1],ast.Return)
   assert ast.dump(factory.body[-1].value)==ast.dump(ast.parse('serial(out)',mode='eval').body)
   assert digest_ast(numeric)==row['source_numeric_statements_ast_sha256']
   assert digest_ast(factory.body[:-1])==row['target_factory_statements_ast_sha256']
   assert len(new)==len(imports)+1
  else:
   for old,new in row.get('metadata_path_substitutions',{}).items():
    assert old in source;source=source.replace(old,new)
   body=ast.parse(source).body
   assert isinstance(body[-1],ast.If)
   body=body[:-1]
   if 'main I/O function' in row['removed_cli_nodes']:
    body=[n for n in body if not isinstance(n,ast.FunctionDef) or n.name!='main']
   assert dump(body)==dump(ast.parse(target).body),row['target']
   assert digest_ast(body)==row['transformed_module_ast_sha256']
 for name,digest in toy['runners'].items():checked(name,digest)
 c=json.loads((ROOT/'docs/sources/P48_T5_CHECKER_CONSTRUCTION.json').read_text())
 assert len(c['mechanical_adaptations'])==2
 for row in c['mechanical_adaptations']:
  source=checked(row['source'],row['source_sha256']).read_text()
  target=checked(row['target'],row['target_sha256']).read_text()
  prefix=source.split('\ndef main():',1)[0]
  assert prefix!=source
  for before,after in row['metadata_replacements'].items():
   assert before in prefix,before;prefix=prefix.replace(before,after)
  assert prefix+row['appended_comment']==target,row['target']
  assert row['arithmetic_and_mutation_functions_preserved']
 new=c['new_support_checker'];checked(new['target'],new['target_sha256'])
 checked(new['producer_schema_authority'],new['producer_schema_authority_sha256'])
 assert not new['frozen_independent_P44_auditor_exists']
 assert new['schema_reference_is_not_arithmetic_authority']
 for row in c['mechanical_adaptations']+[new]:
  content=(ROOT/row['target']).read_text()
  functions={n.name:n for n in ast.parse(content).body if isinstance(n,ast.FunctionDef)}
  assert set(functions)==set(row['functions_sha256']),row['target']
  for name,digest in row['functions_sha256'].items():
   assert hashlib.sha256(ast.get_source_segment(content,functions[name]).encode()).hexdigest()==digest,name
 for name,digest in c['wrappers'].items():checked(name,digest)
 assert set(c['outer_protocol']['exact_manifest_source_paths'])==set(toy['manifest_protocol']['nonproof_sources'])|owned
 # Inspect all arithmetic authorities themselves, not merely their wrappers.
 for path in ['scripts/check_cech_support_core.py','scripts/check_cech_comparison_core.py',
              'scripts/check_island_growth_core.py']:
  tree=ast.parse((ROOT/path).read_text())
  for node in ast.walk(tree):
   if isinstance(node,ast.Import):names=[x.name for x in node.names]
   elif isinstance(node,ast.ImportFrom):names=[node.module or '']
   else:continue
   assert all('six_birds_bh' not in n and 'sympy' not in n and 'run_' not in n for n in names),path
 print('PASS:14 exact proof relocations,2 assemblies,unchanged existing owner,3 producer adaptations and3 independent checker cores; original row completion needs full checkpoint.')
if __name__=='__main__':main()
