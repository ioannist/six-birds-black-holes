#!/usr/bin/env python3
"""Validate exact B3 imports, reused owners and owned T7 adaptations."""
import ast,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def checked(name,digest):
 p=ROOT/name;assert sha(p)==digest,name;return p
def nonblank(text):return [s for s in text.splitlines() if s.strip()]
def relocate(text,m):
 answer=[]
 for line in text.splitlines():
  if line.startswith('#print axioms '):continue
  if line.startswith('import '):
   name=line[len('import '):];line='import '+m['import_module_map'].get(name,name)
  else:
   for old,new in m['namespace_map'].items():line=line.replace(old,new)
   for old,new in m['comment_replacements'].items():line=line.replace(old,new)
  answer.append(line)
 return '\n'.join(answer)+'\n'
def functions(path):
 text=path.read_text();lines=text.splitlines(True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def main():
 selection=json.loads((ROOT/'docs/sources/P41_INTERIOR_SOURCE_SELECTION.json').read_text())
 raw=json.loads(checked(selection['source_selection'],selection['source_selection_sha256']).read_text())
 checked(selection['rebase_manifest'],selection['rebase_manifest_sha256'])
 targets=set()
 for row in selection['files']:
  checked(row['staged'],row['sha256']);checked(row['target'],row['sha256'])
  assert row['unchanged_bytes'] and raw['files'][row['module']]['sha256']==row['sha256']
  targets.add(row['target'])
 assert len(targets)==21 and targets=={str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/flattening').rglob('*.lean')}
 assert len(selection['existing_owners'])==4
 for row in selection['existing_owners']:
  checked(row['target'],row['sha256']);assert row['not_modified']
 m=json.loads((ROOT/'docs/sources/P41_INTERIOR_PROMOTION.json').read_text())
 compat=json.loads(checked(m['source_compatibility_manifest'],m['source_compatibility_manifest_sha256']).read_text())
 owned=set()
 for row in m['files']:
  source=checked(row['source'],row['source_sha256']);p=checked(row['target'],row['target_sha256'])
  assert nonblank(relocate(source.read_text(),m))==nonblank(p.read_text()),row['target']
  assert row['owned_adaptation'] and row['proof_body_changes_after_checked_compatibility'] is False
  if 'raw_rebased' in row:
   checked(row['raw_rebased'],row['raw_rebased_sha256'])
  if 'source_receipt' in row:
   receipt=json.loads(checked(row['source_receipt'],row['source_receipt_sha256']).read_text())
   assert (receipt.get('exit_code')==0 or receipt.get('status')=='PASS') and receipt['source_sha256']==row['source_sha256']
  owned.add(row['target'])
 t=m['threshold'];source=checked(t['source'],t['source_sha256']).read_text()
 body=source[source.index(t['start_marker']):source.index(t['end_marker'])]
 expected='import SixBirdsBH.Interior.Tolerance.Diameter\n\nnamespace SixBirdsBH.Interior.Tolerance\nvariable {X Q R : Type}\n\n'+relocate(body,m)+'\nend SixBirdsBH.Interior.Tolerance\n'
 assert nonblank(expected)==nonblank(checked(t['target'],t['target_sha256']).read_text())
 assert t['exact_declaration_extraction'];owned.add(t['target'])
 for row in m.get('additional_owned_construction',[]):
  checked(row['target'],row['target_sha256']);owned.add(row['target'])
 assert owned=={str(p.relative_to(ROOT)) for p in (ROOT/'lean/SixBirdsBH/Interior').rglob('*.lean')}
 for row in m.get('source_receipts',[]):
  receipt=json.loads(checked(row['path'],row['sha256']).read_text())
  assert receipt['status'].startswith('PASS')
 for row in m.get('independent_reviews',[]):checked(row['path'],row['sha256'])
 if 'zero_selection' in m:
  z=m['zero_selection'];selection=json.loads(checked(z['path'],z['sha256']).read_text())
  zero=checked(selection['source'],selection['source_sha256']).read_text()
  assert len(selection['selection'])==3
  for row in selection['selection']:
   raw=checked(row['raw_rebased'],row['raw_rebased_sha256']).read_text().splitlines(True)
   declaration=''.join(raw[row['original_start_line']-1:row['original_end_line']]).rstrip()+'\n'
   assert hashlib.sha256(declaration.encode()).hexdigest()==row['declaration_text_sha256']
   assert declaration.strip() in zero,row['declaration']
 toy=json.loads((ROOT/'docs/sources/P41_INTERIOR_TOY_CONSTRUCTION.json').read_text())
 old=functions(checked(toy['source'],toy['source_sha256']));new=functions(ROOT/toy['target'])
 assert len(toy['selected_function_names'])==12
 for name in toy['selected_function_names']:assert old[name]==new[name],name
 assert toy['function_bodies_unchanged']
 print(f'PASS: 21 exact B3 imports, 4 existing owners, {len(owned)} owned T7 adaptations and 12 unchanged toy functions.')
if __name__=='__main__':main()
