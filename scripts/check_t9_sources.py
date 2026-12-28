#!/usr/bin/env python3
"""Check source ownership of the staged T9 proofs without claiming completion."""
import ast,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def checked(name,digest):
 p=ROOT/name;assert sha(p)==digest,name;return p
def relocate(text,m):
 lines=[]
 for line in text.splitlines():
  if line.startswith('#print axioms '):continue
  if line.startswith('import '):line='import '+m['import_module_map'].get(line[7:],line[7:])
  else:
   for old in sorted(m['namespace_map'],key=len,reverse=True):line=line.replace(old,m['namespace_map'][old])
  lines.append(line)
 return '\n'.join(lines)+'\n'
def main():
 s=json.loads((ROOT/'docs/sources/P43_T9_SOURCE_SELECTION.json').read_text())
 checked(s['source_selection'],s['source_selection_sha256'])
 original=json.loads(checked(s['F36_selection'],s['F36_selection_sha256']).read_text())
 targets=set()
 for row in s['files']:
  checked(row['staged'],row['sha256']);checked(row['target'],row['sha256'])
  assert row['unchanged_bytes'];targets.add(row['target'])
 assert len(targets)==2 and targets=={str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/antilocalization').rglob('*.lean')}
 owner=s['reused_owner'];checked(owner['target'],owner['sha256'])
 assert owner['not_modified'] and owner['not_current_full_upstream']
 assert original['files'][0]['selected_owner_sha256']==owner['sha256']
 m=json.loads((ROOT/'docs/sources/P43_T9_PROMOTION.json').read_text());owned=set()
 assert m['namespace_replacement_order']=='longest first'
 for row in m['files']:
  source=checked(row['source'],row['source_sha256']);target=checked(row['target'],row['target_sha256'])
  assert relocate(source.read_text(),m)==target.read_text(),row['target']
  assert row['owned_adaptation'] and not row['proof_body_changes']
  receipt=json.loads(checked(row['source_receipt'],row['source_receipt_sha256']).read_text())
  assert receipt['status'].startswith('PASS')
  if 'source_sha256' in receipt:assert receipt['source_sha256']==row['source_sha256']
  else:assert all(v['exit_code']==0 for v in receipt['results'])
  owned.add(row['target'])
 actual={str(p.relative_to(ROOT)) for folder in ['Localization','Completion'] for p in (ROOT/'lean/SixBirdsBH/Singularity'/folder).rglob('*.lean')}
 crowding=ROOT/'lean/SixBirdsBH/Singularity/Crowding.lean'
 if crowding.exists():actual.add(str(crowding.relative_to(ROOT)))
 for row in m.get('additional_owned_construction',[]):
  checked(row['target'],row['target_sha256']);owned.add(row['target']);actual.add(row['target'])
 assert owned==actual,(owned-actual,actual-owned)
 if 'crowding_original_adaptation' in m:
  c=m['crowding_original_adaptation']
  selection=json.loads(checked(c['source_selection'],c['source_selection_sha256']).read_text())
  original=checked(c['original_archive'],c['original_archive_sha256']).read_text()
  adapted=checked(selection['adapted'],selection['adapted_sha256']).read_text()
  assert c['original_archive_sha256']==selection['original_sha256']
  pattern=re.compile(r'(?m)^(?:noncomputable )?(?:def|theorem|lemma) ([A-Za-z0-9_]+)\b')
  declarations=list(pattern.finditer(original));assert len(declarations)==20
  assert [x.group(1) for x in declarations]==selection['declarations']
  for i,start in enumerate(declarations):
   block=original[start.start():declarations[i+1].start() if i+1<len(declarations) else len(original)]
   block=block.split('\nend SixBirdsNoGo.RealProbability')[0].rstrip()
   while block.endswith('-/'):block=block[:block.rfind('/-')].rstrip()
   block=block.replace('Law.ext','law_ext').replace('.sum_one','.total')
   block=re.sub(r'\bLaw\b','FiniteLaw',block)
   block=re.sub(r'\bmixture\b','FiniteLaw.mixture',block)
   assert block in adapted,start.group(1)
  checked(selection['owned_law']['path'],selection['owned_law']['sha256'])
 def functions(path):
  text=path.read_text();lines=text.splitlines(True)
  return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
 toy_path=ROOT/'docs/sources/P43_T9_TOY_CONSTRUCTION.json'
 if toy_path.exists():
  toy=json.loads(toy_path.read_text());count=0
  for group in toy['source_function_groups']:
   old=functions(checked(group['source'],group['source_sha256']))
   new=functions(ROOT/group.get('target',toy['target']))
   for name in group['selected_function_names']:assert old[name]==new[name],name
   assert group['function_bodies_unchanged'];count+=len(group['selected_function_names'])
  assert count==23
 checker_path=ROOT/'docs/sources/P43_T9_CHECKER_CONSTRUCTION.json'
 if checker_path.exists():
  c=json.loads(checker_path.read_text());old=functions(checked(c['source'],c['source_sha256']));new=functions(ROOT/c['target'])
  for name in c['function_names']:
   body=old[name]
   for before,after in c['source_metadata_replacement'].items():body=body.replace(before,after)
   assert body==new[name],name
  cc=c['statistical_crowding'];old=functions(checked(cc['source'],cc['source_sha256']))
  for name in cc['function_names']:assert old[name]==new[name],name
 print(f'PASS: two unchanged spectral imports, one reused F2 owner and {len(owned)} explicitly owned T9 adaptations; full packet gate separate.')
if __name__=='__main__':main()
