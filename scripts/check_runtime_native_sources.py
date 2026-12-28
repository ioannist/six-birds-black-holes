#!/usr/bin/env python3
"""UNEXECUTED P269 runtime input/output/record source/proper checker candidate.

Only repository evidence is read. Historical raw/private exports and proper
cache artifacts are documentary hashes, never opened. The frozen acquisition wrapper's DATA-ONLY
qualified-owner union is reused; its observer/check(), old guards, raw helpers,
compilers, scientific engines and numerical-source gate are NOT executed.
The old full proof chains and independent primary numerical gate remain separate
root integration obligations; this check does not replace either.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
SELECTION='docs/sources/P269_RUNTIME_NATIVE_SOURCE_SELECTION.json'
SELECTION_SHA='ed518bcd7ee1012f8107f63326653a6d6c8b86b8a7dd5c08d555d30e95eefbf0'
PROMOTION='docs/sources/P269_RUNTIME_NATIVE_PROMOTION.json'
BUILD='review/execution/P269_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P269_STAGE.py'
SELF='scripts/check_runtime_native_sources.py'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
PROPOSAL='review/execution/P265_RUNTIME_OWNERSHIP_PROPOSAL_v02.json'
PROPOSAL_SHA='1f81090a384a6437882ff6f96b1555258d962eca26639057f3fefdad7854ae4e'
MAPPING='review/execution/P269_ROOT_COMBINED_MAPPING_ACCEPTANCE_v01.json'
MAPPING_SHA='e4c8e71af69728d82dfaf4330d7ee751387b5d1dcaa51107dbfdcb908610a592'
BASE_GUARD='scripts/check_literal_native_sources.py'
BASE_GUARD_SHA='9881e456020de7eaf6b4199cc9320dc531ab5a0bc2c884d6e68bf45a1666f6e3'
BASE_PROMOTION='docs/sources/P259_LITERAL_NATIVE_PROMOTION.json'
JOINT='scripts/check_joint_proof_chain.py'
JOINT_SHA='928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b'
ALLOWED={'propext','Classical.choice','Quot.sound'}
LIVE={'lean/SixBirdsBH/Theory.lean','scripts/check_sources.py','scripts/check_theory_integration.py','scripts/audit_lean.py','Makefile','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}
REVIEWS={'review/P257_ROOT_RAW_ACCEPTANCE_v01.json': 'ROOT_ACCEPTED_RAW_ORIGINAL_SELECTED_INPUT_RUNTIME_PROOFS', 'review/P257_ORIGINAL_INPUT_PROOF_REVIEW_CHECK.json': 'PASS_RAW_ORIGINAL_SELECTED_INPUT_RUNTIME_PROOF_REVIEW', 'review/P262_ROOT_RAW_ACCEPTANCE_v01.json': 'ROOT_ACCEPTED_RAW_ACTUAL_RUNTIME_NATIVE_OUTPUT_JOIN', 'review/P262_OUTPUT_CHANNEL_PROOF_REVIEW_CHECK.json': 'PASS_RAW_ACTUAL_RUNTIME_NATIVE_OUTPUT_JOIN_PROOF_REVIEW', 'review/P264_ROOT_RAW_ACCEPTANCE_v01.json': 'ROOT_ACCEPTED_RAW_ACTUAL_NUMERIC_SELECTED_Z_REFERENCE_RECORD', 'review/P264_NUMERIC_RECORD_PROOF_REVIEW_CHECK.json': 'PASS_RAW_ACTUAL_NUMERIC_SELECTED_Z_REFERENCE_RECORD_PROOF_REVIEW', 'review/P259_ROOT_COMPONENT_ACCEPTANCE_v01.json': 'PASS_REVIEWED_PROPER_LITERAL_NATIVE_COMPONENT'}
COMMON_RAW={'actual_Lean_source_graph','actual_raw_dependency_modules','bindings_stable','command','compiler_samples','controller_snapshot','controller_snapshot_sha256','controller_source','elapsed_seconds','environment_overrides','expected_roots','export','export_sha256','full_goal_complete','log','log_sha256','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','monitor_errors','private_dependencies','queried_root_count','queried_roots','schema','size5_members_evaluated','snapshot','snapshot_sha256','source','source_bindings','source_sha256','status','terminal_exit_code','P9_LAYER_complete'}
GROUPS={'P257_': ('p257-whole-chart-focused-kernel-check-v1', {'member_factory_or_numerical_evaluation', 'literal_native_packet_complete'}), 'P262_': ('p262-whole-chart-focused-kernel-check-v1', {'member_factory_or_numerical_evaluation', 'literal_native_packet_complete'}), 'P264_': ('p264-whole-chart-focused-kernel-check-v1', {'member_factory_or_numerical_evaluation', 'literal_native_packet_complete'})}
OWN={'P257_ORIGINAL_INPUT_JOIN': 'SixBirdsBH.Decoding.RuntimeInput.Join', 'P257_ORIGINAL_INPUT_NUMERIC': 'SixBirdsBH.Decoding.RuntimeInput.Numeric', 'P257_ORIGINAL_INPUT_SOURCE': 'SixBirdsBH.Decoding.RuntimeInput.Source', 'P257_ORIGINAL_INPUT_TRANSPORT': 'SixBirdsBH.Decoding.RuntimeInput.Transport', 'P262_OUTPUT_CHANNEL_CHANNEL': 'SixBirdsBH.Decoding.RuntimeOutput.Channel', 'P262_OUTPUT_CHANNEL_CHART': 'SixBirdsBH.Decoding.RuntimeOutput.Chart', 'P262_OUTPUT_CHANNEL_PREPARE': 'SixBirdsBH.Decoding.RuntimeOutput.Prepare', 'P262_OUTPUT_CHANNEL_RETURN': 'SixBirdsBH.Decoding.RuntimeOutput.Return', 'P264_NUMERIC_RECORD_LIFT': 'SixBirdsBH.Decoding.RuntimeRecord.Lift', 'P264_NUMERIC_RECORD_NATIVE': 'SixBirdsBH.Decoding.RuntimeRecord.Native', 'P264_NUMERIC_RECORD_REALIZED': 'SixBirdsBH.Decoding.RuntimeRecord.Realized', 'P264_NUMERIC_RECORD_RETURN': 'SixBirdsBH.Decoding.RuntimeRecord.Return', 'P264_NUMERIC_RECORD_TERMINAL': 'SixBirdsBH.Decoding.RuntimeRecord.Terminal', 'P264_NUMERIC_RECORD_ZENTRY': 'SixBirdsBH.Decoding.RuntimeRecord.ZEntry'}
FOREIGN={'P253_LITERAL_NATIVE_AXES': 'SixBirdsBH.Decoding.LiteralNative.Axes', 'P253_LITERAL_NATIVE_EF': 'SixBirdsBH.Decoding.LiteralNative.EF', 'P253_LITERAL_NATIVE_JOINT': 'SixBirdsBH.Decoding.LiteralNative.Joint', 'P253_LITERAL_NATIVE_ORDERED': 'SixBirdsBH.Decoding.LiteralNative.Ordered', 'P253_LITERAL_NATIVE_OUTPUT': 'SixBirdsBH.Decoding.LiteralNative.Output', 'P253_LITERAL_NATIVE_PRODUCT': 'SixBirdsBH.Decoding.LiteralNative.Product', 'P253_LITERAL_NATIVE_PURIFIED': 'SixBirdsBH.Decoding.LiteralNative.Purified', 'P253_LITERAL_NATIVE_RETURN': 'SixBirdsBH.Decoding.LiteralNative.Return', 'P253_LITERAL_NATIVE_TERMINAL': 'SixBirdsBH.Decoding.LiteralNative.Terminal', 'P254_LITERAL_CHART_NUMERIC': 'SixBirdsBH.Decoding.LiteralChart.Numeric', 'P254_LITERAL_CHART_READOUT': 'SixBirdsBH.Decoding.LiteralChart.Readout', 'P254_LITERAL_CHART_SELECTED': 'SixBirdsBH.Decoding.LiteralChart.Selected'}
IMPORTS=dict(FOREIGN,**OWN)
NS={'SixBirdsBH.Research.LiteralChart': 'SixBirdsBH.Decoding.LiteralChart', 'SixBirdsBH.Research.LiteralNative': 'SixBirdsBH.Decoding.LiteralNative', 'SixBirdsBH.Research.NumericRecord': 'SixBirdsBH.Decoding.RuntimeRecord', 'SixBirdsBH.Research.OriginalInput': 'SixBirdsBH.Decoding.RuntimeInput', 'SixBirdsBH.Research.OutputJoin': 'SixBirdsBH.Decoding.RuntimeOutput'}
NS_ORDER=['SixBirdsBH.Research.NumericRecord', 'SixBirdsBH.Research.OriginalInput', 'SixBirdsBH.Research.OutputJoin', 'SixBirdsBH.Research.LiteralNative', 'SixBirdsBH.Research.LiteralChart']
ROWS=[('P257_ORIGINAL_INPUT_TRANSPORT', 'review/exploration/P257_ORIGINAL_INPUT_TRANSPORT_v01.json'), ('P257_ORIGINAL_INPUT_SOURCE', 'review/exploration/P257_ORIGINAL_INPUT_SOURCE_v02.json'), ('P257_ORIGINAL_INPUT_JOIN', 'review/exploration/P257_ORIGINAL_INPUT_JOIN_v02.json'), ('P257_ORIGINAL_INPUT_NUMERIC', 'review/exploration/P257_ORIGINAL_INPUT_NUMERIC_v03.json'), ('P262_OUTPUT_CHANNEL_CHART', 'review/exploration/P262_OUTPUT_CHANNEL_CHART_v02.json'), ('P262_OUTPUT_CHANNEL_PREPARE', 'review/exploration/P262_OUTPUT_CHANNEL_PREPARE_v01.json'), ('P262_OUTPUT_CHANNEL_CHANNEL', 'review/exploration/P262_OUTPUT_CHANNEL_CHANNEL_v01.json'), ('P262_OUTPUT_CHANNEL_RETURN', 'review/exploration/P262_OUTPUT_CHANNEL_RETURN_v01.json'), ('P264_NUMERIC_RECORD_ZENTRY', 'review/exploration/P264_NUMERIC_RECORD_ZENTRY_v03.json'), ('P264_NUMERIC_RECORD_REALIZED', 'review/exploration/P264_NUMERIC_RECORD_REALIZED_v03.json'), ('P264_NUMERIC_RECORD_TERMINAL', 'review/exploration/P264_NUMERIC_RECORD_TERMINAL_v02.json'), ('P264_NUMERIC_RECORD_NATIVE', 'review/exploration/P264_NUMERIC_RECORD_NATIVE_v03.json'), ('P264_NUMERIC_RECORD_LIFT', 'review/exploration/P264_NUMERIC_RECORD_LIFT_v02.json'), ('P264_NUMERIC_RECORD_RETURN', 'review/exploration/P264_NUMERIC_RECORD_RETURN_v02.json')]

def need(v,msg):
 if not v:raise ValueError(msg)
def safe(n,exists=True):
 need(type(n)is str and n and not Path(n).is_absolute() and str(Path(n))==n and '..'not in Path(n).parts and '.lake'not in Path(n).parts,'repository path')
 need(n not in LIVE and (n in {'review/execution/P248_FORMAL_INTEGRATED.json','review/execution/P248_v01_RESULT.json'}or not n.startswith(('review/execution/P231_','review/P233_','review/execution/P248_','review/P251_'))),'no live registration/execution authority')
 p=ROOT/n;need(p.resolve()==p and (not exists or p.is_file()),'exact local file '+n);return p
def sha(n):return hashlib.sha256(safe(n).read_bytes()).hexdigest()
def pairs(xs):
 d={}
 for k,v in xs:need(k not in d,'duplicate JSON key');d[k]=v
 return d
def read(n):return json.loads(safe(n).read_text(),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite evidence '+x)))
def check(n,h):
 if n=='review/execution/P248_v01_RESULT.json':need(h=='1b6d5253487e5cac5340fa921860b5a399eccded611e30fa1c5e99c5143dbd85','immutable historical P248 result hash only')
 if n=='review/execution/P248_FORMAL_INTEGRATED.json':need(h=='71e318bf8a46c9759f1f00b93d735036536ffd6809caeb72e0acb9be4f49135a','immutable historical P248 hash only')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)and sha(n)==h,'source binding '+n);return safe(n)
def verify(d):
 need(type(d)is dict,'source binding map')
 for n,h in d.items():check(n,h)
def typed_equal(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return set(a)==set(b)and all(typed_equal(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(typed_equal(x,y)for x,y in zip(a,b))
 return a==b
def axes(d):
 need(type(d)is dict and d,'root map')
 for n,a in d.items():need(type(n)is str and n.startswith('SixBirdsBH.') and type(a)is list and len(a)==len(set(a))and set(a)<=ALLOWED,'qualified standard roots')
 return {n:set(a)for n,a in d.items()}
def printed(text):
 need(not re.search(r'error(?:\([^\n]*\))?:|sorryAx|Lean\.ofReduceBool',text),'clean successful Lean log')
 d={}
 for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S):
  vals=[x.strip()for x in a.split(',')if x.strip()];need(n not in d or set(d[n])==set(vals),'consistent log query replay');d[n]=vals
 for n in re.findall(r"'([^']+)' does not depend on any axioms",text):need(n not in d or not d[n],'consistent empty axioms');d[n]=[]
 axes(d);return d
def imports(text):return re.findall(r'^import[ \t]+([\w.]+)[ \t]*$',text,re.M)
def relocate(text):
 for a in NS_ORDER:text=text.replace(a,NS[a])
 return re.sub(r'^import[ \t]+([\w.]+)[ \t]*$',lambda m:'import '+IMPORTS.get(m[1],m[1]),text,flags=re.M)
def mapped(n):
 for a in NS_ORDER:
  if n.startswith(a+'.'):return NS[a]+n[len(a):]
 raise ValueError('unmapped raw root '+n)
def graph(starts,virtual=None):
 virtual=virtual or {};g={};h={};todo=list(starts)
 while todo:
  n=todo.pop()
  if n in g:continue
  text=virtual[n] if n in virtual else safe(n).read_text();g[n]=imports(text);h[n]=hashlib.sha256(text.encode()).hexdigest()
  for mod in g[n]:
   tail=mod.replace('.','/')+'.lean';cs=['lean/'+tail,'review/exploration/'+tail]+[str(p.relative_to(ROOT))+'/'+tail for p in sorted((ROOT/'lean/vendor').iterdir())if p.is_dir()]
   found=[v for v in cs if v in virtual or safe(v,False).is_file()];need(len(found)<=1,'unique import '+mod)
   if found:todo+=found
   else:need(mod in {'Mathlib','Lean','Init','Std'}or mod.startswith(('Mathlib.','Lean.','Init.','Std.')),'unresolved local import '+mod)
 return dict(sorted(g.items())),dict(sorted(h.items()))
def joint_module():
 check(JOINT,JOINT_SHA);spec=importlib.util.spec_from_file_location('p269_data_only_base_union',safe(JOINT));j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j);return j
def base_union():
 check(BASE_GUARD,BASE_GUARD_SHA)
 spec=importlib.util.spec_from_file_location('p269_data_only_literal_native_union',safe(BASE_GUARD));g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 union,pins=g.qualified_union();j=joint_module()
 need(j.count(union)=={'modules':182,'roots':1123,'documentary_artifacts':910},'actual base qualified union')
 verify(pins);return union,pins

def qualified_queries(text):
 namespace='';stack=[];out=[]
 for line in text.splitlines():
  begin=re.fullmatch(r'(namespace|section)(?:[ \t]+([\w.]+))?[ \t]*',line)
  if begin:
   kind,label=begin.groups();need(kind=='section'or label,'named namespace')
   stack.append((kind,label,namespace))
   if kind=='namespace':namespace=(namespace+'.'if namespace else'')+label
   continue
  end=re.fullmatch(r'end(?:[ \t]+([\w.]+))?[ \t]*',line)
  if end:
   need(stack,'balanced namespace/section end');kind,label,previous=stack.pop()
   need(end[1]is None or end[1]==label,'exact declared namespace/section end')
   namespace=previous;continue
  query=re.fullmatch(r'#print axioms[ \t]+([\w.]+)[ \t]*',line)
  if query:
   n=query[1];need(n.startswith('SixBirdsBH.')or namespace,'qualified raw print query')
   out.append(n if n.startswith('SixBirdsBH.')else namespace+'.'+n)
 need(not stack and not namespace,'closed namespace/section source')
 return out

def raw_rows():
 check(PROPOSAL,PROPOSAL_SHA);check(MAPPING,MAPPING_SHA);p=read(PROPOSAL);m=read(MAPPING)
 need(p['own_import_module_map']==OWN and p['foreign_import_module_map']==FOREIGN and p['namespace_map']==NS and p['namespace_replacement_order']==NS_ORDER,'literal reviewed maps')
 need(m['status']=='ROOT_ACCEPTED_NAMESPACE_ONLY_COMBINED_RUNTIME_NATIVE_MAP_PENDING_BUILD' and type(m['module_count'])is int and m['module_count']==14 and type(m['queried_root_count'])is int and m['queried_root_count']==69,'root mapping scope')
 verify(m['source_sha256']);pins=dict(m['source_sha256']);pins.update({PROPOSAL:PROPOSAL_SHA,MAPPING:MAPPING_SHA})
 proposal_rows={r['raw_module']:r for r in p['files']}
 need(len(proposal_rows)==14 and set(proposal_rows)==set(OWN),'exact reviewed fourteen proposal rows')
 rows=[];allroots={};allreceipts={mod:read(rp)for mod,rp in ROWS}
 old=read(BASE_PROMOTION);need(old['own_import_module_map']==p['accepted_foreign_catalog_all16'],'accepted existing foreign catalog')
 for f in old['files']:
  if f['raw_module']in FOREIGN:
   need(f['owned_module']==FOREIGN[f['raw_module']],'actual proper foreign owner');check(f['target'],f['target_sha256'])
   allreceipts[f['raw_module']]=read(f['source_receipt'])
 for mod,rp in ROWS:
  r=allreceipts[mod];schema,extra=next(v for k,v in GROUPS.items()if mod.startswith(k))
  need(set(r)==COMMON_RAW|extra and r['schema']==schema,'literal 34-key raw protocol '+mod)
  need(r['status']=='PASS' and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual raw success')
  need(r['P9_LAYER_complete']is False and r['full_goal_complete']is False and type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0 and all(r[k]is False for k in extra),'exact raw scope flags')
  src='review/exploration/'+mod+'.lean';need(r['source']==src,'actual raw module path')
  check(src,r['source_sha256']);need(check(r['snapshot'],r['snapshot_sha256']).read_bytes()==safe(src).read_bytes(),'raw snapshot equals selected source')
  need(r['source_sha256']==r['snapshot_sha256'],'raw source/snapshot SHA')
  need(check(r['controller_snapshot'],r['controller_snapshot_sha256']).read_bytes()==safe(r['controller_source']).read_bytes(),'actual controller source snapshot')
  actual=printed(check(r['log'],r['log_sha256']).read_text());qs=qualified_queries(safe(src).read_text())
  need(qs==r['expected_roots'] and axes(actual)==axes(r['queried_roots']) and set(qs)==set(actual),'exact namespace-qualified raw queries/source/log')
  need(type(r['queried_root_count'])is int and r['queried_root_count']==len(actual),'raw root count')
  need(r['environment_overrides']=={'LEAN_NUM_THREADS':'1'} and '-j1'in' '.join(r['command']) and r['command'][-2]=='../'+src and r['command'][-1]==r['export'],'actual raw compiler command')
  need(r['monitor_errors']==[] and type(r['maximum_descendant_compilers_observed'])is int and 0<=r['maximum_descendant_compilers_observed']<=1 and type(r['maximum_repo_compilers_observed'])is int and 0<=r['maximum_repo_compilers_observed']<=2,'raw process observer')
  need(r['compiler_samples']and all(x['LEAN_NUM_THREADS']=='1'for x in r['compiler_samples']),'actual raw single-thread sample')
  verify(r['source_bindings']);pins.update(r['source_bindings'])
  g,gh=graph([src]);need(g==r['actual_Lean_source_graph'],'actual raw source graph')
  deps={v for ds in g.values()for v in ds if v.startswith(('P253_','P254_','P257_','P262_','P264_'))};need(deps==set(r['actual_raw_dependency_modules'])and deps<=set(IMPORTS),'actual raw dependencies')
  need({Path(n).stem for n in r['private_dependencies']}==deps,'historical raw edge coverage')
  need(Path(r['export']).stem==mod and r['export'].startswith('/tmp/')and re.fullmatch('[0-9a-f]{64}',r['export_sha256']),'historical export metadata only')
  for n,h in r['private_dependencies'].items():need(n==allreceipts[Path(n).stem]['export']and h==allreceipts[Path(n).stem]['export_sha256'],'historical dependency selected export hash')
  owned=OWN[mod];target='lean/'+owned.replace('.','/')+'.lean';text=relocate(safe(src).read_text());ownroots={mapped(n):a for n,a in actual.items()}
  need(not set(allroots)&set(ownroots),'unique qualified roots');allroots.update(ownroots)
  row=dict(raw_module=mod,owned_module=owned,source=src,source_sha256=r['source_sha256'],target=target,target_sha256=hashlib.sha256(text.encode()).hexdigest(),source_receipt=rp,source_receipt_sha256=sha(rp),raw_snapshot=r['snapshot'],raw_snapshot_sha256=r['snapshot_sha256'],raw_log=r['log'],raw_log_sha256=r['log_sha256'],raw_controller_source=r['controller_source'],raw_controller_source_sha256=sha(r['controller_source']),raw_controller_snapshot=r['controller_snapshot'],raw_controller_snapshot_sha256=r['controller_snapshot_sha256'],raw_queried_roots=r['queried_roots'],raw_log_queried_roots=actual,owned_queried_roots=ownroots,raw_dependencies=sorted(deps),owned_dependencies=[IMPORTS[d]for d in sorted(deps)],historical_raw_export=r['export'],historical_raw_export_sha256=r['export_sha256'],historical_raw_private_edges=r['private_dependencies'],raw_process_evidence={k:r[k]for k in ['command','environment_overrides','terminal_exit_code','compiler_samples','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','monitor_errors']})
  ver=Path(rp).stem.removeprefix(mod+'_')
  project=mod.split('_',1)[0]
  prefix={'P257':'P257_ORIGINAL_INPUT_','P262':'P262_OUTPUT_CHANNEL_','P264':'P264_NUMERIC_RECORD_'}[project]
  label=mod.removeprefix(prefix);terminal='review/exploration/'+project+'_'+label+'_'+ver+'_TERMINAL.json';handle=terminal.replace('_TERMINAL.json','_HANDLE.json')
  t=read(terminal);h=read(handle)
  need(type(t['session_id'])is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0 and type(t['actual_terminal_chunk'])is str and t['actual_terminal_chunk'] and t['receipt']==rp,'actual selected successful outer terminal')
  need(type(h['session_id'])is int and h['session_id']==t['session_id'],'actual successful owner handle/terminal join')
  need(t['receipt_sha256']==sha(rp),'actual selected terminal/receipt SHA')
  row.update(raw_observed_outer_terminal=terminal,raw_observed_outer_terminal_sha256=sha(terminal),raw_observed_terminal_data=t,raw_observed_owner_handle=handle,raw_observed_owner_handle_sha256=sha(handle))
  proposed=proposal_rows[mod]
  for a,b in [('raw_module','raw_module'),('owned_module','owned_module'),('source','raw_source'),('source_sha256','raw_source_sha256'),('raw_snapshot','raw_snapshot'),('raw_log','raw_log'),('raw_controller_source','raw_controller_source'),('raw_controller_snapshot','raw_controller_snapshot'),('target','target'),('target_sha256','target_sha256'),('source_receipt','receipt'),('source_receipt_sha256','receipt_sha256')]:
   need(row[a]==proposed[b],'exact reviewed proposal row '+mod+' '+a)
  need(axes(row['raw_queried_roots'])==axes(proposed['raw_queried_roots'])and axes(row['owned_queried_roots'])==axes(proposed['owned_queried_roots']),'exact proposal qualified root maps '+mod)
  need(imports(safe(src).read_text())==proposed['raw_imports']and imports(text)==proposed['owned_imports'],'exact proposal raw/owned imports '+mod)
  pins[terminal]=sha(terminal);pins[handle]=sha(handle);rows.append(row)
  for n in[src,rp,r['snapshot'],r['log'],r['controller_source'],r['controller_snapshot']]:pins[n]=sha(n)
 need(len(rows)==14 and len(allroots)==69,'actual new owners/roots')
 for n,status in REVIEWS.items():
  r=read(n);need(r['status']==status,'actual raw/base review status '+n);pins[n]=sha(n)
  verify(r['source_sha256']);pins.update(r['source_sha256'])
  if n in {'review/P257_ORIGINAL_INPUT_PROOF_REVIEW_CHECK.json','review/P262_OUTPUT_CHANNEL_PROOF_REVIEW_CHECK.json','review/P264_NUMERIC_RECORD_PROOF_REVIEW_CHECK.json'}:
   prefix={'review/P257_ORIGINAL_INPUT_PROOF_REVIEW_CHECK.json':'P257_','review/P262_OUTPUT_CHANNEL_PROOF_REVIEW_CHECK.json':'P262_','review/P264_NUMERIC_RECORD_PROOF_REVIEW_CHECK.json':'P264_'}[n]
   expected={k:v for mod,rec in allreceipts.items()if mod.startswith(prefix)for k,v in rec['queried_roots'].items()}
   need(axes(r['queried_roots'])==axes(expected),'independent review actual root set/axes')
 pins[MONITOR]=MONITOR_SHA;check(MONITOR,MONITOR_SHA)
 return rows,allroots,pins

def derive_selection(archive,prior=None):
 rows,roots,pins=raw_rows();base,bp=base_union();pins.update(bp)
 virtual={r['target']:relocate(safe(r['source']).read_text())for r in rows}
 rg,rh=graph([r['source']for r in rows]);og,oh=graph(list(virtual),virtual)
 need(not any(n.startswith('review/exploration/')for n in oh),'owned graph has no raw imports')
 if prior is None:
  prior={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in sorted((ROOT/'lean/SixBirdsBH').rglob('*.lean'))if str(p.relative_to(ROOT))!='lean/SixBirdsBH/Theory.lean' and str(p.relative_to(ROOT))not in virtual}
 else:
  need(type(prior)is dict and all(n.startswith('lean/SixBirdsBH/')and n.endswith('.lean')and n not in virtual and n not in LIVE for n in prior),'frozen prior mathematical-owner inventory')
  verify(prior)
 need(prior==read(PROPOSAL)['prior_owned_math_source_sha256'],'exact approved complete prior mathematical-owner map')
 verify(archive);pins.update(archive);pins.update(rh);pins.update(prior)
 # Topological order is derived from actual raw imports, not installed expected order.
 pending={r['raw_module']:r for r in rows};ordered=[]
 while pending:
  ready=[r for r in pending.values()if not(set(r['raw_dependencies'])&set(pending))];need(ready,'acyclic actual own imports')
  for r in ready:ordered.append(r);pending.pop(r['raw_module'])
 return dict(schema='p269-reviewed-runtime-native-source-selection-v1',status='FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED',module_count=len(rows),curated_root_count=len(roots),leaves=ordered,own_import_module_map=OWN,import_module_map=IMPORTS,foreign_import_module_map=FOREIGN,namespace_map=NS,namespace_replacement_order=NS_ORDER,raw_Lean_source_graph=rg,raw_Lean_source_closure=rh,owned_Lean_source_graph=og,owned_Lean_source_closure=oh,raw_source_count=len(rh),owned_source_count=len(oh),raw_and_owned_union_source_count=len(set(rh)|set(oh)),frozen_evidence=pins,prior_owned_math_source_sha256=prior,historical_registration_evidence=archive,historical_registration_current_path_not_required=True,base_counts={'modules':len(base['owners']),'roots':len(base['roots']),'documentary_artifacts':len(base['documentary'])},new_root_names=sorted(roots),existing_owned_files_modified=[],mathematical_body_changes=False,canonical_validator_requires_private_exports_or_caches=False,proper_build_complete=False,full_checkpoint_complete=False,original_rows_promoted=False,P9_LAYER_complete=False,full_goal_complete=False)

def validate_selection():
 check(SELECTION,SELECTION_SHA);s=read(SELECTION);need(s['schema']=='p269-reviewed-runtime-native-source-selection-v1','selection schema')
 expected=derive_selection(s['historical_registration_evidence'],s['prior_owned_math_source_sha256']);need(s==expected,'complete actual source/config replay')
 return s

def expected_manifest(s):
 d=dict(s);d['files']=d.pop('leaves');d['schema']='p269-proper-runtime-native-promotion-v1';d['status']='STAGED_EXACT_RELOCATION_PROPER_BUILD_PENDING'
 d.update(source_selection=SELECTION,source_selection_sha256=SELECTION_SHA,staging_script=STAGE,staging_script_sha256=sha(STAGE),source_guard=SELF,source_guard_sha256=sha(SELF),process_monitor=MONITOR,process_monitor_sha256=MONITOR_SHA,raw_and_owned_Lean_source_closure=dict(s['raw_Lean_source_closure'],**s['owned_Lean_source_closure']))
 return d

def validate_proper(m):
 b=read(BUILD);need(b['schema']=='p269-proper-runtime-native-build-v1' and b['status']=='PASS'and b['exception']is None and b['source_edits_during_build']is False,'actual proper success')
 need(b['stability_errors']==[] and b['report_authority_hash_role']=='CAPTURED_BEFORE_BUILD','successful build has no stability observation errors')
 need(all(b[k]is False for k in ['full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'proper-only scope flags explicitly false')
 expected_authority={n:sha(n)for n in[PROMOTION,STAGE,SELECTION,SELF,MONITOR]}
 need(b['captured_prebuild_authority_sha256']==expected_authority,'prebuild authority hashes match actual current immutable sources')
 need(b['promotion_manifest']==PROMOTION and b['promotion_manifest_sha256']==sha(PROMOTION)and b['staging_script_sha256']==m['staging_script_sha256']==sha(STAGE),'proper immutable authority')
 required=dict(m['frozen_evidence']);required.update(m['raw_and_owned_Lean_source_closure']);required.update({SELECTION:SELECTION_SHA,PROMOTION:sha(PROMOTION),STAGE:sha(STAGE),SELF:sha(SELF),MONITOR:MONITOR_SHA})
 need(all(b['frozen_source_bindings'].get(n)==h for n,h in required.items()),'full actual prebuild source closure')
 verify(b['frozen_source_bindings']);verify(b['before_run_snapshots']);need(len(b['before_run_snapshots'])==4,'four actual prebuild authority snapshots')
 for role,n in [('STAGE',STAGE),('SELECTION',SELECTION),('PROMOTION',PROMOTION),('GUARD',SELF)]:
  matches=[x for x in b['before_run_snapshots']if re.fullmatch('review/execution/P269_'+role+r'_v[0-9]{2,}_snapshot'+re.escape(Path(n).suffix),x)]
  need(len(matches)==1 and safe(matches[0]).read_bytes()==safe(n).read_bytes(),'source-equal before snapshot '+role)
 need(type(b['module_count'])is int and b['module_count']==14 and type(b['queried_root_count'])is int and b['queried_root_count']==69 and len(b['modules'])==14,'actual proper module/root counts')
 for f,r in zip(m['files'],b['modules']):
  mod=f['owned_module'];need(r['module']==mod and r['source']==f['target']=='lean/'+mod.replace('.','/')+'.lean','actual proper owner path/order')
  need(type(r['exit_code'])is int and r['exit_code']==0 and r['monitor_exception']is None and r['environment_overrides']=={'LEAN_NUM_THREADS':'1'},'observed module terminal')
  need(r['command']==['lake','build','+'+mod]and type(r['maximum_descendant_compilers_observed'])is int and 0<=r['maximum_descendant_compilers_observed']<=1 and type(r['maximum_repo_compilers_observed'])is int and 0<=r['maximum_repo_compilers_observed']<=2,'serial proper command/count')
  need(r['compiler_samples']and all(type(x['pid'])is int and x['pid']>0 and type(x['command'])is str and x['LEAN_NUM_THREADS']in{'1','process exited before environment sample'}for x in r['compiler_samples']),'actual proper threads')
  terminal=read(r['actual_child_terminal_record']);check(r['actual_child_terminal_record'],r['actual_child_terminal_record_sha256'])
  need(terminal['schema']=='p269-observed-proper-child-terminal-v1'and terminal['module']==mod and terminal['source']==f['target'] and type(terminal['exit_code'])is int and terminal['exit_code']==0 and terminal['monitor_exception']is None,'immediate actual proper child terminal')
  for k in ['command','exit_code','compiler_samples','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','environment_overrides','log','snapshot','module','source','elapsed_seconds','monitor_exception']:need(typed_equal(terminal[k],r[k]),'same typed observed child terminal '+k)
  # Immediate receipt precedes all post-child hashing, including successful
  # builds: its hash fields are deliberately null observations at that instant.
  # The final successful row below instead requires actual concrete digests.
  need(all(terminal[k]is None for k in ['source_sha256','log_sha256','snapshot_sha256']),'immediate pre-posthash receipt is explicitly unhashed')
  check(r['source'],r['source_sha256']);need(r['source_sha256']==f['target_sha256'],'proper actual source hash')
  need(check(r['snapshot'],r['snapshot_sha256']).read_bytes()==safe(f['target']).read_bytes(),'actual module snapshot')
  actual=printed(check(r['log'],r['log_sha256']).read_text());need(axes(r['queried_roots'])==axes(f['owned_queried_roots']) and all(n in actual and set(actual[n])==set(a)for n,a in r['queried_roots'].items()),'actual proper printed root map')
  tail=mod.replace('.','/');keys={f'lean/.lake/build/lib/lean/{tail}{x}'for x in['.olean','.ilean','.trace']}|{f'lean/.lake/build/ir/{tail}{x}'for x in['.c','.setup.json']}
  need(set(r['lake_artifacts'])==keys and all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for h in r['lake_artifacts'].values()),'five exact documentary-only artifact paths')
 return b

def check_sources(require_proper=True):
 need(type(require_proper)is bool,'literal proper requirement');s=validate_selection();m=read(PROMOTION);need(m==expected_manifest(s),'exact immutable promotion replay')
 for r in m['files']:need(safe(r['target']).read_text()==relocate(safe(r['source']).read_text()),'whole mathematical body relocation')
 base,bp=base_union();pins=dict(s['frozen_evidence']);pins.update(bp);pins.update(m['owned_Lean_source_closure']);pins.update({SELECTION:SELECTION_SHA,PROMOTION:sha(PROMOTION),STAGE:sha(STAGE),SELF:sha(SELF)})
 if require_proper:
  b=validate_proper(m);pins.update(b['frozen_source_bindings']);pins.update(b['before_run_snapshots']);pins[BUILD]=sha(BUILD)
  for r in b['modules']:
   pins[r['log']]=r['log_sha256'];pins[r['snapshot']]=r['snapshot_sha256'];pins[r['actual_child_terminal_record']]=r['actual_child_terminal_record_sha256']
  j=joint_module();desc=j.own_descriptor(PROMOTION,BUILD,SELECTION,14,69);new=j.packet(desc,pins);need(not(set(base['owners'])&set(new['owners']))and not(set(base['roots'])&set(new['roots'])),'new owner/root disjointness')
  union=j.combine([base,new]);counts=j.count(union);need(counts=={'modules':196,'roots':1192,'documentary_artifacts':980},'actual qualified full union')
 else:counts=None
 verify(pins)
 return dict(schema='p269-standalone-owned-runtime-native-sources-v1',status='PASS_OWNED_RUNTIME_NATIVE_SOURCES'if require_proper else'PASS_RUNTIME_NATIVE_SOURCES_PROPER_PENDING',module_count=14,curated_root_count=69,proper_checked=require_proper,combined_counts=counts,actual_raw_source_count=s['raw_source_count'],actual_owned_source_count=s['owned_source_count'],source_sha256=dict(sorted(pins.items())),full_checkpoint_complete=False,original_rows_promoted=False,full_goal_complete=False)
def qualified_union():
 # Complete metadata/source validation only; no check_sources observer call or
 # old full proof-chain guard is invoked by this data reconstruction helper.
 s=validate_selection();m=read(PROMOTION);need(m==expected_manifest(s),'actual current manifest')
 for r in m['files']:need(safe(r['target']).read_text()==relocate(safe(r['source']).read_text()),'whole mathematical body relocation')
 b=validate_proper(m);base,pins=base_union();j=joint_module()
 pins.update(s['frozen_evidence']);pins.update(m['owned_Lean_source_closure'])
 pins.update(b['frozen_source_bindings']);pins.update(b['before_run_snapshots'])
 pins.update({SELECTION:SELECTION_SHA,PROMOTION:sha(PROMOTION),BUILD:sha(BUILD),STAGE:sha(STAGE),SELF:sha(SELF),MONITOR:MONITOR_SHA})
 for r in b['modules']:
  pins[r['log']]=r['log_sha256'];pins[r['snapshot']]=r['snapshot_sha256'];pins[r['actual_child_terminal_record']]=r['actual_child_terminal_record_sha256']
 desc=j.own_descriptor(PROMOTION,BUILD,SELECTION,14,69);new=j.packet(desc,pins)
 need(not(set(base['owners'])&set(new['owners']))and not(set(base['roots'])&set(new['roots'])),'new qualified disjointness')
 union=j.combine([base,new]);need(j.count(union)=={'modules':196,'roots':1192,'documentary_artifacts':980},'actual qualified union')
 verify(pins);return union,dict(sorted(pins.items()))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--sources-only',action='store_true');p.add_argument('--check-config',action='store_true');a=p.parse_args()
 result=validate_selection()if a.check_config else check_sources(not a.sources_only)
 print(json.dumps(result,indent=2,sort_keys=True))
