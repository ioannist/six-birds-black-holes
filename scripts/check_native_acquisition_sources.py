#!/usr/bin/env python3
"""Standalone acquisition/native/reference/decision source and proper checker.

Only repository evidence is read. Historical raw/private exports and proper
cache artifacts are documentary hashes, never opened. P229's frozen DATA-ONLY
qualified-owner union is reused; its observer/check(), old guards, raw helpers,
compilers, scientific engines and numerical-source gate are NOT executed.
The old full proof chains and independent primary numerical gate remain separate
root integration obligations; this check does not replace either.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
SELECTION='docs/sources/P246_NATIVE_ACQUISITION_SOURCE_SELECTION_v02.json'
SELECTION_SHA='2c19f49c923448dd810c8b3283817ead2a04a72b8946681a633f50c073422574'
PROMOTION='docs/sources/P246_NATIVE_ACQUISITION_PROMOTION.json'
BUILD='review/execution/P246_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P246_STAGE.py'
SELF='scripts/check_native_acquisition_sources.py'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
PROPOSAL='review/execution/P243_OWNERSHIP_PROPOSAL_v02.json'
PROPOSAL_SHA='34636fc8bbe10df829542311569f5cdffbd86404b0a6d2edff770a1f286e6d85'
MAPPING='review/execution/P243_P244_ROOT_MAPPING_ACCEPTANCE_v01.json'
JOINT='scripts/check_joint_proof_chain.py'
JOINT_SHA='928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b'
ALLOWED={'propext','Classical.choice','Quot.sound'}
LIVE={'lean/SixBirdsBH/Theory.lean','scripts/check_sources.py','scripts/check_theory_integration.py','scripts/audit_lean.py','Makefile','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}
REVIEWS={
 'review/P237_ROOT_RAW_ACCEPTANCE_v01.json':'PASS_ROOT_REVIEWED_RAW_LOCAL_ACQUISITION',
 'review/P238_TAGGED_LOCAL_PROOF_REVIEW_CHECK.json':'PASS_RAW_TAGGED_LOCAL_ACQUISITION_PROOF_REVIEW',
 'review/P239_ROOT_RAW_ACCEPTANCE_v01.json':'ROOT_ACCEPTED_RAW_NATIVE_FIXED_CONTEXT_TOMOGRAPHY',
 'review/P243_ROOT_RAW_ACCEPTANCE_v01.json':'ROOT_ACCEPTED_RAW_NATIVE_REFERENCE_CQ_RETURN',
 'review/P244_ROOT_RAW_ACCEPTANCE_v01.json':'ROOT_ACCEPTED_INDEPENDENTLY_REVIEWED_RAW_KERNEL_DECISION_BRIDGE',
 'review/P245_KERNEL_DECISION_PROOF_REVIEW_CHECK.json':'PASS_RAW_KERNEL_DECISION_PROOF_REVIEW'}
COMMON_RAW={'P9_LAYER_complete','actual_Lean_source_graph','actual_raw_dependency_modules','bindings_stable','command','compiler_samples','controller_snapshot','controller_snapshot_sha256','controller_source','elapsed_seconds','environment_overrides','expected_roots','export','export_sha256','full_goal_complete','log','log_sha256','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','monitor_errors','native_coin_or_square_root_depth_claim','private_dependencies','queried_root_count','queried_roots','schema','size5_members_evaluated','snapshot','snapshot_sha256','source','source_bindings','source_sha256','status','terminal_exit_code'}
GROUPS={
 'P237_':('p237-tagged-local-focused-kernel-check-v1','original_cut_and_conditioning_packet_complete'),
 'P239_':('p239-tagged-local-focused-kernel-check-v1','original_native_per_context_packet_complete'),
 'P243_':('p243-tagged-local-focused-kernel-check-v1','original_native_reference_packet_complete'),
 'P244_':('p244-finite-kernel-decision-check-v1','concrete_heldout_rows_certified')}
MAPPING_SHA='03febfacda55ef188b571256bd4a7c4a24fa7d8e7965647b272869f897eeb153'
OWN={'P237_TAGGED_LOCAL_BINARY': 'SixBirdsBH.Architecture.LocalAcquisition.Binary', 'P237_TAGGED_LOCAL_CONDITIONING': 'SixBirdsBH.Architecture.LocalAcquisition.Conditioning', 'P237_TAGGED_LOCAL_SAMPLER': 'SixBirdsBH.Architecture.LocalAcquisition.Sampler', 'P237_TAGGED_LOCAL_SOURCE': 'SixBirdsBH.Architecture.LocalAcquisition.Source', 'P239_TERMINAL_TOMOGRAPHY_CODE': 'SixBirdsBH.Architecture.NativeTomography.Code', 'P239_TERMINAL_TOMOGRAPHY_EFFECT': 'SixBirdsBH.Architecture.NativeTomography.Effect', 'P239_TERMINAL_TOMOGRAPHY_LAYERS': 'SixBirdsBH.Architecture.NativeTomography.Layers', 'P239_TERMINAL_TOMOGRAPHY_RETURN': 'SixBirdsBH.Architecture.NativeTomography.Return', 'P243_NATIVE_REFERENCE_COARSEN': 'SixBirdsBH.Architecture.NativeReferenceAcquisition.Coarsen', 'P243_NATIVE_REFERENCE_EFFECT': 'SixBirdsBH.Architecture.NativeReferenceAcquisition.Effect', 'P243_NATIVE_REFERENCE_REFERENCE': 'SixBirdsBH.Architecture.NativeReferenceAcquisition.Reference', 'P244_KERNEL_DECISION': 'SixBirdsBH.Recovery.InputKernel.Decision'}
NS={'SixBirdsBH.Research.KernelDecision': 'SixBirdsBH.Recovery.InputKernel.Decision', 'SixBirdsBH.Research.NativeReferenceAcquisition': 'SixBirdsBH.Architecture.NativeReferenceAcquisition', 'SixBirdsBH.Research.TaggedLocalAcquisition': 'SixBirdsBH.Architecture.LocalAcquisition', 'SixBirdsBH.Research.TerminalTomography': 'SixBirdsBH.Architecture.NativeTomography'}
NS_ORDER=['SixBirdsBH.Research.TaggedLocalAcquisition', 'SixBirdsBH.Research.TerminalTomography', 'SixBirdsBH.Research.NativeReferenceAcquisition', 'SixBirdsBH.Research.KernelDecision']
ROWS=[('P237_TAGGED_LOCAL_BINARY', 'review/exploration/P237_TAGGED_LOCAL_BINARY_v02.json'), ('P237_TAGGED_LOCAL_SAMPLER', 'review/exploration/P237_TAGGED_LOCAL_SAMPLER_v02.json'), ('P237_TAGGED_LOCAL_SOURCE', 'review/exploration/P237_TAGGED_LOCAL_SOURCE_v02.json'), ('P237_TAGGED_LOCAL_CONDITIONING', 'review/exploration/P237_TAGGED_LOCAL_CONDITIONING_v02.json'), ('P239_TERMINAL_TOMOGRAPHY_LAYERS', 'review/exploration/P239_TERMINAL_TOMOGRAPHY_LAYERS_v01.json'), ('P239_TERMINAL_TOMOGRAPHY_EFFECT', 'review/exploration/P239_TERMINAL_TOMOGRAPHY_EFFECT_v02.json'), ('P239_TERMINAL_TOMOGRAPHY_CODE', 'review/exploration/P239_TERMINAL_TOMOGRAPHY_CODE_v06.json'), ('P239_TERMINAL_TOMOGRAPHY_RETURN', 'review/exploration/P239_TERMINAL_TOMOGRAPHY_RETURN_v03.json'), ('P243_NATIVE_REFERENCE_COARSEN', 'review/exploration/P243_NATIVE_REFERENCE_COARSEN_v01.json'), ('P243_NATIVE_REFERENCE_EFFECT', 'review/exploration/P243_NATIVE_REFERENCE_EFFECT_v02.json'), ('P243_NATIVE_REFERENCE_REFERENCE', 'review/exploration/P243_NATIVE_REFERENCE_REFERENCE_v01.json'), ('P244_KERNEL_DECISION', 'review/exploration/P244_KERNEL_DECISION_v01.json')]

def need(v,msg):
 if not v:raise ValueError(msg)
def safe(n,exists=True):
 need(type(n)is str and n and not Path(n).is_absolute() and str(Path(n))==n and '..'not in Path(n).parts and '.lake'not in Path(n).parts,'repository path')
 need(n not in LIVE and not n.startswith(('review/execution/P231_','review/P233_')),'no live registration/execution authority')
 p=ROOT/n;need(p.resolve()==p and (not exists or p.is_file()),'exact local file '+n);return p
def sha(n):return hashlib.sha256(safe(n).read_bytes()).hexdigest()
def pairs(xs):
 d={}
 for k,v in xs:need(k not in d,'duplicate JSON key');d[k]=v
 return d
def read(n):return json.loads(safe(n).read_text(),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite evidence '+x)))
def check(n,h):need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)and sha(n)==h,'source binding '+n);return safe(n)
def verify(d):
 need(type(d)is dict,'source binding map')
 for n,h in d.items():check(n,h)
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
 return re.sub(r'^import[ \t]+([\w.]+)[ \t]*$',lambda m:'import '+OWN.get(m[1],m[1]),text,flags=re.M)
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
 check(JOINT,JOINT_SHA);spec=importlib.util.spec_from_file_location('p246_data_only_base_union',safe(JOINT));j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j);return j
def base_union():
 j=joint_module();pins={};u=j.proper_union(j.AMBIGUITY,j.AMBIGUITY_SHA,pins)
 need(j.count(u)=={'modules':154,'roots':919,'documentary_artifacts':770},'actual base qualified union')
 verify(pins);return u,pins

def raw_rows():
 check(PROPOSAL,PROPOSAL_SHA);check(MAPPING,MAPPING_SHA);p=read(PROPOSAL);m=read(MAPPING)
 need(p['raw_to_owned_import_module_map']==OWN and p['namespace_replacement_map']==NS and p['namespace_replacement_order']==NS_ORDER,'literal reviewed maps')
 need(m['new_module_count']==12 and m['new_qualified_roots']==87 and m['author_frozen_raw_body_edits_allowed']is False,'root mapping scope')
 verify(m['source_sha256']);pins=dict(m['source_sha256']);pins.update({PROPOSAL:PROPOSAL_SHA,MAPPING:MAPPING_SHA})
 rows=[];allroots={};allreceipts={mod:read(rp)for mod,rp in ROWS}
 for mod,rp in ROWS:
  r=allreceipts[mod];schema,extra=next(v for k,v in GROUPS.items()if mod.startswith(k))
  need(set(r)==COMMON_RAW|{extra}and r['schema']==schema,'literal 34-key raw protocol '+mod)
  need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual raw success')
  need(r['P9_LAYER_complete']is False and r['full_goal_complete']is False and type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0 and r['native_coin_or_square_root_depth_claim']is False and r[extra]is False,'raw scope flags')
  src='review/exploration/'+mod+'.lean';need(r['source']==src,'actual raw module path')
  check(src,r['source_sha256']);need(check(r['snapshot'],r['snapshot_sha256']).read_bytes()==safe(src).read_bytes(),'raw snapshot equals current selected source')
  need(r['source_sha256']==r['snapshot_sha256'],'raw source/snapshot SHA')
  need(check(r['controller_snapshot'],r['controller_snapshot_sha256']).read_bytes()==safe(r['controller_source']).read_bytes(),'actual controller source snapshot')
  log=check(r['log'],r['log_sha256']).read_text();actual=printed(log)
  qs=re.findall(r'^#print axioms[ \t]+(\S+)',safe(src).read_text(),re.M)
  need(qs==r['expected_roots'] and axes(actual)==axes(r['queried_roots'])and set(qs)==set(actual),'exact raw queries/source/log')
  need(type(r['queried_root_count'])is int and r['queried_root_count']==len(actual),'actual raw root count')
  need(r['environment_overrides']=={'LEAN_NUM_THREADS':'1'}and '-j1' in ' '.join(r['command']) and r['command'][-2]=='../'+src and r['command'][-1]==r['export'],'actual raw compiler command')
  need(r['monitor_errors']==[] and type(r['maximum_descendant_compilers_observed'])is int and 0<=r['maximum_descendant_compilers_observed']<=1 and type(r['maximum_repo_compilers_observed'])is int and 0<=r['maximum_repo_compilers_observed']<=2,'raw process observer')
  need(r['compiler_samples']and all(s['LEAN_NUM_THREADS']=='1'for s in r['compiler_samples']),'raw actual single-thread compiler samples')
  verify(r['source_bindings']);pins.update(r['source_bindings'])
  g,gh=graph([src]);need(g==r['actual_Lean_source_graph'],'actual raw source graph')
  deps={v for vs in g.values()for v in vs if v.startswith(('P237_','P239_','P243_','P244_'))};need(deps==set(r['actual_raw_dependency_modules']) and deps<=set(OWN),'actual raw dependency set')
  need({Path(n).stem for n in r['private_dependencies']}==deps,'historical raw edge coverage')
  need(Path(r['export']).stem==mod and r['export'].startswith('/tmp/')and re.fullmatch('[0-9a-f]{64}',r['export_sha256']),'historical export metadata only')
  for n,h in r['private_dependencies'].items():need(n==allreceipts[Path(n).stem]['export']and h==allreceipts[Path(n).stem]['export_sha256'],'historical dependency selected export hash')
  owned=OWN[mod];target='lean/'+owned.replace('.','/')+'.lean';text=relocate(safe(src).read_text());ownroots={mapped(n):a for n,a in actual.items()}
  need(not set(allroots)&set(ownroots),'unique new qualified roots');allroots.update(ownroots)
  row=dict(raw_module=mod,owned_module=owned,source=src,source_sha256=r['source_sha256'],target=target,target_sha256=hashlib.sha256(text.encode()).hexdigest(),source_receipt=rp,source_receipt_sha256=sha(rp),raw_snapshot=r['snapshot'],raw_snapshot_sha256=r['snapshot_sha256'],raw_log=r['log'],raw_log_sha256=r['log_sha256'],raw_controller_source=r['controller_source'],raw_controller_source_sha256=sha(r['controller_source']),raw_controller_snapshot=r['controller_snapshot'],raw_controller_snapshot_sha256=r['controller_snapshot_sha256'],raw_queried_roots=r['queried_roots'],raw_log_queried_roots=actual,owned_queried_roots=ownroots,raw_dependencies=sorted(deps),owned_dependencies=[OWN[d]for d in sorted(deps)],historical_raw_export=r['export'],historical_raw_export_sha256=r['export_sha256'],historical_raw_private_edges=r['private_dependencies'],raw_process_evidence={k:r[k]for k in ['command','environment_overrides','terminal_exit_code','compiler_samples','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','monitor_errors']})
  ver=Path(rp).stem.removeprefix(mod+'_')
  if mod=='P244_KERNEL_DECISION':
   terminal='review/exploration/P244_KERNEL_DECISION_'+ver+'_ROOT_TERMINAL.json'
   handle='review/exploration/P244_KERNEL_DECISION_'+ver+'_ROOT_HANDLE.json'
  else:
   prefix=next(x for x in ['P237_TAGGED_LOCAL_','P239_TERMINAL_TOMOGRAPHY_','P243_NATIVE_REFERENCE_']if mod.startswith(x))
   label=mod.removeprefix(prefix);project=mod.split('_')[0]
   terminal='review/exploration/'+project+'_'+label+'_'+ver+'_TERMINAL.json'
   handle='review/exploration/'+project+'_'+label+'_'+ver+'_HANDLE.json'
  t=read(terminal);h=read(handle)
  if mod=='P237_TAGGED_LOCAL_BINARY':
   need(t['schema']=='p237-focused-observed-terminal-v1','literal old BINARY terminal protocol')
   session=t['owner_session'];chunk=t['actual_terminal'];need(t['receipt_sha256']==sha(rp),'BINARY terminal/receipt hash')
  else:session=t['session_id'];chunk=t['actual_terminal_chunk']
  need(type(session)is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0 and type(chunk)is str and chunk and t['receipt']==rp,'observed raw outer terminal')
  need(h['session_id']==session,'actual raw owner handle/terminal join')
  row.update(raw_observed_outer_terminal=terminal,raw_observed_outer_terminal_sha256=sha(terminal),raw_observed_terminal_data=t,raw_observed_owner_handle=handle,raw_observed_owner_handle_sha256=sha(handle))
  pins[terminal]=sha(terminal);pins[handle]=sha(handle)
  rows.append(row)
  for n in [src,rp,r['snapshot'],r['log'],r['controller_source'],r['controller_snapshot']]:pins[n]=sha(n)
 need(len(rows)==12 and len(allroots)==87,'actual new owners/roots')
 # Explicit actual source roles: P237 has a hash-bound replay instead of its own map.
 for n,status in REVIEWS.items():
  r=read(n);need(r['status']==status,'actual raw review status '+n);pins[n]=sha(n)
  if n=='review/P237_ROOT_RAW_ACCEPTANCE_v01.json':
   check(r['independent_review'],r['independent_review_sha256']);check(r['root_replay'],r['root_replay_sha256']);pins[r['independent_review']]=r['independent_review_sha256'];pins[r['root_replay']]=r['root_replay_sha256']
   need(r['actual_root_replay_exit_code']==0 and r['roots']==27,'P237 root reviewed original scope')
  else:verify(r['source_sha256']);pins.update(r['source_sha256'])
  if n.endswith('P238_TAGGED_LOCAL_PROOF_REVIEW_CHECK.json') or n.endswith('P245_KERNEL_DECISION_PROOF_REVIEW_CHECK.json'):
   expected={k:v for mod,rec in allreceipts.items()if mod.startswith('P237_'if 'P238_'in n else'P244_')for k,v in rec['queried_roots'].items()}
   need(axes(r['queried_roots'])==axes(expected),'independent raw review exact root set/axes')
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
 verify(archive);pins.update(archive);pins.update(rh);pins.update(prior)
 # Topological order is derived from actual raw imports, not installed expected order.
 pending={r['raw_module']:r for r in rows};ordered=[]
 while pending:
  ready=[r for r in pending.values()if not(set(r['raw_dependencies'])&set(pending))];need(ready,'acyclic actual own imports')
  for r in ready:ordered.append(r);pending.pop(r['raw_module'])
 return dict(schema='p246-reviewed-acquisition-native-source-selection-v1',status='FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED',module_count=len(rows),curated_root_count=len(roots),leaves=ordered,own_import_module_map=OWN,import_module_map=OWN,foreign_import_module_map={},namespace_map=NS,namespace_replacement_order=NS_ORDER,raw_Lean_source_graph=rg,raw_Lean_source_closure=rh,owned_Lean_source_graph=og,owned_Lean_source_closure=oh,raw_source_count=len(rh),owned_source_count=len(oh),raw_and_owned_union_source_count=len(set(rh)|set(oh)),frozen_evidence=pins,prior_owned_math_source_sha256=prior,historical_registration_evidence=archive,historical_registration_current_path_not_required=True,base_counts={'modules':len(base['owners']),'roots':len(base['roots']),'documentary_artifacts':len(base['documentary'])},new_root_names=sorted(roots),existing_owned_files_modified=[],mathematical_body_changes=False,canonical_validator_requires_private_exports_or_caches=False,proper_build_complete=False,full_checkpoint_complete=False,original_rows_promoted=False,P9_LAYER_complete=False,full_goal_complete=False)

def validate_selection():
 check(SELECTION,SELECTION_SHA);s=read(SELECTION);need(s['schema']=='p246-reviewed-acquisition-native-source-selection-v1','selection schema')
 expected=derive_selection(s['historical_registration_evidence'],s['prior_owned_math_source_sha256']);need(s==expected,'complete actual source/config replay')
 return s

def expected_manifest(s):
 d=dict(s);d['files']=d.pop('leaves');d['schema']='p246-proper-acquisition-native-promotion-v1';d['status']='STAGED_EXACT_RELOCATION_PROPER_BUILD_PENDING'
 d.update(source_selection=SELECTION,source_selection_sha256=SELECTION_SHA,staging_script=STAGE,staging_script_sha256=sha(STAGE),source_guard=SELF,source_guard_sha256=sha(SELF),process_monitor=MONITOR,process_monitor_sha256=MONITOR_SHA,raw_and_owned_Lean_source_closure=dict(s['raw_Lean_source_closure'],**s['owned_Lean_source_closure']))
 return d

def validate_proper(m):
 b=read(BUILD);need(b['schema']=='p246-proper-acquisition-native-build-v1' and b['status']=='PASS'and b['exception']is None and b['source_edits_during_build']is False,'actual proper success')
 need(b['promotion_manifest']==PROMOTION and b['promotion_manifest_sha256']==sha(PROMOTION)and b['staging_script_sha256']==m['staging_script_sha256']==sha(STAGE),'proper immutable authority')
 required=dict(m['frozen_evidence']);required.update(m['raw_and_owned_Lean_source_closure']);required.update({SELECTION:SELECTION_SHA,PROMOTION:sha(PROMOTION),STAGE:sha(STAGE),SELF:sha(SELF),MONITOR:MONITOR_SHA})
 need(all(b['frozen_source_bindings'].get(n)==h for n,h in required.items()),'full actual prebuild source closure')
 verify(b['frozen_source_bindings']);verify(b['before_run_snapshots']);need(len(b['before_run_snapshots'])==4,'four actual prebuild authority snapshots')
 for role,n in [('STAGE',STAGE),('SELECTION',SELECTION),('PROMOTION',PROMOTION),('GUARD',SELF)]:
  matches=[x for x in b['before_run_snapshots']if re.fullmatch('review/execution/P246_'+role+r'_v[0-9]{2,}_snapshot'+re.escape(Path(n).suffix),x)]
  need(len(matches)==1 and safe(matches[0]).read_bytes()==safe(n).read_bytes(),'source-equal before snapshot '+role)
 need(b['module_count']==12 and b['queried_root_count']==87 and len(b['modules'])==12,'actual proper module/root counts')
 for f,r in zip(m['files'],b['modules']):
  mod=f['owned_module'];need(r['module']==mod and r['source']==f['target']=='lean/'+mod.replace('.','/')+'.lean','actual proper owner path/order')
  need(type(r['exit_code'])is int and r['exit_code']==0 and r['monitor_exception']is None and r['environment_overrides']=={'LEAN_NUM_THREADS':'1'},'observed module terminal')
  need(r['command']==['lake','build','+'+mod]and type(r['maximum_descendant_compilers_observed'])is int and 0<=r['maximum_descendant_compilers_observed']<=1 and type(r['maximum_repo_compilers_observed'])is int and 0<=r['maximum_repo_compilers_observed']<=2,'serial proper command/count')
  need(r['compiler_samples']and all(x['LEAN_NUM_THREADS']in{'1','process exited before environment sample'}for x in r['compiler_samples']),'actual proper threads')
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
  for r in b['modules']:pins[r['log']]=r['log_sha256'];pins[r['snapshot']]=r['snapshot_sha256']
  j=joint_module();desc=j.own_descriptor(PROMOTION,BUILD,SELECTION,12,87);new=j.packet(desc,pins);need(not(set(base['owners'])&set(new['owners']))and not(set(base['roots'])&set(new['roots'])),'new owner/root disjointness')
  union=j.combine([base,new]);counts=j.count(union);need(counts=={'modules':166,'roots':1006,'documentary_artifacts':830},'actual qualified full union')
 else:counts=None
 verify(pins)
 return dict(schema='p246-standalone-owned-acquisition-native-sources-v1',status='PASS_OWNED_NATIVE_ACQUISITION_SOURCES'if require_proper else'PASS_NATIVE_ACQUISITION_SOURCES_PROPER_PENDING',module_count=12,curated_root_count=87,proper_checked=require_proper,combined_counts=counts,actual_raw_source_count=s['raw_source_count'],actual_owned_source_count=s['owned_source_count'],source_sha256=dict(sorted(pins.items())),full_checkpoint_complete=False,original_rows_promoted=False,full_goal_complete=False)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--sources-only',action='store_true');p.add_argument('--check-config',action='store_true');a=p.parse_args()
 result=validate_selection()if a.check_config else check_sources(not a.sources_only)
 print(json.dumps(result,indent=2,sort_keys=True))
