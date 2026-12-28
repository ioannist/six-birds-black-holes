#!/usr/bin/env python3
"""SOURCE-ONLY P285 seven-owner source/proper guard candidate.

Only repository sources/evidence and documentary artifact strings are current
authority. Reuse of the reviewed P281 DATA-ONLY qualified union executes no
fullguard/observer, raw helper, compiler, numerical/member engine or cache read.
Global full chains and independent primary numerical gate remain separate.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,math,re
ROOT=Path(__file__).resolve().parents[1]
SELECTION='docs/sources/P285_CURRENT_NATIVE_LAW_SOURCE_SELECTION.json'
SELECTION_SHA='a545e912813ae7b12f24e47f3c9b6ff2e2af902ecfbd67777dfa13beb4aa70ee'
PROMOTION='docs/sources/P285_CURRENT_NATIVE_LAW_PROMOTION.json'
BUILD='review/execution/P285_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P285_STAGE.py'
SELF='scripts/check_current_native_law_sources.py'
PREPARE='review/execution/P285_PREPARE.py'
SERIAL='review/execution/P285_SERIAL_BUILD_CONTRACT_v01.json'
SERIAL_SHA='06ba7d61cd185329c19fada5f0a5f9e189baf4173cf74f7fa0c7453e73c5551a'
MONITOR='review/execution/P281_RECOVERY_MONITOR_v01.py'
MONITOR_SHA='1b97605bf1113c76dbaa9e134db18cb0b90edbad4c4ff18c8bf5313d4395a896'
PROPOSAL='review/execution/P285_CURRENT_NATIVE_OWNERSHIP_PROPOSAL_v01.json'
PROPOSAL_SHA='c570d7906c55f1ced480650c5db894a343016edfdf8908ded0ed79189a64f29b'
MAPPING='review/execution/P285_ROOT_VIRTUAL_MAPPING_REPLAY_v01.json'
MAPPING_SHA='4d94949be89b2e96d53d465f8018fdd9a16dcc7a6f39b65f5568872fe3bb848c'
ADDENDUM='review/execution/P285_RAW_ACCEPTANCE_ADDENDUM_v01.json'
ADDENDUM_SHA='6af53a273122c824a4c4839eac8c170c49a72defd3a34b4ed76432f09abd4c2f'
BASE_GUARD='scripts/check_selective_certificate_sources.py'
BASE_GUARD_SHA='b28e9a82b2a4a5624840890ee6fcbabd4f99dc637714ebfb4ec6a9578ed1dc5a'
BASE_COMPONENT='review/P281_ROOT_COMPONENT_ACCEPTANCE_v01.json'
# Actual ROOT component and its exact observed schema, supplied after the
# preserved unexecuted pending draft; no future acceptance was invented.
BASE_COMPONENT_SHA='e9c8214378e62c45ef9d2c983abe20fbb45c938cdd2c5bb3a0594b88646207aa'
BASE_COMPONENT_STATUS='ROOT_ACCEPTED_STANDALONE_PRESERVED_PREFIX_SELECTIVE_CERTIFICATE_COMPONENT'
BASE_COMPONENT_SOURCE_MAP_FIELD='source_sha256'
JOINT='scripts/check_joint_proof_chain.py'
JOINT_SHA='928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b'
ALLOWED={'propext','Classical.choice','Quot.sound'}
PROPER_REPORT_KEYS={'status', 'source_edits_during_build', 'before_run_snapshots', 'exception', 'module_count', 'modules', 'full_checkpoint_complete', 'reused_compiler_invocation_count', 'report_authority_hash_role', 'actual_child_launches', 'execution_approval_sha256', 'observed_owner_handle', 'promotion_manifest', 'observed_owner_terminal', 'queried_root_count', 'promotion_manifest_sha256', 'schema', 'P9_LAYER_complete', 'versioned_report', 'before_run_snapshot_roles', 'original_rows_promoted', 'external_owner_terminal_required', 'dependency_preflights', 'actual_compiler_target_order', 'execution_approval', 'staging_script_sha256', 'captured_prebuild_authority_sha256', 'frozen_source_bindings', 'new_compiler_invocation_count', 'full_goal_complete', 'stability_errors'}
PREFLIGHT_IMMEDIATE_KEYS={'log', 'maximum_repo_compilers_observed', 'log_sha256', 'schema', 'maximum_descendant_compilers_observed', 'post_hash_observations_not_yet_taken', 'exit_code', 'command', 'elapsed_nanoseconds', 'compiler_samples', 'elapsed_seconds', 'monitor_exception', 'environment_overrides', 'actual_child_pid', 'monitor_telemetry', 'actual_owner_tool_terminal_still_required', 'actual_wait_monotonic_ns'}
MODULE_IMMEDIATE_KEYS=PREFLIGHT_IMMEDIATE_KEYS|{'module','source','source_sha256','snapshot','snapshot_sha256'}
LIVE={'lean/SixBirdsBH/Theory.lean','scripts/check_sources.py','scripts/check_theory_integration.py','scripts/audit_lean.py','Makefile','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}
OWN={'P282_LAYER_RECORD': 'SixBirdsBH.Architecture.ExteriorRecordSplit.Record', 'P282_LAYER_RETURN': 'SixBirdsBH.Architecture.ExteriorRecordSplit.Return', 'P282_LAYER_SOURCE': 'SixBirdsBH.Architecture.ExteriorRecordSplit.Source', 'P282_LAYER_VIEW': 'SixBirdsBH.Architecture.ExteriorRecordSplit.View', 'P284_CURRENT_NATIVE_LAW': 'SixBirdsBH.Architecture.CurrentNativeLaw.Law', 'P284_CURRENT_NATIVE_ORIGINAL': 'SixBirdsBH.Architecture.CurrentNativeLaw.Original', 'P284_CURRENT_NATIVE_STRICT': 'SixBirdsBH.Architecture.CurrentNativeLaw.Strict'}
NS={'SixBirdsBH.Research.CurrentNativeLaw': 'SixBirdsBH.Architecture.CurrentNativeLaw', 'SixBirdsBH.Research.ExteriorRecordSplit': 'SixBirdsBH.Architecture.ExteriorRecordSplit'}
NS_ORDER=['SixBirdsBH.Research.ExteriorRecordSplit', 'SixBirdsBH.Research.CurrentNativeLaw']
ROWS=[('P282_LAYER_SOURCE', 'review/exploration/P282_LAYER_SOURCE_v02.json'), ('P282_LAYER_VIEW', 'review/exploration/P282_LAYER_VIEW_v02.json'), ('P282_LAYER_RECORD', 'review/exploration/P282_LAYER_RECORD_v05.json'), ('P282_LAYER_RETURN', 'review/exploration/P282_LAYER_RETURN_v01.json'), ('P284_CURRENT_NATIVE_LAW', 'review/exploration/P284_CURRENT_NATIVE_LAW_v01.json'), ('P284_CURRENT_NATIVE_ORIGINAL', 'review/exploration/P284_CURRENT_NATIVE_ORIGINAL_v01.json'), ('P284_CURRENT_NATIVE_STRICT', 'review/exploration/P284_CURRENT_NATIVE_STRICT_v01.json')]
RAW_KEYS={'P282': {'terminal_exit_code', 'log', 'original_layer_obstruction_complete', 'expected_roots', 'member_factory_or_numerical_evaluation', 'queried_root_count', 'actual_child_terminal_record_sha256', 'log_sha256', 'export_sha256', 'controller_snapshot', 'queried_roots', 'compiler_samples', 'maximum_descendant_compilers_observed', 'full_goal_complete', 'source_sha256', 'controller_snapshot_sha256', 'elapsed_seconds', 'environment_overrides', 'actual_child_terminal_record', 'private_dependencies', 'source', 'status', 'maximum_repo_compilers_observed', 'export', 'schema', 'P9_LAYER_complete', 'actual_raw_dependency_modules', 'source_bindings', 'size5_members_evaluated', 'controller_source', 'snapshot_sha256', 'snapshot', 'command', 'actual_Lean_source_graph', 'bindings_stable', 'monitor_errors'}, 'P284': {'terminal_exit_code', 'log', 'expected_roots', 'controller_exception', 'immediate_child_receipt_hash_fields_intentionally_pre_posthash_null', 'queried_root_count', 'actual_child_terminal_record_sha256', 'log_sha256', 'export_sha256', 'controller_snapshot', 'queried_roots', 'child_started_record_sha256', 'compiler_samples', 'maximum_descendant_compilers_observed', 'stability_errors', 'full_goal_complete', 'source_sha256', 'controller_snapshot_sha256', 'P282_P283_review_documentary_pins_do_not_expand_raw_import_allowlist', 'elapsed_seconds', 'actual_child_terminal_record', 'environment_overrides', 'private_dependencies', 'finite_shot_bin_or_density_oracle_claim', 'source', 'raw_dependency_receipts', 'status', 'before_run_record', 'maximum_repo_compilers_observed', 'arbitrary_reference_CQ_or_predictive_completeness_claim', 'export', 'schema', 'P9_LAYER_complete', 'actual_raw_dependency_modules', 'actual_owner_tool_terminal_still_required', 'source_bindings', 'before_run_record_sha256', 'controller_source', 'snapshot_sha256', 'snapshot', 'member_descriptor_exporter_factory_or_scientific_engine_calls', 'command', 'child_started_record', 'actual_Lean_source_graph', 'bindings_stable', 'monitor_errors'}}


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
 check(JOINT,JOINT_SHA);spec=importlib.util.spec_from_file_location('p285_data_only_base_union',safe(JOINT));j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j);return j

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

def relocate(text):
 text=re.sub(r'^import[ \t]+([\w.]+)[ \t]*$',lambda m:'import '+OWN.get(m[1],m[1]),text,flags=re.M)
 for old in NS_ORDER:text=text.replace(old,NS[old])
 return text
def mapped(n):
 for old in NS_ORDER:
  if n.startswith(old+'.'):return NS[old]+n[len(old):]
 raise ValueError('unmapped selected raw root '+n)
def merge(pins,values):
 verify(values)
 for n,h in values.items():need(n not in pins or pins[n]==h,'consistent source binding '+n);pins[n]=h
def retain(pins,n,h=None):
 h=sha(n)if h is None else h;check(n,h);merge(pins,{n:h});return read(n)

def component_gate():
 # No guessing the pending component's digest/status/map schema, no source
 # preparation or default PASS until the actual accepted record is pinned.
 need(not any(v.startswith('PENDING')for v in[BASE_COMPONENT_SHA,BASE_COMPONENT_STATUS,BASE_COMPONENT_SOURCE_MAP_FIELD]),
      'actual reviewed P281 root component gate still pending')
 check(BASE_COMPONENT,BASE_COMPONENT_SHA);component=read(BASE_COMPONENT)
 need(component['status']==BASE_COMPONENT_STATUS,'actual P281 component status')
 need(type(component['module_count'])is int and component['module_count']==21
      and type(component['curated_root_count'])is int and component['curated_root_count']==118
      and typed_equal(component['qualified_counts'],{'modules':217,'roots':1310,'documentary_artifacts':1085}),
      'actual accepted base component scope')
 component_pins=component[BASE_COMPONENT_SOURCE_MAP_FIELD];verify(component_pins)
 pins=dict(component_pins);merge(pins,{BASE_COMPONENT:BASE_COMPONENT_SHA})
 review=retain(pins,component['independent_review'],component['independent_review_sha256'])
 need(review['status']=='PASS_OWNED_PROOF_SOURCE_REVIEW'and type(review['module_count'])is int
      and review['module_count']==21 and type(review['curated_root_count'])is int and review['curated_root_count']==118,
      'actual final P281 independent review')
 merge(pins,review['source_sha256'])
 freeze=retain(pins,component['independent_review_freeze'],component['independent_review_freeze_sha256'])
 need(freeze['status']=='PASS_FINAL_FRESH_COMPONENT_REVIEW_FREEZE','actual final P281 peer freeze')
 merge(pins,freeze['source_sha256']);return pins
def base_union():
 component_pins=component_gate()
 check(BASE_GUARD,BASE_GUARD_SHA)
 spec=importlib.util.spec_from_file_location('p285_reviewed_data_only_base',safe(BASE_GUARD));g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 union,pins=g.qualified_union();j=joint_module()
 need(j.count(union)=={'modules':217,'roots':1310,'documentary_artifacts':1085},'actual qualified proper base')
 merge(pins,component_pins);merge(pins,{BASE_COMPONENT:BASE_COMPONENT_SHA,BASE_GUARD:BASE_GUARD_SHA,JOINT:JOINT_SHA})
 return union,pins

def raw_rows():
 check(PROPOSAL,PROPOSAL_SHA);check(MAPPING,MAPPING_SHA);check(ADDENDUM,ADDENDUM_SHA)
 p=read(PROPOSAL);mapping=read(MAPPING);addition=read(ADDENDUM)
 need(p['own_import_module_map']==OWN and p['foreign_import_module_map']=={} and p['namespace_map']==NS
      and p['namespace_replacement_order']==NS_ORDER,'exact reviewed seven-owner maps')
 need(type(p['module_count'])is int and p['module_count']==7 and type(p['curated_root_count'])is int
      and p['curated_root_count']==45 and p['P283_selected_or_imported']is False,'literal proposal scope')
 need(mapping['status']=='ROOT_VALIDATED_SOURCE_ONLY_MAPPING_WITH_P284_ACCEPTANCE_PENDING'
      and mapping['proposal']==PROPOSAL and mapping['proposal_sha256']==PROPOSAL_SHA
      and type(mapping['module_count'])is int and mapping['module_count']==7
      and type(mapping['root_count'])is int and mapping['root_count']==45,'actual source-only mapping replay')
 need(addition['status']=='BOTH_RAW_PACKETS_REVIEWED_AND_ROOT_ACCEPTED_SOURCE_ONLY'
      and addition['preserved_pending_proposal']==PROPOSAL and addition['preserved_pending_proposal_sha256']==PROPOSAL_SHA
      and addition['root_virtual_mapping']==MAPPING and addition['root_virtual_mapping_sha256']==MAPPING_SHA
      and addition['proper_stage_or_build_authorized']is False,'actual separate acceptance addendum')
 pins={PROPOSAL:PROPOSAL_SHA,MAPPING:MAPPING_SHA,ADDENDUM:ADDENDUM_SHA}
 merge(pins,p['frozen_evidence']);merge(pins,addition['source_sha256'])
 allreceipts={m:read(n)for m,n in ROWS};proposed={r['raw_module']:r for r in p['files']}
 need(set(proposed)==set(OWN)and len(proposed)==7,'complete literal proposal rows')
 packet_roots={'P282':{},'P284':{}};rows=[];roots={}
 for mod,rp in ROWS:
  r=allreceipts[mod];cohort=mod.split('_')[0];row0=proposed[mod]
  need(set(r)==RAW_KEYS[cohort],'exact selected raw receipt protocol '+mod)
  need(r['schema']=={'P282':'p282-selective-tomography-focused-kernel-check-v1',
      'P284':'p284-original-current-native-focused-kernel-check-v1'}[cohort],'literal raw schema')
  need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0
      and r['bindings_stable']is True and r['monitor_errors']==[],'observed raw success')
  need(r['P9_LAYER_complete']is False and r['full_goal_complete']is False,'raw-only scope')
  if cohort=='P282':
   need(type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0
        and r['member_factory_or_numerical_evaluation']is False
        and r['original_layer_obstruction_complete']is False,'honest selected P282 component scope')
  else:
   need(type(r['member_descriptor_exporter_factory_or_scientific_engine_calls'])is int
        and r['member_descriptor_exporter_factory_or_scientific_engine_calls']==0
        and r['controller_exception']is None and r['stability_errors']==[]
        and r['finite_shot_bin_or_density_oracle_claim']is False
        and r['arbitrary_reference_CQ_or_predictive_completeness_claim']is False
        and r['P282_P283_review_documentary_pins_do_not_expand_raw_import_allowlist']is True,'P284 raw scope/observer')
  src='review/exploration/'+mod+'.lean';need(r['source']==src==row0['source'],'actual selected raw source')
  check(src,r['source_sha256']);need(check(r['snapshot'],r['snapshot_sha256']).read_bytes()==safe(src).read_bytes()
      and r['source_sha256']==r['snapshot_sha256'],'source/snapshot actual equality')
  need(check(r['controller_snapshot'],r['controller_snapshot_sha256']).read_bytes()==safe(r['controller_source']).read_bytes(),
       'actual raw controller snapshot')
  actual=printed(check(r['log'],r['log_sha256']).read_text());qs=qualified_queries(safe(src).read_text())
  need(qs==r['expected_roots']and set(qs)==set(actual)and axes(actual)==axes(r['queried_roots'])
       and type(r['queried_root_count'])is int and r['queried_root_count']==len(qs),'raw source/log/exact root map')
  need(r['environment_overrides']=={'LEAN_NUM_THREADS':'1'}and'-j1'in' '.join(r['command'])
       and r['command'][-2]=='../'+src and r['command'][-1]==r['export'],'actual raw compile command')
  need(type(r['elapsed_seconds'])in{int,float}and math.isfinite(r['elapsed_seconds'])and r['elapsed_seconds']>=0,
       'finite actual raw timing metadata')
  need(type(r['maximum_descendant_compilers_observed'])is int and r['maximum_descendant_compilers_observed']==1
       and type(r['maximum_repo_compilers_observed'])is int and 0<r['maximum_repo_compilers_observed']<=2
       and r['compiler_samples']and all(type(w['pid'])is int and w['pid']>0 and type(w['command'])is str
        and w['LEAN_NUM_THREADS']=='1'for w in r['compiler_samples']),'actual raw proof-worker samples/caps')
  merge(pins,r['source_bindings'])
  child=retain(pins,r['actual_child_terminal_record'],r['actual_child_terminal_record_sha256'])
  need(type(child['actual_child_exit_code'])is int and child['actual_child_exit_code']==0
       and type(child['pid'])is int and child['pid']>0 and child['command']==r['command']
       and child['source']==src and child['source_sha256_before']==r['source_sha256']
       and child['log']==r['log']and child['log_sha256']is None
       and child['actual_owner_tool_terminal_still_required']is True,'actual immediate raw child wait')
  if cohort=='P284':
   before=retain(pins,r['before_run_record'],r['before_run_record_sha256'])
   started=retain(pins,r['child_started_record'],r['child_started_record_sha256'])
   need(before['source_bindings']==r['source_bindings']and before['private_dependencies']==r['private_dependencies']
        and before['actual_Lean_source_graph']==r['actual_Lean_source_graph']and before['command']==r['command'],
        'full P284 before-run source/dependency binding')
   need(started['actual_child_pid']==child['pid']and started['command']==r['command']
        and started['source']==src and started['source_sha256_before']==r['source_sha256']
        and started['actual_owner_tool_session']is None and child['source_log_hash_role']=='OBSERVED_WAIT_BEFORE_POST_HASH',
        'actual P284 child start and explicit pre-owner/pre-posthash roles')
  terminal=row0['observed_owner_terminal'];t=retain(pins,terminal)
  handle=rp.removesuffix('.json')+'_OWNER_HANDLE.json';h=retain(pins,handle)
  need(type(t['session_id'])is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0
       and t['actual_terminal_observed']is True and type(t['actual_terminal_chunk'])is str and t['actual_terminal_chunk']
       and t['receipt']==rp and t['receipt_sha256']==sha(rp),'actual selected owner terminal')
  # Four early P282 handles honestly use two preserved schemas; no alias is
  # invented in the original files. All P284 handles use session_id explicitly.
  hkey='owner_tool_session'if mod in{'P282_LAYER_RECORD','P282_LAYER_RETURN'}else'session_id'
  need(type(h[hkey])is int and h[hkey]==t['session_id'],'literal selected owner handle/terminal join')
  g,gh=graph([src]);need(g==r['actual_Lean_source_graph'],'complete actual raw import DAG')
  deps={m for ds in g.values()for m in ds if m.startswith('P')}
  need(deps==set(r['actual_raw_dependency_modules'])and deps<=set(OWN),'only reached seven selected raw modules')
  need({Path(n).stem for n in r['private_dependencies']}==deps,'exact historical raw export edges')
  for n,hsh in r['private_dependencies'].items():
   dep=allreceipts[Path(n).stem];need(n==dep['export']and hsh==dep['export_sha256'],'actual selected raw export-edge metadata')
  need(r['export'].startswith('/tmp/')and Path(r['export']).name==mod+'.olean'
       and re.fullmatch('[0-9a-f]{64}',r['export_sha256']),'historical export path/digest only')
  text=relocate(safe(src).read_text());target='lean/'+OWN[mod].replace('.','/')+'.lean'
  ownroots={mapped(n):a for n,a in r['queried_roots'].items()}
  need(not(set(roots)&set(ownroots)),'unique derived qualified roots');roots.update(ownroots);packet_roots[cohort].update(r['queried_roots'])
  for k,v in {'raw_module':mod,'owned_module':OWN[mod],'source':src,'source_sha256':r['source_sha256'],
    'source_receipt':rp,'source_receipt_sha256':sha(rp),'raw_snapshot':r['snapshot'],'raw_log':r['log'],
    'raw_controller_source':r['controller_source'],'raw_controller_snapshot':r['controller_snapshot'],
    'target':target,'target_sha256':hashlib.sha256(text.encode()).hexdigest(),'observed_owner_terminal':terminal}.items():
   need(row0[k]==v,'exact approved proposal row '+mod+' '+k)
  need(row0['raw_imports']==imports(safe(src).read_text())and row0['owned_imports']==imports(text)
       and row0['raw_expected_roots']==qs and row0['owned_expected_roots']==[mapped(n)for n in qs]
       and axes(row0['raw_queried_roots'])==axes(r['queried_roots'])and axes(row0['owned_queried_roots'])==axes(ownroots),
       'whole original import/query/root-array relocation')
  row=dict(row0);row.update(raw_snapshot_sha256=r['snapshot_sha256'],raw_log_sha256=r['log_sha256'],
    raw_controller_source_sha256=sha(r['controller_source']),raw_controller_snapshot_sha256=r['controller_snapshot_sha256'],
    raw_observed_owner_handle=handle,raw_observed_owner_handle_sha256=sha(handle),
    raw_observed_owner_terminal_sha256=sha(terminal),raw_actual_child_terminal=r['actual_child_terminal_record'],
    raw_actual_child_terminal_sha256=r['actual_child_terminal_record_sha256'],raw_dependencies=sorted(deps),
    owned_dependencies=[OWN[m]for m in sorted(deps)],raw_log_queried_roots=actual,
    historical_raw_private_edges=r['private_dependencies'])
  for n in[src,rp,r['snapshot'],r['log'],r['controller_source'],r['controller_snapshot']]:merge(pins,{n:sha(n)})
  rows.append(row)
 for cohort,a in addition['actual_raw_acceptances'].items():
  accept=retain(pins,a['root_acceptance'],a['root_acceptance_sha256'])
  need(accept['status']==a['root_status']and type(accept['module_count'])is int
       and accept['module_count']=={'P282':4,'P284':3}[cohort]
       and type(accept['queried_root_count'])is int and accept['queried_root_count']==len(packet_roots[cohort]),
       'actual root raw-acceptance scope')
  merge(pins,accept['source_sha256']);peer=retain(pins,a['independent_review_freeze'],a['independent_review_freeze_sha256'])
  merge(pins,peer['source_sha256']);review=retain(pins,peer['checker_result'],peer['checker_result_sha256'])
  need(axes(review['queried_roots'])==axes(packet_roots[cohort]),'independent actual raw root/axiom arrays')
 need(len(rows)==7 and len(roots)==45,'actual new owner/root coverage')
 for n,h in[(MONITOR,MONITOR_SHA),(SERIAL,SERIAL_SHA)]:check(n,h);merge(pins,{n:h})
 serial=read(SERIAL)
 need(serial['owner_module_count']==7 and serial['owner_curated_root_count']==45
      and serial['prefix_reuse_or_unsampled_worker_exception']is False,'literal fresh-seven build contract')
 for item in serial['installed_Lake_source_snapshots'].values():merge(pins,{item['source_snapshot']:item['sha256']})
 return rows,roots,pins

def derive_selection(archive,prior=None):
 rows,roots,pins=raw_rows();base,bp=base_union();merge(pins,bp)
 p=read(PROPOSAL);expected_prior=p['prior_owned_math_source_sha256']
 need(prior is None or typed_equal(prior,expected_prior),'exact approved complete prior 732-source inventory')
 prior=expected_prior;merge(pins,prior);merge(pins,archive)
 virtual={r['target']:relocate(safe(r['source']).read_text())for r in rows}
 rg,rh=graph([r['source']for r in rows]);og,oh=graph(list(virtual),virtual)
 need(not any(n.startswith('review/exploration/')for n in oh),'owned graph contains no executable raw dependency')
 need(rg==p['raw_Lean_source_graph']and rh==p['raw_Lean_source_sha256']
      and og==p['virtual_owned_Lean_source_graph']and oh==p['virtual_owned_Lean_source_sha256'],
      'exact approved actual raw/virtual graphs and all bytes')
 need([len(rh),len(oh),len(set(rh)|set(oh))]==[273,273,280],'complete raw/owned/union scopes')
 merge(pins,rh)
 ordered=rows;seen=set()
 for row in ordered:
  need(set(row['raw_dependencies'])<=seen,'reviewed serial order is topological for actual raw imports')
  seen.add(row['raw_module'])
 return dict(schema='p285-reviewed-current-native-law-selection-v1',status='FROZEN_ACCEPTED_RAW_SELECTION_PROPER_PENDING',
  module_count=7,curated_root_count=45,leaves=ordered,own_import_module_map=OWN,foreign_import_module_map={},
  namespace_map=NS,namespace_replacement_order=NS_ORDER,raw_Lean_source_graph=rg,raw_Lean_source_closure=rh,
  owned_Lean_source_graph=og,owned_Lean_source_closure=oh,raw_source_count=len(rh),owned_source_count=len(oh),
  raw_and_owned_union_source_count=len(set(rh)|set(oh)),frozen_evidence=dict(sorted(pins.items())),
  prior_owned_math_source_sha256=prior,historical_registration_evidence=archive,historical_registration_current_path_not_required=True,
  base_counts=joint_module().count(base),new_root_names=sorted(roots),new_vendor_modules=[],existing_owned_files_modified=[],
  mathematical_body_changes=False,private_exports_or_caches_as_current_authority=False,proper_build_complete=False,
  full_checkpoint_complete=False,original_rows_promoted=False,P9_LAYER_complete=False,full_goal_complete=False)
def validate_selection():
 check(SELECTION,SELECTION_SHA);s=read(SELECTION)
 need(typed_equal(s,derive_selection(s['historical_registration_evidence'],s['prior_owned_math_source_sha256'])),
      'independently reconstruct complete current selection')
 return s
def control_sources():return [SELF,STAGE,PREPARE,MONITOR,SERIAL,SELECTION]
def expected_manifest(s):
 d=dict(s);d['files']=d.pop('leaves');d['schema']='p285-proper-current-native-law-promotion-v1';d['status']='STAGED_EXACT_BYTES_PROPER_PENDING'
 d.update(source_selection=SELECTION,source_selection_sha256=SELECTION_SHA,staging_script=STAGE,staging_script_sha256=sha(STAGE),
  source_guard=SELF,source_guard_sha256=sha(SELF),process_monitor=MONITOR,process_monitor_sha256=MONITOR_SHA,
  serial_contract=SERIAL,serial_contract_sha256=SERIAL_SHA,
  raw_and_owned_Lean_source_closure=dict(s['raw_Lean_source_closure'],**s['owned_Lean_source_closure']))
 return d


def artifact_keys(mod):
 tail=mod.replace('.','/');return {f'lean/.lake/build/lib/lean/{tail}{x}'for x in['.olean','.ilean','.trace']}|{f'lean/.lake/build/ir/{tail}{x}'for x in['.c','.setup.json']}

def validate_monitor(telemetry,allow_compiler,expected_source_count):
 need(set(telemetry)=={'schema','requested_sample_interval_ns','requested_source_interval_ns','ready_before_child',
      'ready_ns','child_pid_published_ns','child_pid','sample_count','process_snapshots','actual_sample_gaps_ns',
      'maximum_actual_sample_gap_ns','maximum_descendant_compilers_observed','maximum_repo_compilers_observed',
      'compiler_samples','sampler_errors','source_watcher_errors','source_walks','source_file_count','source_stat_checks',
      'process_sampler_joined','source_watcher_joined','join_completed_ns','source_sampling_decoupled',
      'unobserved_worker_coverage_claimed'},'closed actual monitor protocol')
 need(telemetry['schema']=='p281-independent-process-and-source-monitor-v1'and telemetry['ready_before_child']is True
      and telemetry['source_sampling_decoupled']is True and telemetry['unobserved_worker_coverage_claimed']is False,
      'actual independent ready sampler, no complete-coverage claim')
 need(telemetry['requested_sample_interval_ns']==20_000_000 and type(telemetry['requested_sample_interval_ns'])is int
      and telemetry['requested_source_interval_ns']==100_000_000 and type(telemetry['requested_source_interval_ns'])is int,'literal sampler cadence')
 rows=telemetry['process_snapshots'];need(type(rows)is list and rows and type(telemetry['sample_count'])is int
      and telemetry['sample_count']==len(rows),'actual process sampling ledger')
 starts=[];workers={};own=repo=0
 for row in rows:
  need(set(row)=={'begin_ns','end_ns','ancestor_pid','owned_pids','repository_pids','worker_samples'},'closed process snapshot')
  need(type(row['begin_ns'])is int and type(row['end_ns'])is int and 0<=row['begin_ns']<=row['end_ns'],'actual monotonic sample stamps')
  need(row['ancestor_pid']is None or type(row['ancestor_pid'])is int and row['ancestor_pid']==telemetry['child_pid'],
       'only actual published descendant anchor')
  need(all(type(v)is int and v>0 for k in ['owned_pids','repository_pids']for v in row[k]),'typed actual PIDs')
  need(len(row['owned_pids'])==len(set(row['owned_pids']))and len(row['repository_pids'])==len(set(row['repository_pids']))
       and set(row['owned_pids'])<=set(row['repository_pids'])and (row['ancestor_pid']is not None or row['owned_pids']==[]),
       'unique real repository/descendant sets, no descendants before publication')
  need(len(row['worker_samples'])==len(row['owned_pids'])
       and {w['pid']for w in row['worker_samples']}==set(row['owned_pids']),'one actual environment observation per owned process')
  own=max(own,len(row['owned_pids']));repo=max(repo,len(row['repository_pids']));starts.append(row['begin_ns'])
  for worker in row['worker_samples']:
   need(set(worker)=={'pid','command','LEAN_NUM_THREADS'},'closed sampled worker record')
   need(type(worker['pid'])is int and worker['pid']in row['owned_pids']and type(worker['command'])is str
        and worker['command'].split()and Path(worker['command'].split()[0]).name=='lean'and'--server'not in worker['command']
        and worker['LEAN_NUM_THREADS']=='1','actual sampled non-server Lean worker')
   workers.setdefault(worker['pid'],worker)
 need(starts==sorted(starts),'chronological process samples')
 gaps=[b-a for a,b in zip(starts,starts[1:])]
 need(typed_equal(telemetry['actual_sample_gaps_ns'],gaps)and type(telemetry['maximum_actual_sample_gap_ns'])is int
      and telemetry['maximum_actual_sample_gap_ns']==max(gaps,default=0),'derived actual cadence/gaps')
 need(type(telemetry['maximum_descendant_compilers_observed'])is int and telemetry['maximum_descendant_compilers_observed']==own
      and own<=(1 if allow_compiler else 0)and type(telemetry['maximum_repo_compilers_observed'])is int
      and telemetry['maximum_repo_compilers_observed']==repo and repo<=2,'actual compiler caps')
 need(typed_equal(list(workers.values()),telemetry['compiler_samples'])and telemetry['sampler_errors']==[]
      and telemetry['source_watcher_errors']==[]and telemetry['process_sampler_joined']is True
      and telemetry['source_watcher_joined']is True,'no watcher or joining failure')
 need(type(telemetry['ready_ns'])is int and telemetry['ready_ns']==rows[0]['end_ns']and rows[0]['ancestor_pid']is None
      and type(telemetry['child_pid_published_ns'])is int and type(telemetry['join_completed_ns'])is int
      and telemetry['ready_ns']<=telemetry['child_pid_published_ns']<=telemetry['join_completed_ns']
      and type(telemetry['child_pid'])is int and telemetry['child_pid']>0,'actual child publication and readiness')
 need(type(expected_source_count)is int and expected_source_count>0 and type(telemetry['source_file_count'])is int
      and telemetry['source_file_count']==expected_source_count and telemetry['source_walks'],
      'nonempty full source walk bound to every actual frozen input')
 for walk in telemetry['source_walks']:
  need(set(walk)=={'begin_ns','end_ns','files_checked'}and type(walk['begin_ns'])is int and type(walk['end_ns'])is int
       and 0<walk['begin_ns']<=walk['end_ns']and type(walk['files_checked'])is int
       and walk['files_checked']==expected_source_count,'typed complete actual source walk')
 need(telemetry['join_completed_ns']>=max(r['end_ns']for r in rows)
      and telemetry['join_completed_ns']>=max(w['end_ns']for w in telemetry['source_walks']),
      'actual join after every sampler/source-watcher operation')
 need(type(telemetry['source_stat_checks'])is int and telemetry['source_stat_checks']==sum(w['files_checked']for w in telemetry['source_walks']),
      'actual independent source-walk accounting')
 if allow_compiler:need(workers,'future proof/vendor/audit child requires an actual sampled worker')
 else:need(not workers and own==0,'no-build command observed zero owned compilers')

def validate_wait(row,command,allow_compiler,source_count,pins):
 need(row['command']==command and type(row['exit_code'])is int and row['exit_code']==0
      and row['monitor_exception']is None and row['environment_overrides']=={'LEAN_NUM_THREADS':'1'},'actual ordinary child zero')
 validate_monitor(row['monitor_telemetry'],allow_compiler,source_count)
 need(typed_equal(row['compiler_samples'],row['monitor_telemetry']['compiler_samples'])
      and typed_equal(row['maximum_descendant_compilers_observed'],row['monitor_telemetry']['maximum_descendant_compilers_observed'])
      and typed_equal(row['maximum_repo_compilers_observed'],row['monitor_telemetry']['maximum_repo_compilers_observed']),
      'row compiler observations derive from actual complete monitor ledger')
 child=retain(pins,row['actual_child_terminal_record'],row['actual_child_terminal_record_sha256'])
 need(set(child)==(MODULE_IMMEDIATE_KEYS if allow_compiler else PREFLIGHT_IMMEDIATE_KEYS),'closed actual immediate child receipt')
 need(child['schema']=='p285-immediate-proper-child-terminal-v1','new immediate child protocol')
 for key in ['command','exit_code','actual_child_pid','actual_wait_monotonic_ns','elapsed_nanoseconds','elapsed_seconds',
    'log','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','compiler_samples',
    'monitor_exception','monitor_telemetry','environment_overrides']:
  need(typed_equal(child[key],row[key]),'same typed actual immediate child field '+key)
 need(child['log_sha256']is None and child['post_hash_observations_not_yet_taken']is True
      and child['actual_owner_tool_terminal_still_required']is True,'immediate wait predates cryptographic post-observations')
 need(type(row['actual_child_pid'])is int and row['actual_child_pid']==row['monitor_telemetry']['child_pid']
      and type(row['actual_wait_monotonic_ns'])is int and row['actual_wait_monotonic_ns']>0
      and type(row['elapsed_nanoseconds'])is int and row['elapsed_nanoseconds']>0,'actual wait/child identity')
 need(type(row['elapsed_seconds'])in{int,float}and math.isfinite(row['elapsed_seconds'])and row['elapsed_seconds']>=0,
      'finite actual ordinary child timing metadata')
 need(row['monitor_telemetry']['child_pid_published_ns']<=row['actual_wait_monotonic_ns']
      <=row['monitor_telemetry']['join_completed_ns'],'actual publication <= wait <= joined telemetry')
 check(row['log'],row['log_sha256']);merge(pins,{row['log']:row['log_sha256']})

def validate_proper(m):
 b=read(BUILD);need(set(b)==PROPER_REPORT_KEYS,'closed proper report protocol')
 need(b['schema']=='p285-seven-owner-proper-build-v1'and b['status']=='PASS'
      and b['exception']is None and b['source_edits_during_build']is False and b['stability_errors']==[],
      'actual fresh-seven proper success')
 need(all(b[k]is False for k in['full_checkpoint_complete','original_rows_promoted','P9_LAYER_complete','full_goal_complete']),
      'proper-only scope flags')
 authority={n:sha(n)for n in control_sources()+[PROMOTION]}
 need(b['captured_prebuild_authority_sha256']==authority and b['report_authority_hash_role']=='CAPTURED_BEFORE_BUILD',
      'complete actual prebuild authority hashes')
 need(b['promotion_manifest']==PROMOTION and b['promotion_manifest_sha256']==sha(PROMOTION)
      and b['staging_script_sha256']==m['staging_script_sha256']==sha(STAGE),'actual report/current manifest/controller join')
 required=dict(m['frozen_evidence']);required.update(m['raw_and_owned_Lean_source_closure']);required.update(authority)
 need(all(b['frozen_source_bindings'].get(n)==h for n,h in required.items()),'all consumed sources/metadata frozen before build')
 verify(b['frozen_source_bindings']);pins=dict(b['frozen_source_bindings'])
 verify(b['before_run_snapshots']);need(set(b['before_run_snapshot_roles'])==set(authority)
      and set(b['before_run_snapshot_roles'].values())==set(b['before_run_snapshots'])
      and len(b['before_run_snapshots'])==7,'every actual authority has exactly one before snapshot')
 for n,snap in b['before_run_snapshot_roles'].items():
  need(check(snap,b['before_run_snapshots'][snap]).read_bytes()==safe(n).read_bytes(),'mandatory source-equal authority snapshot')
 merge(pins,b['before_run_snapshots'])
 need(type(b['module_count'])is int and b['module_count']==7 and type(b['queried_root_count'])is int
      and b['queried_root_count']==45 and len(b['modules'])==7 and len(b['dependency_preflights'])==7,
      'actual seven module/forty-five root/preflight arrays')
 expected_order=[f['owned_module']for f in m['files']]
 need(b['actual_compiler_target_order']==expected_order and type(b['new_compiler_invocation_count'])is int
      and b['new_compiler_invocation_count']==7 and len(b['actual_child_launches'])==7
      and b['reused_compiler_invocation_count']==0 and type(b['reused_compiler_invocation_count'])is int,
      'fresh serial seven exact actual compiler launches, no reuse')
 for f,row,pre,launch in zip(m['files'],b['modules'],b['dependency_preflights'],b['actual_child_launches'],strict=True):
  mod=f['owned_module'];need(row['module']==mod and row['source']==f['target']=='lean/'+mod.replace('.','/')+'.lean',
       'actual exact qualified owner source/order')
  need(typed_equal(launch,{'module':mod,'actual_child_pid':row['actual_child_pid'],'actual_child_exit_code':0})
       and type(launch['actual_child_exit_code'])is int,'actual compiler launch/terminal ledger')
  imports_now=imports(safe(f['target']).read_text());need(imports_now,'all seven selected modules have actual immediate imports')
  validate_wait(pre,['lake','--no-build','build']+['+'+n for n in imports_now],False,len(b['frozen_source_bindings']),pins)
  need(typed_equal(row['dependency_freshness_check'],pre),'actual import-freshness row join')
  validate_wait(row,['lake','build','+'+mod],True,len(b['frozen_source_bindings']),pins)
  child=read(row['actual_child_terminal_record'])
  need(child['module']==mod and child['source']==f['target']and child['snapshot']==row['snapshot']
       and child['source_sha256']is None and child['snapshot_sha256']is None,'actual module immediate prehash roles')
  check(row['source'],row['source_sha256']);need(row['source_sha256']==f['target_sha256'],'unchanged actual owned source')
  need(check(row['snapshot'],row['snapshot_sha256']).read_bytes()==safe(f['target']).read_bytes(),'actual module source snapshot')
  merge(pins,{row['snapshot']:row['snapshot_sha256']})
  actual=printed(safe(row['log']).read_text());need(axes(row['queried_roots'])==axes(f['owned_queried_roots'])
       and all(n in actual and set(actual[n])==set(a)for n,a in row['queried_roots'].items()),'actual complete relevant owned query/axiom map')
  need(set(row['lake_artifacts'])==artifact_keys(mod)and all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)
       for h in row['lake_artifacts'].values()),'five exact qualified documentary-only artifact keys')
  need(all(not k.startswith('PENDING')for k in row['lake_artifacts'].values()),'no invented artifact digests')
 # Owner tool session observation is a separate immutable operator receipt,
 # created only AFTER the build subprocess and its controller truly terminate.
 need(re.fullmatch(r'review/execution/P285_OWNED_BUILD_v[0-9]{2,}_CHECK.json',b['versioned_report']),
      'exact immutable versioned report path')
 merge(pins,{b['versioned_report']:sha(BUILD)})
 tag=b['versioned_report'].removesuffix('_CHECK.json')
 need(b['observed_owner_terminal']==tag+'_OWNER_TERMINAL.json'
      and b['observed_owner_handle']==tag+'_OWNER_HANDLE.json','literal external owner evidence paths')
 owner=retain(pins,b['observed_owner_terminal']);handle=retain(pins,b['observed_owner_handle'])
 need(type(owner['actual_exit_code'])is int and owner['actual_exit_code']==0 and type(owner['session_id'])is int
      and owner['actual_terminal_observed']is True and type(owner['actual_terminal_chunk'])is str and owner['actual_terminal_chunk']
      and owner['report']==BUILD and owner['report_sha256']==sha(BUILD),'actual externally observed whole-controller terminal')
 need(type(handle['session_id'])is int and handle['session_id']==owner['session_id'],'persisted actual owner handle/terminal identity')
 approval=retain(pins,b['execution_approval'],b['execution_approval_sha256'])
 need(approval['schema']=='p285-root-seven-owner-go-v1'and approval['status']=='ROOT_AUTHORIZED_EXACT_P285_ACTION'
      and approval['action']=='build'and type(approval['module_count'])is int and approval['module_count']==7
      and type(approval['curated_root_count'])is int and approval['curated_root_count']==45
      and approval['stage_sha256']==sha(STAGE)and approval['guard_sha256']==sha(SELF)
      and approval['selection_sha256']==SELECTION_SHA and approval['promotion_sha256']==sha(PROMOTION)
      and type(approval['maximum_owned_compilers'])is int and approval['maximum_owned_compilers']==1
      and type(approval['maximum_repo_compilers'])is int and approval['maximum_repo_compilers']==2
      and approval['LEAN_NUM_THREADS']=='1'and approval['member_or_scientific_calls_authorized']is False,
      'actual root build approval counts/code/source/resource join')
 ready=retain(pins,approval['source_ready_record'],approval['source_ready_record_sha256'])
 need(typed_equal(ready['source_sha256'],approval['source_sha256']),'entire approved actual source-ready map')
 merge(pins,approval['source_sha256'])
 need(b['frozen_source_bindings'].get(b['execution_approval'])==b['execution_approval_sha256']
      and b['frozen_source_bindings'].get(approval['source_ready_record'])==approval['source_ready_record_sha256'],
      'approval/source-ready actual frozen-before-child roles')
 for n in control_sources()+[PROMOTION,BUILD]:merge(pins,{n:sha(n)})
 verify(pins);return b,pins

def packet_data(require_proper=True):
 need(type(require_proper)is bool,'literal proper requirement');s=validate_selection();m=read(PROMOTION)
 need(typed_equal(m,expected_manifest(s)),'entire current exact promotion reconstructed')
 for row in m['files']:need(safe(row['target']).read_bytes()==relocate(safe(row['source']).read_text()).encode(),
      'actual whole-body namespace/import-only owner relocation')
 base,pins=base_union();merge(pins,s['frozen_evidence']);merge(pins,m['owned_Lean_source_closure'])
 for n in control_sources()+[PROMOTION]:merge(pins,{n:sha(n)})
 union=None
 if require_proper:
  b,bp=validate_proper(m);merge(pins,bp);j=joint_module()
  new=j.packet(j.own_descriptor(PROMOTION,BUILD,SELECTION,7,45),pins)
  need(not(set(base['owners'])&set(new['owners']))and not(set(base['roots'])&set(new['roots'])),'actual qualified disjoint owner/root sets')
  union=j.combine([base,new]);need(j.count(union)=={'modules':224,'roots':1355,'documentary_artifacts':1120},
       'actual qualified proper union, not merely additive integer assertion')
 verify(pins);return s,union,dict(sorted(pins.items()))
def check_sources(require_proper=True):
 s,u,pins=packet_data(require_proper)
 return dict(schema='p285-standalone-current-native-law-sources-v1',status='PASS_OWNED_CURRENT_NATIVE_LAW_SOURCES'if require_proper else'PASS_CURRENT_NATIVE_LAW_SOURCES_PROPER_PENDING',
  module_count=7,curated_root_count=45,proper_checked=require_proper,combined_counts=joint_module().count(u)if u is not None else None,
  actual_raw_source_count=s['raw_source_count'],actual_owned_source_count=s['owned_source_count'],source_sha256=pins,
  full_checkpoint_complete=False,original_rows_promoted=False,P9_LAYER_complete=False,full_goal_complete=False)
def qualified_union():
 s,u,pins=packet_data(True);return u,pins
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--sources-only',action='store_true');p.add_argument('--check-config',action='store_true');a=p.parse_args()
 print(json.dumps(validate_selection()if a.check_config else check_sources(not a.sources_only),indent=2,sort_keys=True))
