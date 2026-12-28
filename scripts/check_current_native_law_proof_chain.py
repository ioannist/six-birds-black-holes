#!/usr/bin/env python3
"""HELD source candidate: two actual new proper guards + unchanged old33 chain.

Prospective canonical path scripts/check_current_native_law_proof_chain.py.
No call/return count is accepted without the later real canonical baseline.
Primary numerical validation and full Theory/audit remain separate obligations.
"""
from pathlib import Path
import hashlib,importlib.util,json,sys
ROOT=Path(__file__).resolve().parents[1]
SELF='scripts/check_current_native_law_proof_chain.py'
OLD='scripts/check_runtime_native_proof_chain.py'
OLD_SHA='4b4ff3407a18adecdece9d3679ecd2d61d9840585186cb5b2a7abea6264bd4d3'
SELECTIVE='scripts/check_selective_certificate_sources.py'
SELECTIVE_SHA='b28e9a82b2a4a5624840890ee6fcbabd4f99dc637714ebfb4ec6a9578ed1dc5a'
CURRENT='scripts/check_current_native_law_sources.py'
CURRENT_SHA='d4819e5aec5245981c411c14cf2339b001e8df0faf7261e116b8b74f6191916b'
BASE_COUNTS={'modules':196,'roots':1192,'documentary_artifacts':980}
SELECTIVE_COUNTS={'modules':217,'roots':1310,'documentary_artifacts':1085}
COUNTS={'modules':224,'roots':1355,'documentary_artifacts':1120}
# There are only six CPython monitoring slots (0..5). Reuse slot5 SEQUENTIALLY
# and release it before the unchanged old runtime wrapper takes its own slot5.
TOOL=5
TOOL_NAME='six-birds-current-native-law'
IMPLEMENTATIONS={
 'scripts/check_runtime_native_proof_chain.py':OLD_SHA,
 'scripts/check_literal_native_proof_chain.py':'419d25ff34dff216bd4c8424f7416139416f9ddb40bccb0f169502a075181b04',
 'scripts/check_acquisition_proof_chain.py':'88eb73de3d27668792476606d5cc8016f49a629f6993fb7efa642e8191211d10',
 'scripts/check_joint_proof_chain.py':'928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b',
 'scripts/check_extended_proof_chain.py':'4e1da9cd45ac56af47e516f2200be0600d879b72e83390440c7172da44af3e79',
 'scripts/check_current_proof_chain.py':'46701c2e2c1e57416d9b485b75b1712b7068fec60f6e5993b4c15d138f791418',
 'scripts/observe_proof_chain.py':'955bc4627ae6312fd9568aeae455bd36322002a22c999b317a2b98ac6a6bb8f9'}
def need(v,why):
 if not v:raise ValueError(why)
def source(n):
 need(type(n)is str and n and not Path(n).is_absolute()and str(Path(n))==n
      and'..'not in Path(n).parts and'.lake'not in Path(n).parts,'exact repository source path')
 p=ROOT/n;need(p.resolve()==p and p.is_file(),'current repository source '+n);return p
def sha(n):return hashlib.sha256(source(n).read_bytes()).hexdigest()
def load(n,h):
 need(type(h)is str and len(h)==64 and sha(n)==h,'frozen implementation '+n)
 spec=importlib.util.spec_from_file_location('p286_'+Path(n).stem,source(n));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def typed_equal(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return set(a)==set(b)and all(typed_equal(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(typed_equal(x,y)for x,y in zip(a,b))
 return a==b
def merge(pins,values):
 need(type(values)is dict,'actual consumed source map')
 for n,h in values.items():
  need(type(h)is str and len(h)==64 and sha(n)==h,'fresh current source '+n)
  need(n not in pins or pins[n]==h,'same source across real phases '+n);pins[n]=h
def covered(initial,values,role):
 need(type(values)is dict and set(values)<=set(initial),'all '+role+' returned source names frozen BEFORE actual guards')
 need(all(type(h)is str and initial[n]==h for n,h in values.items()),'all '+role+' hashes agree with initial freeze')
def subset(old,new,role):
 for key in['owners','roots','documentary']:
  need(all(n in new[key]and typed_equal(v,new[key][n])for n,v in old[key].items()),'actual qualified '+role+' retained '+key)
def observe(guard,path,status,modules,roots,counts):
 need(hasattr(sys,'monitoring')and sys.getprofile()is None,'actual CPython local nonprofile observer')
 mon=sys.monitoring;need(mon.get_tool(TOOL)is None,'sequential new observer slot5 free')
 filename=str(source(path));calls=[];returns=[];errors=[];tracked={}
 def target(code):return code.co_filename==filename and code.co_name=='check_sources'
 def start(code,_offset):
  if not target(code):return mon.DISABLE
  frame=sys._getframe(1);need(frame.f_code is code,'actual selected proper guard frame')
  tracked[id(code)]=code;mon.set_local_events(TOOL,code,mon.events.PY_RETURN)
  calls.append(frame.f_locals.get('require_proper')is True)
 def returned(code,_offset,value):
  need(target(code)and id(code)in tracked,'actual tracked proper return')
  valid=(type(value)is dict and value.get('status')==status and type(value.get('module_count'))is int
   and value['module_count']==modules and type(value.get('curated_root_count'))is int and value['curated_root_count']==roots
   and value.get('proper_checked')is True and typed_equal(value.get('combined_counts'),counts))
  if valid:returns.append(True)
  else:errors.append('actual proper guard returned wrong result')
 mon.use_tool_id(TOOL,TOOL_NAME)
 try:
  mon.register_callback(TOOL,mon.events.PY_START,start);mon.register_callback(TOOL,mon.events.PY_RETURN,returned)
  mon.set_events(TOOL,mon.events.PY_START);result=guard.check_sources(True)
  need(mon.get_tool(TOOL)==TOOL_NAME,'own observer slot retained through actual call')
 finally:
  mon.set_events(TOOL,0)
  for code in tracked.values():mon.set_local_events(TOOL,code,0)
  mon.register_callback(TOOL,mon.events.PY_START,None);mon.register_callback(TOOL,mon.events.PY_RETURN,None);mon.free_tool_id(TOOL)
 need(calls==[True]and returns==[True]and not errors and len(tracked)==1,'one genuine proper call/return and actual code object')
 need(mon.get_tool(TOOL)is None and sys.getprofile()is None,'slot5 released BEFORE next phase')
 return result,dict(calls=1,successful_returns=1,require_proper=True,tracked_code_objects=1,monitor_slot=TOOL,monitor_slot_released=True)
def check():
 old=load(OLD,OLD_SHA);selective=load(SELECTIVE,SELECTIVE_SHA);current=load(CURRENT,CURRENT_SHA)
 code_before=dict(IMPLEMENTATIONS,**{SELF:sha(SELF),SELECTIVE:SELECTIVE_SHA,CURRENT:CURRENT_SHA})
 # These are actual DATA-ONLY proper/source reconstructions, never cached
 # check_sources PASS or a skipped old full guard. Freeze EVERYTHING first.
 full_before,pins=current.qualified_union();selective_before,selective_pins=selective.qualified_union()
 merge(pins,selective_pins);merge(pins,code_before)
 joint=current.joint_module()
 need(typed_equal(joint.count(full_before),COUNTS)and typed_equal(joint.count(selective_before),SELECTIVE_COUNTS),
      'actual qualified proper maps before all phases')
 subset(selective_before,full_before,'selective cohort')
 initial=dict(pins)
 first,first_observed=observe(selective,SELECTIVE,'PASS_OWNED_SELECTIVE_CERTIFICATE_SOURCES',21,118,SELECTIVE_COUNTS)
 covered(initial,first['source_sha256'],'new selective proper guard');merge(pins,first['source_sha256'])
 second,second_observed=observe(current,CURRENT,'PASS_OWNED_CURRENT_NATIVE_LAW_SOURCES',7,45,COUNTS)
 covered(initial,second['source_sha256'],'new current-native proper guard');merge(pins,second['source_sha256'])
 previous=old.check()
 need(previous['status']=='PASS_RUNTIME_NATIVE_MONITORED_PROOF_SOURCE_CHAIN'
      and type(previous['actual_guard_calls_total'])is int and previous['actual_guard_calls_total']==33
      and type(previous['distinct_guard_paths'])is int and previous['distinct_guard_paths']==19
      and previous['predecessor_success_cache_used']is False and typed_equal(previous['combined_counts'],BASE_COUNTS),
      'unchanged genuine old33/19 full chain, no predecessor substitution')
 covered(initial,previous['source_sha256'],'unchanged old33 chain');merge(pins,previous['source_sha256'])
 full_after,after=current.qualified_union();covered(initial,after,'post-phase proper union');merge(pins,after)
 need(typed_equal(full_before,full_after)and pins==initial,'actual qualified source/evidence maps identical before/after ALL guards')
 need(typed_equal(joint.count(full_after),COUNTS)and typed_equal(second['combined_counts'],COUNTS),'actual final qualified owner/root/artifact union')
 subset(previous['qualified_proper_union'],full_after,'old33 cohort')
 need(typed_equal(joint.count(selective_before),first['combined_counts']),'actual selective proper union')
 merge(pins,code_before);need(all(sha(n)==h for n,h in pins.items()),'all consumed sources unchanged after actual full chain')
 need(type(previous['P119_required_proper_calls'])is int and previous['P119_required_proper_calls']>0
      and type(previous['P119_successful_proper_returns'])is int
      and previous['P119_required_proper_calls']==previous['P119_successful_proper_returns'],'actual unchanged P119 proper calls/returns')
 return dict(status='PASS_CURRENT_NATIVE_LAW_MONITORED_PROOF_SOURCE_CHAIN',combined_counts=COUNTS,qualified_proper_union=full_after,
  selective_certificate_observation=first_observed,selective_certificate_result=first,
  current_native_law_observation=second_observed,current_native_law_result=second,runtime_native_result=previous,
  actual_guard_calls_total=previous['actual_guard_calls_total']+first_observed['calls']+second_observed['calls'],
  distinct_guard_paths=previous['distinct_guard_paths']+2,
  P119_required_proper_calls=previous['P119_required_proper_calls'],P119_successful_proper_returns=previous['P119_successful_proper_returns'],
  source_sha256=dict(sorted(pins.items())),old_wrapper_implementation_unchanged=True,
  source_evidence_frozen_before_all_full_guards=True,returned_source_maps_covered_by_initial_freeze=True,
  qualified_union_unchanged_across_all_full_guards=True,predecessor_success_cache_used=False,
  primary_numerical_source_check_included=False,global_Theory_import_or_axiom_audit_performed=False,
  scientific_reconstruction_performed=False,full_goal_complete=False)
if __name__=='__main__':print(json.dumps(check(),sort_keys=True))
