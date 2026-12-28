#!/usr/bin/env python3
"""UNEXECUTED P272 candidate: runtime-native guard, then tested literal-native32 chain.

Intended canonical path scripts/check_runtime_native_proof_chain.py. Root alone
may install/authorize a real baseline after both components and source review.
Primary numerical validation and actual Theory audit remain separate duties.
"""
from pathlib import Path
import hashlib,importlib.util,json,sys
ROOT=Path(__file__).resolve().parents[1]
SELF='scripts/check_runtime_native_proof_chain.py'
OLD='scripts/check_literal_native_proof_chain.py'
OLD_SHA='419d25ff34dff216bd4c8424f7416139416f9ddb40bccb0f169502a075181b04'
GUARD='scripts/check_runtime_native_sources.py'
GUARD_SHA='5cc5d9bb811a3854676cee877e6f76b9f07820d7ee53bb529640a52a571a44a7'
COUNTS={'modules':196,'roots':1192,'documentary_artifacts':980}
TOOL=5
TOOL_NAME='six-birds-runtime-native'
def need(v,message):
 if not v:raise ValueError(message)
def source(n):
 need(type(n)is str and n and not Path(n).is_absolute()and str(Path(n))==n and '..'not in Path(n).parts and '.lake'not in Path(n).parts,'repo-only source')
 p=ROOT/n;need(p.resolve()==p and p.is_file(),'actual repo source '+n);return p
def sha(n):return hashlib.sha256(source(n).read_bytes()).hexdigest()
def load(n,h):
 need(sha(n)==h,'frozen source '+n)
 spec=importlib.util.spec_from_file_location('p272_'+Path(n).stem,source(n));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def merge(pins,values):
 need(type(values)is dict,'actual consumed pins')
 for n,h in values.items():
  need(type(h)is str and len(h)==64 and sha(n)==h,'fresh current binding '+n)
  need(n not in pins or pins[n]==h,'unchanged consumed source '+n);pins[n]=h
def covered_by_initial(initial,values,label):
 need(type(values)is dict,'actual returned source map '+label)
 missing=set(values)-set(initial)
 need(not missing,'returned '+label+' names absent from INITIAL pre-phase freeze: '+repr(sorted(missing)))
 need(all(type(h)is str and initial[n]==h for n,h in values.items()),'returned '+label+' hashes match INITIAL pre-phase freeze')
def observe(guard):
 need(hasattr(sys,'monitoring')and sys.getprofile()is None,'local nonprofile observer')
 mon=sys.monitoring;need(mon.get_tool(TOOL)is None,'slot5 free before new phase')
 filename=str(source(GUARD));calls=[];returns=[];errors=[];tracked={}
 def target(code):return code.co_name=='check_sources'and code.co_filename==filename
 def start(code,_offset):
  if not target(code):return mon.DISABLE
  frame=sys._getframe(1);need(frame.f_code is code,'actual guard frame')
  tracked[id(code)]=code;mon.set_local_events(TOOL,code,mon.events.PY_RETURN)
  calls.append(frame.f_locals.get('require_proper')is True)
 def returned(code,_offset,value):
  need(target(code)and id(code)in tracked,'actual guard return frame')
  valid=(type(value)is dict and value.get('status')=='PASS_OWNED_RUNTIME_NATIVE_SOURCES'
   and type(value.get('module_count'))is int and value['module_count']==14
   and type(value.get('curated_root_count'))is int and value['curated_root_count']==69
   and value.get('proper_checked')is True and value.get('combined_counts')==COUNTS)
  if valid:returns.append(True)
  else:errors.append('unexpected actual proper guard return')
 mon.use_tool_id(TOOL,TOOL_NAME)
 try:
  mon.register_callback(TOOL,mon.events.PY_START,start);mon.register_callback(TOOL,mon.events.PY_RETURN,returned)
  mon.set_events(TOOL,mon.events.PY_START);result=guard.check_sources(True)
  need(mon.get_tool(TOOL)==TOOL_NAME,'own observer slot')
 finally:
  mon.set_events(TOOL,0)
  for code in tracked.values():mon.set_local_events(TOOL,code,0)
  mon.register_callback(TOOL,mon.events.PY_START,None);mon.register_callback(TOOL,mon.events.PY_RETURN,None);mon.free_tool_id(TOOL)
 need(calls==[True]and returns==[True]and not errors,'one actual proper call and successful return')
 need(mon.get_tool(TOOL)is None and sys.getprofile()is None,'new slot released BEFORE old chain')
 return result,dict(calls=1,successful_returns=1,require_proper=True,tracked_code_objects=len(tracked),monitor_slot_released=True)
def check():
 old=load(OLD,OLD_SHA);guard=load(GUARD,GUARD_SHA)
 before={SELF:sha(SELF),OLD:OLD_SHA,GUARD:GUARD_SHA}
 # DATA-ONLY reconstruction captures ALL consumed input/source/build bindings
 # before any actual guard phase; it is not substituted for phase execution.
 union_before,pins=guard.qualified_union();merge(pins,before)
 initial=dict(pins)
 new,observation=observe(guard)
 covered_by_initial(initial,new['source_sha256'],'new proper guard')
 merge(pins,new['source_sha256'])
 # Slot5 was released; the tested old32 chain uses4/3 in its original order.
 previous=old.check()
 need(previous['status']=='PASS_LITERAL_NATIVE_MONITORED_PROOF_SOURCE_CHAIN'
  and type(previous['actual_guard_calls_total'])is int and previous['actual_guard_calls_total']==32
  and type(previous['distinct_guard_paths'])is int and previous['distinct_guard_paths']==18
  and previous['predecessor_success_cache_used']is False,'unchanged genuine old32/18 result')
 need(previous['combined_counts']=={'modules':182,'roots':1123,'documentary_artifacts':910},'actual old qualified counts')
 covered_by_initial(initial,previous['source_sha256'],'unchanged old32 chain')
 merge(pins,previous['source_sha256'])
 union_after,after=guard.qualified_union()
 covered_by_initial(initial,after,'post-phase qualified union')
 merge(pins,after)
 need(pins==initial,'no source names or hashes added after INITIAL pre-phase freeze')
 need(union_before==union_after,'identical actual qualified owner/root/documentary maps across all phases')
 j=guard.joint_module();need(j.count(union_after)==new['combined_counts']==COUNTS,'actual qualified196/1192/980 union')
 # Verify the old union is genuinely retained, not merely its integer count.
 for key in ['owners','roots','documentary']:
  need(all(k in union_after[key]and union_after[key][k]==v for k,v in previous['qualified_proper_union'][key].items()),'retained actual old qualified '+key)
 merge(pins,before);need(all(sha(n)==h for n,h in pins.items()),'all consumed inputs stable after both genuine phases')
 return dict(status='PASS_RUNTIME_NATIVE_MONITORED_PROOF_SOURCE_CHAIN',combined_counts=COUNTS,
  qualified_proper_union=union_after,runtime_native_observation=observation,runtime_native_result=new,
  literal_native_result=previous,actual_guard_calls_total=33,distinct_guard_paths=19,
  P119_required_proper_calls=previous['P119_required_proper_calls'],P119_successful_proper_returns=previous['P119_successful_proper_returns'],
  source_sha256=dict(sorted(pins.items())),old_wrapper_implementation_unchanged=True,
  source_evidence_frozen_before_all_full_guards=True,returned_source_maps_covered_by_initial_freeze=True,qualified_union_unchanged_across_all_full_guards=True,
  predecessor_success_cache_used=False,primary_numerical_source_check_included=False,
  global_Theory_import_or_axiom_audit_performed=False,scientific_reconstruction_performed=False,full_goal_complete=False)
if __name__=='__main__':print(json.dumps(check(),sort_keys=True))
