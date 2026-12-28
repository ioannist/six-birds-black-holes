#!/usr/bin/env python3
"""Validate the frozen original-source geometric family and actual proper owners.

Runs the unchanged full P204 canonical base. Reads repository sources/evidence
only; private raw exports and qualified cache artifacts are documentary strings.
No raw/stage/review helper, Lean, producer or held-out member is executed.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
BASE_HELPER='scripts/check_averaged_island_sources.py'
BASE_HELPER_SHA='3b9a1ad5e22a8d658d69a6a816debb80e2c8500b699e90468fec393d056129f1'
SELECTION='docs/sources/P221_GEOMETRIC_FRONTIER_SOURCE_SELECTION.json'
SELECTION_SHA='fd2739c6304d631ce4eda245e5e56b55a38729171c5213decf2aa3e8dca34fa9'
PROMOTION='docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json'
PROMOTION_SHA='341d3e3aa21bb90e7194bccadc9221966b71a28d0bab8b54bf0d8f326ef4dbff'
BUILD='review/execution/P221_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P221_STAGE.py'
STAGE_SHA='a6e2c3a3669bf3871abcc1f50d296821b2c9c0212d0ebe10ce8f0726dc5bc1f5'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
BUNDLE='review/exploration/P200_FORMAL_FAMILY_KERNEL_BUNDLE_v01.json'
BUNDLE_SHA='6a668e1cb073b2cebf3d507000db8cc9de281a0adb31966968b82a90df965bd8'
ALLOWED={'propext','Classical.choice','Quot.sound'}
FORBIDDEN=('review/execution/P161','review/execution/P162','review/execution/P170','review/P178','review/execution/P186','review/P188','review/execution/P217','review/P218')
OWN={'P200_GEOMETRIC_PAIR': 'SixBirdsBH.Evaporation.GeometricFrontier.Pair', 'P200_GEOMETRIC_CONTRACTION4': 'SixBirdsBH.Evaporation.GeometricFrontier.Contraction4', 'P200_GEOMETRIC_SCHEDULE4': 'SixBirdsBH.Evaporation.GeometricFrontier.Schedule4', 'P200_GEOMETRIC_KERNEL4': 'SixBirdsBH.Evaporation.GeometricFrontier.Kernel4', 'P200_GEOMETRIC_DENSITY4': 'SixBirdsBH.Evaporation.GeometricFrontier.Density4', 'P200_GEOMETRIC_RELABEL': 'SixBirdsBH.Evaporation.GeometricFrontier.Relabel', 'P200_GEOMETRIC_BLANK4': 'SixBirdsBH.Evaporation.GeometricFrontier.Blank4', 'P200_GEOMETRIC_ORIGINAL4': 'SixBirdsBH.Evaporation.GeometricFrontier.Original4', 'P200_GEOMETRIC_RETURN4': 'SixBirdsBH.Evaporation.GeometricFrontier.Return4', 'P200_GEOMETRIC_CONTRACTION5': 'SixBirdsBH.Evaporation.GeometricFrontier.Contraction5', 'P200_GEOMETRIC_SCHEDULE5': 'SixBirdsBH.Evaporation.GeometricFrontier.Schedule5', 'P200_GEOMETRIC_KERNEL5': 'SixBirdsBH.Evaporation.GeometricFrontier.Kernel5', 'P200_GEOMETRIC_DENSITY5': 'SixBirdsBH.Evaporation.GeometricFrontier.Density5', 'P200_GEOMETRIC_BLANK5': 'SixBirdsBH.Evaporation.GeometricFrontier.Blank5', 'P200_GEOMETRIC_ORIGINAL5': 'SixBirdsBH.Evaporation.GeometricFrontier.Original5', 'P200_GEOMETRIC_RETURN5': 'SixBirdsBH.Evaporation.GeometricFrontier.Return5', 'P200_GEOMETRIC_FAMILIES5': 'SixBirdsBH.Evaporation.GeometricFrontier.Families5', 'P200_GEOMETRIC_FAMILY_SOURCE5': 'SixBirdsBH.Evaporation.GeometricFrontier.FamilySource5', 'P200_GEOMETRIC_COMPARISON5': 'SixBirdsBH.Evaporation.GeometricFrontier.Comparison5', 'P200_GEOMETRIC_VERTEX': 'SixBirdsBH.Evaporation.GeometricFrontier.Vertex', 'P200_GEOMETRIC_NUMERIC': 'SixBirdsBH.Evaporation.GeometricFrontier.Numeric'}
NAMESPACE={'SixBirdsBH.Research.GeometricFrontier': 'SixBirdsBH.Evaporation.GeometricFrontier'}
RAW_KEYS={'private_dependencies', 'queried_roots', 'source_sha256', 'source', 'schema', 'log_sha256', 'bindings_stable', 'compiler_samples', 'queried_root_count', 'source_bindings', 'terminal_exit_code', 'log', 'environment_overrides', 'maximum_descendant_compilers_observed', 'status', 'elapsed_seconds', 'command', 'expected_roots', 'snapshot', 'maximum_repo_compilers_observed', 'monitor_errors', 'size5_members_evaluated', 'snapshot_sha256', 'full_goal_complete', 'export_sha256', 'controller_snapshot_sha256', 'export', 'controller_snapshot', 'controller_source', 'full_P5_TARGETS_complete'}
SCOPE={'physical_sizes': [4, 5], 'diary_qubits': 1, 'formation_qubits': 1, 'local_word_domain': 'all finite two-wire Clifford words, exact phase', 'original_zero_blanks_required': True, 'arbitrary_correlated_mixed_DF_E': True, 'four_actual_original_source_conventions': True, 'conditioned_q0_qm_distinct_from_formation_purified_diagnostics': True, 'all_natural_cuts_and_terminal_absorption': True, 'current_partial_frontier_not_future_boundary': True, 'all_actual_access_subsets': True, 'full_Ref_and_EF_roles_retained': True, 'models': ['fixed-incidence geometric Clifford-isometry graph', 'fixed-pair gate family', 'fixed-neighbor brickwork'], 'cross_model_physical_equivalence_assumed': False, 'named_original_entropy_lenses': True, 'conditional_same_native_code_uniform_unknown_formation': True, 'native_bounds_are_upper_bounds_not_depth_minima': True, 'semantic_legal_interior_budget_grade_returns': True, 'uniform_normalizer_probability_transfer': False, 'size5_members_evaluated': 0, 'new_numeric_or_heldout_artifacts_generated': False, 'prediction_registry_freeze_or_scoring': False, 'RT_or_min_cut_equality': False, 'Python_execution_or_RNG_verification': False, 'P5_TARGETS_row_complete': False, 'gravity_or_full_goal_complete': False}
PROCESS_KEYS=['monitor_errors', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'compiler_samples', 'environment_overrides']
RAW_REVIEW={'check': 'review/P213_GEOMETRIC_PROOF_REVIEW_CHECK_v03.json', 'expected_status': 'PASS_RAW_ORIGINAL_GEOMETRIC_FAMILY_KERNEL_PROOF_REVIEW', 'review_kind': 'independent_raw_proof_review_attribution_corrected_v03', 'bindings_key': 'repo_bindings'}
BASE_REVIEW={'check': 'review/P214_AVERAGED_ISLAND_INTEGRATION_REVIEW_CHECK.json', 'expected_status': 'PASS_OWNED_PROOF_SOURCE_REVIEW', 'review_kind': 'independent_base_ownership_review_reused_by_configuration_author', 'bindings_key': 'source_sha256'}
ROOT_REVIEW={'check': 'review/P213_ROOT_RAW_ACCEPTANCE_v01.json', 'expected_status': 'PASS_RAW_SOURCE_AND_SHARED_ADAPTER_CHILD', 'review_kind': 'root_raw_acceptance_route_scope_advice_not_independent_author'}

def need(v,message):
    if not v:raise ValueError(message)

def bootstrap():
    path=ROOT/BASE_HELPER
    need(path.resolve()==path and hashlib.sha256(path.read_bytes()).hexdigest()==BASE_HELPER_SHA,'frozen full P204 canonical base')
    spec=importlib.util.spec_from_file_location('geometric_frontier_full_base',path)
    h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h);return h

def local_name(n):
    need(type(n)is str and n and not Path(n).is_absolute()and str(Path(n))==n and'..'not in Path(n).parts and'.lake'not in Path(n).parts,'repository-relative authority')
    need(n!='lean/SixBirdsBH/Theory.lean'and not n.startswith(FORBIDDEN),'no live registration/execution authority')
    need((ROOT/n).resolve()==ROOT/n,'no source symlink alias')

def safe(h,n):local_name(n);return h.safe(n)
def read(h,n):safe(h,n);return h.read(n)
def verify(h,d,names):
    need(type(d)is dict,'binding map')
    for n,v in d.items():
        need(type(v)is str and re.fullmatch('[0-9a-f]{64}',v),'sha256 metadata')
        safe(h,n);h.verify({n:v});names.add(n)

def typed_equal(a,b):
    if type(a)is not type(b):return False
    if type(b)is dict:return set(a)==set(b)and all(typed_equal(a[k],b[k])for k in b)
    if type(b)is list:return len(a)==len(b)and all(typed_equal(x,y)for x,y in zip(a,b))
    return a==b

def relocation(text):
    for before,after in NAMESPACE.items():text=text.replace(before,after)
    return text

def whole_body(text):
    return '\n'.join('import '+OWN.get(line[7:],line[7:])if line.startswith('import ')else relocation(line)for line in text.splitlines())+'\n'

def source_graph(h,starts,names):
    out={};todo=list(starts)
    bases=[ROOT/'lean',ROOT/'review/exploration']+[p for p in sorted((ROOT/'lean/vendor').iterdir())if p.is_dir()]
    while todo:
        n=todo.pop()
        if n in out:continue
        text=safe(h,n).read_text();names.add(n)
        imports=re.findall(r'^import\s+([\w.]+)\s*$',text,re.M);out[n]=imports
        for module in imports:
            tail=Path(*module.split('.')).with_suffix('.lean')
            found=[str((b/tail).relative_to(ROOT))for b in bases if(b/tail).is_file()]
            need(len(found)<=1,'unique local import '+module)
            if found:todo.extend(found)
            else:need(module in{'Mathlib','Lean','Init','Std'}or module.startswith(('Mathlib.','Lean.','Init.','Std.')),'unresolved local import '+module)
    return dict(sorted(out.items()))

def printed(h,n,names):
    p=safe(h,n);text=p.read_text();names.add(n)
    need(not re.search(r'error(?:\([^\n]*\))?:|sorryAx|Lean\.ofReduceBool',text),'successful log error/axiom scan')
    return h.printed_axioms(p)

def raw_receipt(h,r,row,leaf,names):
    need(type(r)is dict and set(r)==RAW_KEYS and len(RAW_KEYS)==30 and r['schema']=='p200-geometric-frontier-focused-kernel-check-v1','literal monitored30-key P200 protocol')
    need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual stable raw success')
    module=row['raw_module'];version=leaf['version'];source='review/exploration/'+module+'.lean'
    snapshot='review/exploration/'+module+'_'+version+'.lean';controller='review/exploration/P200_GEOMETRIC_BUILD.py'
    csnapshot='review/exploration/'+module+'_'+version+'_CONTROLLER.py'
    need(r['source']==source==row['source']and r['snapshot']==snapshot==row['raw_snapshot'],'actual raw source/snapshot roles')
    need(type(r['source_sha256'])is str and r['source_sha256']==r['snapshot_sha256']==row['source_sha256']==r['source_bindings'][source],'scalar actual raw source hash')
    need(r['controller_source']==controller==row['raw_controller_source']and r['controller_snapshot']==csnapshot==row['raw_controller_snapshot'],'real raw controller roles, not None')
    need(row['receipt_kind']==leaf['receipt_kind']=='P200_MONITORED_SCALAR_SOURCE_HASH_ACTUAL_CONTROLLER_SNAPSHOT','literal actual raw receipt kind')
    need(r['monitor_errors']==[]and typed_equal(r['environment_overrides'],{'LEAN_NUM_THREADS':'1'}),'actual monitored raw invocation')
    for k,limit in [('maximum_descendant_compilers_observed',1),('maximum_repo_compilers_observed',2)]:
        need(type(r[k])is int and 0<=r[k]<=limit,'actual raw process count')
    need(type(r['compiler_samples'])is list and r['compiler_samples']and all(type(x)is dict and type(x['pid'])is int and x['pid']>0 and type(x['command'])is str and x['LEAN_NUM_THREADS']in{'1','exited before environment sample'}for x in r['compiler_samples']),'actual raw compiler samples')
    process={k:r[k]for k in PROCESS_KEYS}
    need(typed_equal(row['raw_process_evidence'],process)and typed_equal(leaf['raw_process_evidence'],process),'raw process evidence actually populated')
    need(type(r['command'])is list and all(type(x)is str for x in r['command'])and r['command'][:4]==['lake','env','bash','-c']and 'lean -j1 -R ../review/exploration'in r['command'][4]and r['command'][-2]=='../review/exploration/'+module+'.lean','actual raw Lean command')
    need(type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0 and r['full_P5_TARGETS_complete']is False and r['full_goal_complete']is False,'raw scope honesty')
    need(type(r['queried_root_count'])is int and r['queried_root_count']==len(r['queried_roots']),'typed raw root count')
    need(row['recorded_source_bindings']==r['source_bindings'],'original raw source-binding map retained')
    history=[]
    for n,v in r['source_bindings'].items():
        if n==controller and h.sha(safe(h,n))!=v:
            need(v==r['controller_snapshot_sha256'],'only actual named controller-history resolution')
            verify(h,{csnapshot:v},names);history.append(dict(original_path=n,historical_sha256=v,snapshot=csnapshot))
        else:verify(h,{n:v},names)
    need(row['historical_controller_roles']==history and row['raw_historical_controller_sha256']==r['source_bindings'][controller],'historical controller roles not skipped/fabricated')
    need(row['raw_controller_source_sha256']==h.sha(safe(h,controller))and row['raw_controller_snapshot_sha256']==r['controller_snapshot_sha256'],'current and actual historical controller hashes distinct roles')
    verify(h,{snapshot:r['snapshot_sha256'],csnapshot:r['controller_snapshot_sha256'],r['log']:r['log_sha256']},names)
    need(safe(h,snapshot).read_bytes()==safe(h,source).read_bytes(),'actual successful source snapshot')
    need(row['raw_log']==r['log']and row['raw_log_sha256']==r['log_sha256']and row['raw_snapshot_sha256']==r['snapshot_sha256'],'actual raw log/snapshot bindings')
    need(r['export']==f'/tmp/{module}_{version}/{module}.olean'and type(r['export_sha256'])is str and re.fullmatch('[0-9a-f]{64}',r['export_sha256'])and row['historical_raw_export_sha256']==leaf['historical_raw_export_sha256']==r['export_sha256'],'documentary export identity, never opened')
    return r['source_bindings']

def require_proper(h,selection,manifest,names,required=True):
    """Data-only new proper check; never opens any raw or owned cache artifact."""
    need(type(required)is bool,'literal proper requirement')
    if not (ROOT/BUILD).is_file():
        need(not required,'P221 actual proper report is still pending');return False
    report=read(h,BUILD);names.add(BUILD)
    need(report['schema']=='p221-proper-geometric-frontier-source-build-v1'and report['status']=='PASS'and report['exception']is None and report['source_edits_during_build']is False,'actual whole proper successful terminal and stability')
    need(type(report['module_count'])is int and report['module_count']==21 and type(report['queried_root_count'])is int and report['queried_root_count']==135 and len(report['modules'])==21,'typed actual proper21/135')
    need(report['promotion_manifest']==PROMOTION and report['promotion_manifest_sha256']==h.sha(safe(h,PROMOTION))and report['staging_script_sha256']==STAGE_SHA,'actual proper controller/promotion chain')
    need(report['historical_registration_bindings']=={}and manifest['historical_registration_evidence']==selection['historical_registration_evidence']=={},'no invented/live registration prerequisites')
    required_pins=dict(selection['frozen_evidence']);required_pins.update(manifest['raw_and_owned_Lean_source_closure'])
    required_pins.update({SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA})
    need(all(report['frozen_source_bindings'].get(n)==v for n,v in required_pins.items()),'complete actual proper math/evidence freeze')
    verify(h,report['frozen_source_bindings'],names)
    snapshots=report['before_run_snapshots'];need(len(snapshots)==3,'all three before-run snapshots')
    for role,n in [('STAGE',STAGE),('SELECTION',SELECTION),('PROMOTION',PROMOTION)]:
        found=[p for p in snapshots if re.fullmatch(r'review/execution/P221_'+role+r'_v[0-9]{2,}_snapshot'+re.escape(Path(n).suffix),p)]
        need(len(found)==1,'exact before-run snapshot role');verify(h,{found[0]:snapshots[found[0]]},names)
        need(safe(h,found[0]).read_bytes()==safe(h,n).read_bytes(),'before-run source equality')
    wanted={r['owned_module']:r for r in manifest['files']};seen=set();artifacts=0
    for row in report['modules']:
        module=row['module'];need(module in wanted and module not in seen,'unique actual proper owner');seen.add(module);owner=wanted[module]
        need(row['source']==owner['target']and row['source_sha256']==owner['target_sha256'],'actual proper source owner')
        need(type(row['exit_code'])is int and row['exit_code']==0 and row['monitor_exception']is None,'actual proper child exit')
        for k,limit in [('maximum_descendant_compilers_observed',1),('maximum_repo_compilers_observed',2)]:need(type(row[k])is int and 0<=row[k]<=limit,'actual proper process limit')
        need(row['command']==['lake','build','+'+module]and typed_equal(row['environment_overrides'],{'LEAN_NUM_THREADS':'1'})and row['compiler_samples']and all(x['LEAN_NUM_THREADS']in{'1','process exited before environment sample'}for x in row['compiler_samples']),'proper actual single-thread compilation')
        verify(h,{row['snapshot']:row['snapshot_sha256'],row['log']:row['log_sha256']},names)
        need(safe(h,row['snapshot']).read_bytes()==safe(h,owner['target']).read_bytes(),'actual proper snapshot')
        observed=printed(h,row['log'],names)
        need(row['queried_roots']==owner['owned_queried_roots']and all(observed.get(n)==set(v)<=ALLOWED for n,v in row['queried_roots'].items()),'actual proper queried roots and axioms')
        stem=module.replace('.','/');expected={'lean/.lake/build/lib/lean/'+stem+x for x in ['.olean','.ilean','.trace']}|{'lean/.lake/build/ir/'+stem+x for x in ['.c','.setup.json']}
        need(set(row['lake_artifacts'])==expected and all(type(v)is str and re.fullmatch('[0-9a-f]{64}',v)for v in row['lake_artifacts'].values()),'five module-qualified documentary artifacts, no cache open');artifacts+=len(expected)
    need(seen==set(wanted)and artifacts==105,'whole proper21/135/105 coverage')
    need(all(report[k]is False for k in ['full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'no proper-to-global scope promotion')
    return True

def check(sources_only=False):
    need(type(sources_only)is bool,'literal source-only flag')
    base=bootstrap();result=base.check(False)
    need(result['status']=='PASS_OWNED_AVERAGED_ISLAND_SOURCES'and type(result['combined_modules'])is int and result['combined_modules']==115 and type(result['combined_roots'])is int and result['combined_roots']==661 and result['new_proper_verified']is True,'mandatory unchanged actual full P204 base115/661')
    h=base
    while not hasattr(h,'proper_sources'):h=h.bootstrap()
    names,base_complete=h.proper_sources(True);need(base_complete is True,'mandatory P119 actual proper base');names=set(names)
    names.update([BASE_HELPER,'scripts/primary_clifford/source_protocol.py'])
    verify(h,{SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA,BUNDLE:BUNDLE_SHA},names)
    s=read(h,SELECTION);m=read(h,PROMOTION);b=read(h,BUNDLE)
    need(s['status']=='FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED'and m['status']=='STAGED'and m['schema']=='p221-geometric-frontier-source-proof-ownership-v1','actual selection and promotion schemas')
    for d in [s,m]:
        need(type(d['module_count'])is int and d['module_count']==21 and type(d['curated_root_count'])is int and d['curated_root_count']==135,'literal typed21/135')
        need(d['own_import_module_map']==d['import_module_map']==OWN and d['foreign_import_module_map']=={}and d['accepted_old_raw_module_owner_map']=={},'exact21 owners without foreign raw aliases')
        need(d['namespace_map']==NAMESPACE and d['namespace_replacement_order']==list(NAMESPACE),'exact sole full namespace relocation')
        need(d['mathematical_body_changes']is False and d['existing_owned_files_modified']==[]and d['canonical_validator_requires_private_exports_or_sibling_paths']is False,'exact whole-body/no-private ownership')
        need(typed_equal(d['scope'],SCOPE),'complete recursively typed scientific scope')
        need(all(d[k]is False for k in ['proper_build_complete','full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'frozen selection is not a global completion record')
        need(d['historical_registration_evidence']=={}and d['historical_registration_current_path_not_required']is True,'no live Theory/archive required')
        need(d['configuration_author']=='native_selective'and d['P200_proof_controller_author']=='partial_cut_compiler'and d['P200_independent_reviewer']=='channel_toys'and d['root_role']=='target_route_scope_advice_and_acceptance'and d['base_review_P214_authored_by_configuration_author_reuse_disclosed']is True,'exact disclosed configuration/proof/reviewer/root roles')
    need(m['source_selection']==SELECTION and m['source_selection_sha256']==SELECTION_SHA and m['staging_script']==STAGE and m['staging_script_sha256']==STAGE_SHA and m['process_monitor']==MONITOR and m['process_monitor_sha256']==MONITOR_SHA,'exact actual staging chain')
    need(s['frozen_evidence']==m['frozen_evidence'],'same full evidence freeze');verify(h,s['frozen_evidence'],names)
    need(s['independent_reviews']==m['independent_reviews']==[RAW_REVIEW,BASE_REVIEW]and s['root_proof_reviews']==m['root_proof_reviews']==[ROOT_REVIEW]and s['required_reviews']==m['required_reviews']==[RAW_REVIEW,BASE_REVIEW,ROOT_REVIEW],'actual distinct review roles, corrected raw provenance')
    for item in [RAW_REVIEW,BASE_REVIEW,ROOT_REVIEW]:need(read(h,item['check'])['status']==item['expected_status'],'actual accepted review')
    prior=read(h,RAW_REVIEW['check']);provenance=prior['review_provenance']
    need(provenance['mathematical_proof_and_build_controller_author']=='/root/partial_cut_compiler'and provenance['independent_reviewer']=='/root/channel_toys'and provenance['source_science_checker_roots_logs_terminals_changed']is False,'P213 attribution-only correction retained')
    expected_base=read(h,'docs/sources/P204_AVERAGED_ISLAND_PROMOTION.json')['base_proper_packets']+[dict(promotion_manifest='docs/sources/P204_AVERAGED_ISLAND_PROMOTION.json',proper_build='review/execution/P204_OWNED_BUILD_CHECK.json',source_selection='docs/sources/P204_AVERAGED_ISLAND_SOURCE_SELECTION.json',module_count=3,curated_root_count=29,documentary_artifact_count=15)]
    need(s['base_proper_packets']==m['base_proper_packets']==expected_base and typed_equal(s['base_counts'],dict(modules=115,roots=661,documentary_artifacts=575))and typed_equal(m['base_counts'],s['base_counts'])and typed_equal(s['combined_after_proper_build'],dict(modules=136,roots=796,documentary_artifacts=680))and typed_equal(m['combined_after_proper_build'],s['combined_after_proper_build']),'actual full base and new cohort counts')
    old=s['prior_owned_math_source_sha256'];need(m['prior_owned_math_source_sha256']==old and len(old)==629,'all prior mathematical owners');verify(h,old,names)
    need(s['raw_scope']==m['raw_scope']==b['scope'],'original raw scope preserved separately')
    need(s['joint_replay']==m['joint_replay']==dict(**b['joint_check'],role='documentary135-root replay only; NOT owner22 or new roots'),'joint replay not new ownership')
    need(s['preserved_failures']==m['preserved_failures']==dict(actual_Lean_failures=b['preserved_Lean_failures'],actual_Lean_failure_count=19,metadata_inline_failure=b['review_harness_metadata_failure'],metadata_inline_source_snapshot_available=False),'honest19 Lean failures and unsnapshotted inline metadata failure')
    need(b['mathematical_proof_leaves']==21 and b['distinct_curated_roots']==135 and b['joint_check']['new_mathematical_roots']==0,'actual raw/joint curated counts')
    rows=m['files'];leaves=s['leaves'];need(len(rows)==len(leaves)==21 and [r['raw_module']for r in rows]==[r['raw_module']for r in leaves]==list(OWN),'exact selected topological owner order')
    roots={};raw_roots={};raw_receipts={};seen=set()
    for row,leaf in zip(rows,leaves):
        module=row['raw_module'];target='lean/'+OWN[module].replace('.','/')+'.lean'
        need(row['owned_module']==OWN[module]and row['target']==leaf['target']==target and row['target_sha256']==leaf['target_sha256']and row['mathematical_body_changes']is False,'literal owner target')
        need((row['source'],row['source_sha256'],row['source_receipt'],row['source_receipt_sha256'])==(leaf['source'],leaf['source_sha256'],leaf['receipt'],leaf['receipt_sha256']),'actual selected raw receipt')
        verify(h,{row['source']:row['source_sha256'],target:row['target_sha256'],leaf['receipt']:leaf['receipt_sha256']},names)
        text=safe(h,row['source']).read_text();need(safe(h,target).read_text()==whole_body(text),'complete import/namespace-only mathematical body')
        need(not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b',text,re.M),'no introduced holes/custom proof execution')
        r=read(h,leaf['receipt']);raw_receipt(h,r,row,leaf,names);raw_receipts[module]=r
        observed=printed(h,r['log'],names)
        need(row['raw_queried_roots']==leaf['queried_roots']==r['queried_roots']and set(observed)==set(r['expected_roots'])==set(r['queried_roots'])and all(observed[n]==set(v)<=ALLOWED for n,v in r['queried_roots'].items()),'actual full raw query/standard axiom coverage')
        need(row['raw_log_queried_roots']==leaf['log_queried_roots']and set(observed)==set(row['raw_log_queried_roots'])and all(observed[n]==set(v)for n,v in row['raw_log_queried_roots'].items()),'both original log arrays retained')
        moved={relocation(n):v for n,v in r['queried_roots'].items()};need(row['owned_queried_roots']==moved and not set(roots)&set(moved),'unique actual relocated roots');roots.update(moved);raw_roots.update(r['queried_roots'])
        q=re.findall(r'^#print axioms\s+(\S+)\s*$',safe(h,target).read_text(),re.M);resolved=[[n for n in moved if n==v or n.endswith('.'+v)]for v in q]
        need(all(len(x)==1 for x in resolved)and len(resolved)==len(moved)and{x[0]for x in resolved}==set(moved),'actual owned source queries')
        deps=[n for n in re.findall(r'^import\s+(\S+)\s*$',text,re.M)if n.startswith('P')]
        need(set(deps)<=seen and row['raw_dependencies']==leaf['raw_dependencies']==deps and row['owned_dependencies']==[OWN[n]for n in deps],'actual topological raw→owned imports');seen.add(module)
    need(len(roots)==135 and s['raw_checkpoint_queried_roots']==m['raw_checkpoint_queried_roots']==b['queried_roots']==raw_roots and s['raw_proof_review_queried_roots']==m['raw_proof_review_queried_roots']==prior['queried_roots']and set(raw_roots)==set(prior['queried_roots'])and all(set(v)==set(prior['queried_roots'][n])for n,v in raw_roots.items()),'all135 raw/review root arrays preserved')
    need(len(m['root_relocations'])==135 and {(r['raw'],r['owned'],r['raw_source'],r['owned_source'])for r in m['root_relocations']}=={(n,relocation(n),r['source'],r['target'])for r in rows for n in r['raw_queried_roots']},'all135 explicit relocation bindings')
    raw_graph=source_graph(h,[r['source']for r in rows],names);owned_graph=source_graph(h,[r['target']for r in rows],names)
    need(len(raw_graph)==len(owned_graph)==225 and len(set(raw_graph)|set(owned_graph))==246 and raw_graph==b['source_graph'],'actual raw/owned source cardinalities')
    for role,g in [('raw',raw_graph),('owned',owned_graph)]:
        need(s[role+'_Lean_source_graph']==m[role+'_Lean_source_graph']==g,'actual import adjacency graph')
        hashes={n:h.sha(safe(h,n))for n in g};need(s[role+'_Lean_source_closure']==m[role+'_Lean_source_closure']==hashes,'actual full source graph hashes')
    union=m['raw_Lean_source_closure']|m['owned_Lean_source_closure'];need(m['raw_and_owned_Lean_source_closure']==union,'actual union closure')
    need(not any(n.startswith('review/exploration/')for n in owned_graph),'no unowned raw source in proper closure')
    for role,count in [('raw_source_count',225),('owned_source_count',225),('raw_and_owned_union_source_count',246)]:need(type(s[role])is int and type(m[role])is int and s[role]==m[role]==count,'typed actual graph counts')
    for module,r in raw_receipts.items():
        graph=source_graph(h,[r['source']],names);need(set(graph)<=set(r['source_bindings']),'actual raw dependency freeze')
        depmodules={Path(n).stem for n in graph if n.startswith('review/exploration/')and n!=r['source']}
        need(set(depmodules)=={Path(n).stem for n in r['private_dependencies']},'exact historical export edge coverage')
        for n,v in r['private_dependencies'].items():
            dep=raw_receipts[Path(n).stem];need(dep['export']==n and dep['export_sha256']==v,'historical private edge identity, no open')
    complete=require_proper(h,s,m,names,required=not sources_only)
    return dict(status='PASS_OWNED_GEOMETRIC_FRONTIER_SOURCES',sources=len(names),new_modules=21,new_roots=135,new_documentary_artifacts=105,combined_modules=136 if complete else 115,combined_roots=796 if complete else 661,new_proper_verified=complete,scientific_reconstruction_performed=False,size5_members_evaluated=0,full_goal_complete=False)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--sources-only',action='store_true');args=parser.parse_args();print(json.dumps(check(args.sources_only),sort_keys=True))
