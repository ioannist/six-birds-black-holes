#!/usr/bin/env python3
"""Check original entropy-grid margins and their actual proper owners.

Default executes the unchanged full accepted P221 canonical base and requires
actual P119 proper=True. No stage/raw/review helper, compiler, producer,
private export, cache or held-out member is executed/opened by the new packet.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
BASE_HELPER='scripts/check_geometric_frontier_sources.py'
BASE_HELPER_SHA='cc43eba52ca8335a0c4e0934488e5e1cdb08e45b8706322825aed14d1e25acae'
SELECTION='docs/sources/P225_GRID_MARGINS_SOURCE_SELECTION.json'
SELECTION_SHA='0eb2b4cb16c2b8f45eb62a0f05053e34266854b138db70fc7560d267061df55a'
PROMOTION='docs/sources/P225_GRID_MARGINS_PROMOTION.json'
PROMOTION_SHA='4c8a49ea3bf6510166f31cc88db435b6729bd96bd72e03f8c853e0fbd7fcd313'
BUILD='review/execution/P225_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P225_STAGE.py'
STAGE_SHA='1a77cbb79fed290deca0a520bef918fb55cfef8fbb20720b7cfa73f14dd844f5'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
CHECKPOINT='review/exploration/P222_MARGIN_CHECKPOINT_v01.json'
CHECKPOINT_SHA='ee9e0dc1fe01d3810d4e35c9371c0e0e788bd679043fffbd2d1b8c900b90255c'
ALLOWED={'propext','Classical.choice','Quot.sound'}
FORBIDDEN=('review/execution/P161','review/execution/P162','review/execution/P170','review/P178','review/execution/P186','review/P188','review/execution/P217','review/P218','review/execution/P224','docs/sources/P224')
OWN={'P222_MARGIN_CONTROL': 'SixBirdsBH.Prediction.GridMargins.Control', 'P222_MARGIN_HAWK': 'SixBirdsBH.Prediction.GridMargins.Hawk', 'P222_MARGIN_LOSS': 'SixBirdsBH.Prediction.GridMargins.Loss', 'P222_MARGIN_OBSTRUCTION': 'SixBirdsBH.Prediction.GridMargins.Obstruction', 'P222_MARGIN_ORIGINAL': 'SixBirdsBH.Prediction.GridMargins.Original', 'P222_MARGIN_PREDICTIVE': 'SixBirdsBH.Prediction.GridMargins.Predictive', 'P222_MARGIN_RETURN': 'SixBirdsBH.Prediction.GridMargins.Return', 'P222_MARGIN_SCALAR': 'SixBirdsBH.Prediction.GridMargins.Scalar', 'P222_MARGIN_SOURCE': 'SixBirdsBH.Prediction.GridMargins.Source'}
ORDER=['P222_MARGIN_SOURCE', 'P222_MARGIN_SCALAR', 'P222_MARGIN_LOSS', 'P222_MARGIN_RETURN', 'P222_MARGIN_CONTROL', 'P222_MARGIN_OBSTRUCTION', 'P222_MARGIN_HAWK', 'P222_MARGIN_ORIGINAL', 'P222_MARGIN_PREDICTIVE']
NAMESPACE={'SixBirdsBH.Research.GridMargins': 'SixBirdsBH.Prediction.GridMargins'}
SCOPE={'KL_and_conditional_Shannon_units': 'nats', 'N0_terminal_r0_controls': True, 'actual_classical_last_emission_loss_log_M_over_eta': True, 'actual_integrality_readout_and_Hawking_commutation': True, 'actual_same_hidden_schedule_Bayes_rows': True, 'actual_uniform_physical_normalizer_suffix_catalogue_returns': True, 'actual_uniform_size_and_grid_loss_divergence': True, 'all_P6_or_A4_or_full_goal_complete': False, 'baseline_bounds_eta_over_two_when_M_ge_two': True, 'baseline_is_universal_conditional_KL_lower_bound': False, 'conditional_Shannon_subtraction_retained': True, 'entropy_Markov_or_multitime_kernel_claim': False, 'entropy_alphabet': 'Fin(r*N+1), full declared grid not reached image', 'entropy_units': 'original Renyi2 bits', 'fixed_S_intrinsic_zero_separate_from_hidden_S': True, 'formation_purified_q_m_plus_k_substitution': False, 'genuine_predictive_and_conditional_KL_finite_before_toReal': True, 'new_numerical_or_training_or_N5_evaluation': False, 'nonClifford_rounding_certificate': False, 'original_conditioned_classical_q0': True, 'original_conditioned_quantum_qm': True, 'physical_clock': 'EvaporationClock N, not r*N', 'physical_size': 'arbitrary finite N, separate N=0 control', 'positive_informative_gap_log_one_over_eta': True, 'quantum_N1_q_equals_N_matching_control': True, 'reciprocal_precision': 'r:Nat, r>0 for epsilon=1/r', 'smoothing': '0<eta<1, entropy only, terminal absorbing'}
RAW_KEYS={'expected_roots', 'source_bindings', 'bindings_stable', 'export_sha256', 'private_dependencies', 'queried_roots', 'export', 'snapshot_sha256', 'status', 'schema', 'scope', 'log', 'queried_root_count', 'source', 'log_sha256', 'elapsed_seconds', 'terminal_exit_code', 'snapshot', 'source_sha256', 'command'}
ROOT_REVIEW={'check': 'review/P222_ROOT_PROOF_REVIEW_CHECK_v01.json', 'expected_status': 'PASS_RAW_ORIGINAL_GRID_MARGIN_AND_OBSTRUCTION_REVIEW', 'review_kind': 'root_substantive_raw_review_with_route_advice_disclosed'}
ROOT_ACCEPT='review/P222_ROOT_RAW_ACCEPTANCE_v01.json'
LEGACY_NOTE='review/exploration/P222_BUILD_METADATA_NOTE_v01.md'
RAW_CONTROLLER='review/exploration/P222_MARGIN_BUILD.py'

SELECTION_KEYS={'raw_proof_review_queried_roots', 'historical_registration_current_path_not_required', 'leaves', 'foreign_import_module_map', 'live_Theory_or_global_execution_maps_as_mathematical_prerequisites', 'module_count', 'own_import_module_map', 'owned_source_count', 'prior_owned_math_source_sha256', 'status', 'raw_source_count', 'preserved_failures', 'raw_Lean_source_graph', 'mathematical_body_changes', 'historical_registration_evidence', 'canonical_validator_requires_private_exports_or_sibling_paths', 'configuration_author', 'full_checkpoint_complete', 'owned_Lean_source_graph', 'raw_checkpoint_queried_roots', 'namespace_map', 'accepted_old_raw_module_owner_map', 'namespace_replacement_order', 'independent_reviews', 'owned_Lean_source_closure', 'required_reviews', 'import_module_map', 'scope', 'raw_P222_proof_and_controller_author', 'base_proper_packets', 'proper_build_complete', 'curated_root_count', 'existing_owned_files_modified', 'P222_self_review_is_not_independent', 'root_role', 'frozen_evidence', 'schema', 'concurrent_P224_counted', 'combined_after_proper_build', 'original_rows_promoted', 'base_counts', 'full_goal_complete', 'root_proof_reviews', 'raw_and_owned_union_source_count', 'raw_Lean_source_closure'}
PROMOTION_KEYS={'raw_proof_review_queried_roots', 'historical_registration_current_path_not_required', 'source_selection', 'foreign_import_module_map', 'source_selection_sha256', 'staging_script', 'module_count', 'own_import_module_map', 'owned_source_count', 'prior_owned_math_source_sha256', 'status', 'process_monitor_sha256', 'raw_source_count', 'root_relocations', 'preserved_failures', 'files', 'raw_Lean_source_graph', 'mathematical_body_changes', 'historical_registration_evidence', 'canonical_validator_requires_private_exports_or_sibling_paths', 'configuration_author', 'full_checkpoint_complete', 'owned_Lean_source_graph', 'raw_checkpoint_queried_roots', 'namespace_map', 'accepted_old_raw_module_owner_map', 'namespace_replacement_order', 'independent_reviews', 'owned_Lean_source_closure', 'required_reviews', 'import_module_map', 'scope', 'raw_P222_proof_and_controller_author', 'base_proper_packets', 'proper_build_complete', 'curated_root_count', 'existing_owned_files_modified', 'P222_self_review_is_not_independent', 'root_role', 'frozen_evidence', 'schema', 'staging_script_sha256', 'concurrent_P224_counted', 'combined_after_proper_build', 'original_rows_promoted', 'base_counts', 'full_goal_complete', 'raw_and_owned_Lean_source_closure', 'root_proof_reviews', 'process_monitor', 'raw_and_owned_union_source_count', 'raw_Lean_source_closure'}
FILE_KEYS={'recorded_source_bindings', 'legacy_metadata_labels_note', 'raw_queried_roots', 'raw_log_queried_roots', 'receipt_kind', 'source_receipt', 'target_sha256', 'historical_raw_private_edges', 'owned_dependencies', 'raw_snapshot_sha256', 'source_receipt_sha256', 'mathematical_body_changes', 'source_sha256', 'source', 'raw_controller_source_sha256', 'raw_log_sha256', 'historical_raw_export_sha256', 'raw_log', 'owned_queried_roots', 'raw_snapshot', 'target', 'owned_module', 'raw_controller_source', 'raw_process_evidence', 'raw_module', 'raw_dependencies'}
LEAF_KEYS={'receipt_kind', 'target_sha256', 'historical_raw_private_edges', 'queried_roots', 'receipt', 'source_sha256', 'version', 'source', 'log_queried_roots', 'historical_raw_export_sha256', 'observed_outer_terminal', 'receipt_sha256', 'target', 'owned_module', 'raw_process_evidence', 'raw_module', 'raw_dependencies'}

def need(v,message):
    if not v:raise ValueError(message)

def bootstrap():
    path=ROOT/BASE_HELPER
    need(path.resolve()==path and hashlib.sha256(path.read_bytes()).hexdigest()==BASE_HELPER_SHA,'frozen full accepted P221 canonical base')
    spec=importlib.util.spec_from_file_location('geometric_frontier_full_base',path)
    h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h);return h

def local_name(n):
    need(type(n)is str and n and not Path(n).is_absolute()and str(Path(n))==n and'..'not in Path(n).parts and'.lake'not in Path(n).parts,'repository-relative authority')
    need(n not in {'lean/SixBirdsBH/Theory.lean','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}and not n.startswith(FORBIDDEN),'no live registration/execution authority')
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


def require_proper(h,selection,manifest,names,required=True):
    """Data-only new proper check; never opens any raw or owned cache artifact."""
    need(type(required)is bool,'literal proper requirement')
    if not (ROOT/BUILD).is_file():
        need(not required,'P225 actual proper report is still pending');return False
    report=read(h,BUILD);names.add(BUILD)
    need(report['schema']=='p225-proper-original-grid-margins-source-build-v1'and report['status']=='PASS'and report['exception']is None and report['source_edits_during_build']is False,'actual whole proper successful terminal and stability')
    need(type(report['module_count'])is int and report['module_count']==9 and type(report['queried_root_count'])is int and report['queried_root_count']==61 and len(report['modules'])==9,'typed actual proper9/61')
    need(report['promotion_manifest']==PROMOTION and report['promotion_manifest_sha256']==h.sha(safe(h,PROMOTION))and report['staging_script_sha256']==STAGE_SHA,'actual proper controller/promotion chain')
    need(report['historical_registration_bindings']=={}and manifest['historical_registration_evidence']==selection['historical_registration_evidence']=={},'no invented/live registration prerequisites')
    required_pins=dict(selection['frozen_evidence']);required_pins.update(manifest['raw_and_owned_Lean_source_closure'])
    required_pins.update({SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA})
    need(all(report['frozen_source_bindings'].get(n)==v for n,v in required_pins.items()),'complete actual proper math/evidence freeze')
    verify(h,report['frozen_source_bindings'],names)
    snapshots=report['before_run_snapshots'];need(len(snapshots)==3,'all three before-run snapshots')
    for role,n in [('STAGE',STAGE),('SELECTION',SELECTION),('PROMOTION',PROMOTION)]:
        found=[p for p in snapshots if re.fullmatch(r'review/execution/P225_'+role+r'_v[0-9]{2,}_snapshot'+re.escape(Path(n).suffix),p)]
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
    need(seen==set(wanted)and artifacts==45,'whole proper9/61/45 coverage')
    need(all(report[k]is False for k in ['full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'no proper-to-global scope promotion')
    return True


def raw_receipt(h,r,row,leaf,names):
    need(type(r)is dict and set(r)==RAW_KEYS and len(RAW_KEYS)==20,'literal unmonitored20-key raw protocol, no invented snapshot/process fields')
    need(r['schema']=='p222-original-recovery-failure-focused-check-v1','preserved historical raw schema label')
    need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual raw stable terminal0')
    module=row['raw_module'];version=leaf['version'];source='review/exploration/'+module+'.lean';snapshot='review/exploration/'+module+'_'+version+'.lean'
    need(r['source']==source==row['source']and r['snapshot']==snapshot==row['raw_snapshot'],'literal successful source and snapshot')
    need(type(r['source_sha256'])is str and r['source_sha256']==r['snapshot_sha256']==row['source_sha256']==r['source_bindings'][source],'actual scalar source hash')
    need(row['receipt_kind']==leaf['receipt_kind']=='P222_UNMONITORED_20KEY_LITERAL_SOURCE_LOG_QUERY_EXIT','honest actual receipt kind')
    need(r['command']==['lake','env','bash','-c','export LEAN_NUM_THREADS=1; export LEAN_PATH="/tmp/P222_MARGIN_exports:$LEAN_PATH"; exec lean -j1 -R ../review/exploration "$1" -o "$2"','p222-check','../review/exploration/'+module+'.lean','/tmp/P222_MARGIN_exports/'+module+'.olean'],'literal single-thread author command')
    need(type(r['elapsed_seconds'])in{int,float}and r['elapsed_seconds']>=0,'recorded actual timing')
    process=dict(command=r['command'],terminal_exit_code=0,elapsed_seconds=r['elapsed_seconds'],bindings_stable=True,continuous_process_count_observer=False,controller_snapshot_available=False)
    need(typed_equal(row['raw_process_evidence'],process)and typed_equal(leaf['raw_process_evidence'],process),'actual unmonitored roles, not invented None/maxima/snapshots')
    need(row['raw_controller_source']==RAW_CONTROLLER and row['raw_controller_source_sha256']==r['source_bindings'][RAW_CONTROLLER],'actual controller bytes')
    need(row['legacy_metadata_labels_note']==LEGACY_NOTE and row['recorded_source_bindings']==r['source_bindings'],'legacy free-text metadata disclosure and full original bindings')
    need(r['scope']=='Actual finite regularized island KL route; source/clock returns remain unpaid until their own focused receipts; no exact island or zero intrinsic deficit claim.','unchanged historical free-text label, not reinterpreted as P222 theorem scope')
    need(row['raw_log']==r['log']and row['raw_log_sha256']==r['log_sha256']and row['raw_snapshot_sha256']==r['snapshot_sha256'],'literal raw evidence roles')
    verify(h,r['source_bindings'],names);verify(h,{snapshot:r['snapshot_sha256'],r['log']:r['log_sha256']},names)
    need(safe(h,snapshot).read_bytes()==safe(h,source).read_bytes(),'immutable passing source snapshot')
    need(type(r['queried_root_count'])is int and r['queried_root_count']==len(r['queried_roots']),'actual typed root count')
    need(r['export']=='/tmp/P222_MARGIN_exports/'+module+'.olean'and type(r['export_sha256'])is str and re.fullmatch('[0-9a-f]{64}',r['export_sha256'])and row['historical_raw_export_sha256']==leaf['historical_raw_export_sha256']==r['export_sha256'],'historical export identity, never opened')
    need(row['historical_raw_private_edges']==leaf['historical_raw_private_edges']==r['private_dependencies'],'actual historical edge metadata')
    return r['source_bindings']

def check(sources_only=False):
    need(type(sources_only)is bool,'literal source-only flag')
    base=bootstrap();result=base.check(False)
    need(result['status']=='PASS_OWNED_GEOMETRIC_FRONTIER_SOURCES'and type(result['combined_modules'])is int and result['combined_modules']==136 and type(result['combined_roots'])is int and result['combined_roots']==796 and result['new_proper_verified']is True,'mandatory unchanged FULL P221 proper base136/796')
    h=base
    while not hasattr(h,'proper_sources'):h=h.bootstrap()
    names,complete_base=h.proper_sources(True);need(complete_base is True,'P119 actual proper=True required');names=set(names)
    names.update([BASE_HELPER,'scripts/primary_clifford/source_protocol.py'])
    verify(h,{SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA,CHECKPOINT:CHECKPOINT_SHA},names)
    s=read(h,SELECTION);m=read(h,PROMOTION);b=read(h,CHECKPOINT)
    need(type(s)is dict and set(s)==SELECTION_KEYS and type(m)is dict and set(m)==PROMOTION_KEYS,'closed actual selection/promotion schemas, no unsupported claims')
    need(s['status']=='FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED'and m['status']=='STAGED'and m['schema']=='p225-original-grid-margins-source-proof-ownership-v1','actual selection and promotion schemas')
    for d in [s,m]:
        need(type(d['module_count'])is int and d['module_count']==9 and type(d['curated_root_count'])is int and d['curated_root_count']==61,'literal typed9/61')
        need(d['own_import_module_map']==d['import_module_map']==OWN and d['foreign_import_module_map']=={}and d['accepted_old_raw_module_owner_map']=={},'only nine own modules, no foreign or competing owner')
        need(d['namespace_map']==NAMESPACE and d['namespace_replacement_order']==list(NAMESPACE),'full namespace-only relocation')
        need(d['mathematical_body_changes']is False and d['existing_owned_files_modified']==[]and d['canonical_validator_requires_private_exports_or_sibling_paths']is False,'no body changes or private execution prerequisite')
        need(len(SCOPE)==27 and typed_equal(d['scope'],SCOPE),'complete recursively typed27-field mathematical scope, no additions or substitutions')
        need(all(d[k]is False for k in ['proper_build_complete','full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'frozen configuration cannot assert later global completion')
        need(d['historical_registration_evidence']=={}and d['historical_registration_current_path_not_required']is True,'no live Theory or invented archive')
        need(d['configuration_author']==d['raw_P222_proof_and_controller_author']=='channel_toys'and d['root_role']=='target_route_scope_advice_and_raw_acceptance'and d['P222_self_review_is_not_independent']is True,'exact disclosed proof/config/root authorship')
        need(d['concurrent_P224_counted']is False,'separate branch, no concurrent P224 double count')
    need(s['live_Theory_or_global_execution_maps_as_mathematical_prerequisites']is False,'mutable registration excluded')
    need(m['source_selection']==SELECTION and m['source_selection_sha256']==SELECTION_SHA and m['staging_script']==STAGE and m['staging_script_sha256']==STAGE_SHA and m['process_monitor']==MONITOR and m['process_monitor_sha256']==MONITOR_SHA,'exact staging chain')
    need(s['frozen_evidence']==m['frozen_evidence'],'full shared evidence freeze');verify(h,s['frozen_evidence'],names)
    need(s['independent_reviews']==m['independent_reviews']==[]and s['root_proof_reviews']==m['root_proof_reviews']==[ROOT_REVIEW]and s['required_reviews']==m['required_reviews']==[ROOT_REVIEW],'root review with route advice, no invented independent raw review')
    prior=read(h,ROOT_REVIEW['check']);need(prior['status']==ROOT_REVIEW['expected_status']and type(prior['curated_roots'])is int and prior['curated_roots']==61 and prior['standard_axioms_only']is True and prior['root_route_and_scope_advice_disclosed']is True,'actual root review61count, not a fabricated published root map')
    need('queried_roots'not in prior and prior['continuous_compiler_process_count_measurement_claimed']is False,'actual count-only review shape and unmonitored history')
    verify(h,prior['source_sha256'],names)
    accept=read(h,ROOT_ACCEPT);need(accept['status']=='PASS_RAW_ORIGINAL_GRID_MARGIN_AND_OBSTRUCTION'and accept['check']==ROOT_REVIEW['check']and accept['check_sha256']==h.sha(safe(h,ROOT_REVIEW['check']))and accept['mathematical_leaves']==9 and accept['distinct_curated_roots']==61,'root raw acceptance')
    verify(h,{accept['review']:accept['review_sha256'],accept['review_checker']:accept['review_checker_sha256']},names)
    need(b['status']=='PASS_RAW_PROOF_EVIDENCE_REPLAY'and b['selected_leaf_count']==9 and b['queried_root_count']==61,'actual nine-leaf checkpoint')
    need(s['raw_checkpoint_queried_roots']==m['raw_checkpoint_queried_roots']==b['queried_roots']==s['raw_proof_review_queried_roots']==m['raw_proof_review_queried_roots'],'checkpoint-derived axis arrays under count-only root acceptance')
    expected_base=read(h,'docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json')['base_proper_packets']+[dict(promotion_manifest='docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json',proper_build='review/execution/P221_OWNED_BUILD_CHECK.json',source_selection='docs/sources/P221_GEOMETRIC_FRONTIER_SOURCE_SELECTION.json',module_count=21,curated_root_count=135,documentary_artifact_count=105)]
    need(s['base_proper_packets']==m['base_proper_packets']==expected_base and typed_equal(s['base_counts'],dict(modules=136,roots=796,documentary_artifacts=680))and typed_equal(m['base_counts'],s['base_counts'])and typed_equal(s['combined_after_proper_build'],dict(modules=145,roots=857,documentary_artifacts=725))and typed_equal(m['combined_after_proper_build'],s['combined_after_proper_build']),'acceptedP221 base plus new9/61/45 only')
    old=s['prior_owned_math_source_sha256'];need(m['prior_owned_math_source_sha256']==old and len(old)==650,'all650 prior mathematical owners');verify(h,old,names)
    expected_failures=dict(actual_Lean_failures=b['failed_attempts'],actual_Lean_failure_count=7,metadata_label_note=LEGACY_NOTE,unavailable_controller_snapshots_not_invented=True)
    need(s['preserved_failures']==m['preserved_failures']==expected_failures and b['failure_count']==7,'all seven raw Lean failures and honest missing monitor roles preserved')
    for fail in b['failed_attempts']:
        r=read(h,fail['receipt']);need(r['status']=='FAIL'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==1,'actual failed attempt, not proof acceptance');verify(h,{r['snapshot']:r['snapshot_sha256'],r['log']:r['log_sha256']},names)
    rows=m['files'];leaves=s['leaves'];need(len(rows)==len(leaves)==9 and [x['raw_module']for x in rows]==[x['raw_module']for x in leaves]==ORDER,'exact selected topological owner order')
    roots={};rawroots={};receipts={};seen=set()
    for row,leaf in zip(rows,leaves):
        need(type(row)is dict and set(row)==FILE_KEYS and type(leaf)is dict and set(leaf)==LEAF_KEYS,'closed actual file/selection-leaf schemas, no invented snapshot or monitor field')
        module=row['raw_module'];target='lean/'+OWN[module].replace('.','/')+'.lean'
        need(row['owned_module']==OWN[module]and row['target']==leaf['target']==target and row['target_sha256']==leaf['target_sha256']and row['mathematical_body_changes']is False,'literal mathematical owner target')
        need((row['source'],row['source_sha256'],row['source_receipt'],row['source_receipt_sha256'])==(leaf['source'],leaf['source_sha256'],leaf['receipt'],leaf['receipt_sha256']),'actual selected raw source and receipt')
        verify(h,{row['source']:row['source_sha256'],target:row['target_sha256'],leaf['receipt']:leaf['receipt_sha256']},names)
        text=safe(h,row['source']).read_text();need(safe(h,target).read_text()==whole_body(text),'entire mathematical body is import/namespace-only translation')
        need(not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b',text,re.M),'no holes or custom proof execution')
        r=read(h,leaf['receipt']);raw_receipt(h,r,row,leaf,names);receipts[module]=r
        observed=printed(h,r['log'],names)
        need(row['raw_queried_roots']==leaf['queried_roots']==r['queried_roots']and set(observed)==set(r['expected_roots'])==set(r['queried_roots'])and all(observed[n]==set(v)<=ALLOWED for n,v in r['queried_roots'].items()),'actual raw root queries and standard axioms')
        need(row['raw_log_queried_roots']==leaf['log_queried_roots']==r['queried_roots'],'both original log axis arrays retained')
        moved={relocation(n):v for n,v in r['queried_roots'].items()};need(row['owned_queried_roots']==moved and not set(roots)&set(moved),'unique explicit relocated roots');roots.update(moved);rawroots.update(r['queried_roots'])
        qs=re.findall(r'^#print axioms\s+(\S+)\s*$',safe(h,target).read_text(),re.M);resolved=[[n for n in moved if n==q or n.endswith('.'+q)]for q in qs]
        need(len(resolved)==len(moved)and all(len(x)==1 for x in resolved)and{x[0]for x in resolved}==set(moved),'owned source query coverage')
        deps=[n for n in re.findall(r'^import\s+(\S+)\s*$',text,re.M)if n.startswith('P')]
        need(set(deps)<=seen and row['raw_dependencies']==leaf['raw_dependencies']==deps and row['owned_dependencies']==[OWN[n]for n in deps],'actual source topological imports');seen.add(module)
    need(len(roots)==61 and rawroots==b['queried_roots'],'all61 actual source/query/receipt axes')
    need(len(m['root_relocations'])==61 and {(r['raw'],r['owned'],r['raw_source'],r['owned_source'])for r in m['root_relocations']}=={(n,relocation(n),r['source'],r['target'])for r in rows for n in r['raw_queried_roots']},'61 complete explicit relocation rows')
    rawgraph=source_graph(h,[r['source']for r in rows],names);ownedgraph=source_graph(h,[r['target']for r in rows],names)
    need(len(rawgraph)==len(ownedgraph)==248 and len(set(rawgraph)|set(ownedgraph))==257,'actual248/248/257 dependency closure')
    for role,g in [('raw',rawgraph),('owned',ownedgraph)]:
        need(s[role+'_Lean_source_graph']==m[role+'_Lean_source_graph']==g,'actual import adjacency')
        hashes={n:h.sha(safe(h,n))for n in g};need(s[role+'_Lean_source_closure']==m[role+'_Lean_source_closure']==hashes,'actual source graph hashes')
    need(m['raw_and_owned_Lean_source_closure']==m['raw_Lean_source_closure']|m['owned_Lean_source_closure'],'actual union source map')
    need(not any(n.startswith('review/exploration/')for n in ownedgraph),'no raw import in owned closure')
    for role,count in [('raw_source_count',248),('owned_source_count',248),('raw_and_owned_union_source_count',257)]:need(type(s[role])is int and type(m[role])is int and s[role]==m[role]==count,'typed actual source counts')
    for module,r in receipts.items():
        graph=source_graph(h,[r['source']],names);need(set(graph)<=set(r['source_bindings']),'full raw mathematical freeze')
        deps={Path(n).stem for n in graph if n.startswith('review/exploration/')and n!=r['source']}
        need(deps=={Path(n).stem for n in r['private_dependencies']},'actual historical private edge coverage')
        for n,v in r['private_dependencies'].items():need(receipts[Path(n).stem]['export']==n and receipts[Path(n).stem]['export_sha256']==v,'historical edge identity, never opened')
    complete=require_proper(h,s,m,names,required=not sources_only)
    return dict(status='PASS_OWNED_GRID_MARGIN_SOURCES',sources=len(names),new_modules=9,new_roots=61,new_documentary_artifacts=45,combined_modules=145 if complete else 136,combined_roots=857 if complete else 796,new_proper_verified=complete,concurrent_P224_counted=False,scientific_reconstruction_performed=False,new_training_N5_or_forecast_evaluation=False,full_goal_complete=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--sources-only',action='store_true');a=p.parse_args();print(json.dumps(check(a.sources_only),sort_keys=True))
