#!/usr/bin/env python3
"""Validate actual original entropy ambiguity sources and their nine proper owners.

Mandatory unchanged full P221 base, repository-only evidence, no author helper,
Lean, numerical factory, private export or cache reads. Preserves P202/P216's
different actual monitored protocols and the corrected component authorship.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
BASE_HELPER='scripts/check_geometric_frontier_sources.py'
BASE_HELPER_SHA='cc43eba52ca8335a0c4e0934488e5e1cdb08e45b8706322825aed14d1e25acae'
SELECTION='docs/sources/P224_ENTROPY_AMBIGUITY_SOURCE_SELECTION.json'
SELECTION_SHA='8c8120efb10774913414cce5342be7c8771ec34b350124a5711f4c0c788061a5'
PROMOTION='docs/sources/P224_ENTROPY_AMBIGUITY_PROMOTION.json'
PROMOTION_SHA='89b57e564507a3c6f06a8a8009f03a43f4e40661dad705e80c7461d7b75512a0'
BUILD='review/execution/P224_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P224_STAGE.py'
STAGE_SHA='8d405cc0744e9ea112f3496a1acf04ec2b74705e58d514e3e51ed585af9d568d'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
BUNDLE='review/exploration/P216_ORIGINAL_ENTROPY_AMBIGUITY_KERNEL_BUNDLE_v01.json'
BUNDLE_SHA='367b738e55ac9d895fa5c14fb18119ed2522168744b8783fdcf87965fb2e6d61'
ALLOWED={'Quot.sound', 'Classical.choice', 'propext'}
FORBIDDEN=('review/execution/P161', 'review/execution/P162', 'review/execution/P170', 'review/P178', 'review/execution/P186', 'review/P188', 'review/execution/P217', 'review/P218')
OWN={'P202_ENTROPY_AMBIGUITY_LAWS': 'SixBirdsBH.Prediction.EntropyAmbiguity.Law', 'P216_AMBIGUITY_BELL_CUT': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.BellCut', 'P216_AMBIGUITY_CUT': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Cut', 'P216_AMBIGUITY_LAW_RETURN': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Return', 'P216_AMBIGUITY_MASK': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Mask', 'P216_AMBIGUITY_ORIGINAL_CUT': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.OriginalCut', 'P216_AMBIGUITY_PATHS': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Paths', 'P216_AMBIGUITY_SWAP': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Swap', 'P216_AMBIGUITY_WORDS': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source.Words'}
ORDER=['P202_ENTROPY_AMBIGUITY_LAWS', 'P216_AMBIGUITY_BELL_CUT', 'P216_AMBIGUITY_CUT', 'P216_AMBIGUITY_WORDS', 'P216_AMBIGUITY_ORIGINAL_CUT', 'P216_AMBIGUITY_MASK', 'P216_AMBIGUITY_SWAP', 'P216_AMBIGUITY_PATHS', 'P216_AMBIGUITY_LAW_RETURN']
FOREIGN={'P200_GEOMETRIC_PAIR': 'SixBirdsBH.Evaporation.GeometricFrontier.Pair', 'P200_GEOMETRIC_RETURN4': 'SixBirdsBH.Evaporation.GeometricFrontier.Return4'}
OLD={'P200_GEOMETRIC_BLANK4': 'SixBirdsBH.Evaporation.GeometricFrontier.Blank4', 'P200_GEOMETRIC_BLANK5': 'SixBirdsBH.Evaporation.GeometricFrontier.Blank5', 'P200_GEOMETRIC_COMPARISON5': 'SixBirdsBH.Evaporation.GeometricFrontier.Comparison5', 'P200_GEOMETRIC_CONTRACTION4': 'SixBirdsBH.Evaporation.GeometricFrontier.Contraction4', 'P200_GEOMETRIC_CONTRACTION5': 'SixBirdsBH.Evaporation.GeometricFrontier.Contraction5', 'P200_GEOMETRIC_DENSITY4': 'SixBirdsBH.Evaporation.GeometricFrontier.Density4', 'P200_GEOMETRIC_DENSITY5': 'SixBirdsBH.Evaporation.GeometricFrontier.Density5', 'P200_GEOMETRIC_FAMILIES5': 'SixBirdsBH.Evaporation.GeometricFrontier.Families5', 'P200_GEOMETRIC_FAMILY_SOURCE5': 'SixBirdsBH.Evaporation.GeometricFrontier.FamilySource5', 'P200_GEOMETRIC_KERNEL4': 'SixBirdsBH.Evaporation.GeometricFrontier.Kernel4', 'P200_GEOMETRIC_KERNEL5': 'SixBirdsBH.Evaporation.GeometricFrontier.Kernel5', 'P200_GEOMETRIC_NUMERIC': 'SixBirdsBH.Evaporation.GeometricFrontier.Numeric', 'P200_GEOMETRIC_ORIGINAL4': 'SixBirdsBH.Evaporation.GeometricFrontier.Original4', 'P200_GEOMETRIC_ORIGINAL5': 'SixBirdsBH.Evaporation.GeometricFrontier.Original5', 'P200_GEOMETRIC_PAIR': 'SixBirdsBH.Evaporation.GeometricFrontier.Pair', 'P200_GEOMETRIC_RELABEL': 'SixBirdsBH.Evaporation.GeometricFrontier.Relabel', 'P200_GEOMETRIC_RETURN4': 'SixBirdsBH.Evaporation.GeometricFrontier.Return4', 'P200_GEOMETRIC_RETURN5': 'SixBirdsBH.Evaporation.GeometricFrontier.Return5', 'P200_GEOMETRIC_SCHEDULE4': 'SixBirdsBH.Evaporation.GeometricFrontier.Schedule4', 'P200_GEOMETRIC_SCHEDULE5': 'SixBirdsBH.Evaporation.GeometricFrontier.Schedule5', 'P200_GEOMETRIC_VERTEX': 'SixBirdsBH.Evaporation.GeometricFrontier.Vertex'}
NAMESPACE={'SixBirdsBH.Research.EntropyAmbiguity': 'SixBirdsBH.Prediction.EntropyAmbiguity', 'SixBirdsBH.Research.GeometricFrontier': 'SixBirdsBH.Evaporation.GeometricFrontier', 'SixBirdsBH.Research.OriginalEntropyAmbiguity': 'SixBirdsBH.Prediction.EntropyAmbiguity.Source'}
NS_ORDER=['SixBirdsBH.Research.OriginalEntropyAmbiguity', 'SixBirdsBH.Research.EntropyAmbiguity', 'SixBirdsBH.Research.GeometricFrontier']
RAW_P202_KEYS={'full_goal_complete', 'controller_source', 'monitor_errors', 'maximum_descendant_compilers_observed', 'command', 'status', 'original_source_Lean_entropy_evaluation_proved', 'queried_root_count', 'export', 'private_dependencies', 'environment_overrides', 'source_sha256', 'queried_roots', 'log', 'terminal_exit_code', 'source', 'export_sha256', 'bindings_stable', 'source_bindings', 'controller_snapshot_sha256', 'compiler_samples', 'snapshot', 'schema', 'snapshot_sha256', 'maximum_repo_compilers_observed', 'full_P6_TWO_TIME_complete', 'controller_snapshot', 'expected_roots', 'elapsed_seconds', 'log_sha256'}
RAW_P216_KEYS={'full_goal_complete', 'controller_source', 'monitor_errors', 'maximum_descendant_compilers_observed', 'command', 'status', 'queried_root_count', 'export', 'private_dependencies', 'environment_overrides', 'source_sha256', 'actual_Lean_source_graph', 'queried_roots', 'log', 'size5_members_evaluated', 'terminal_exit_code', 'source', 'export_sha256', 'bindings_stable', 'source_bindings', 'controller_snapshot_sha256', 'compiler_samples', 'schema', 'snapshot', 'snapshot_sha256', 'maximum_repo_compilers_observed', 'original_source_entropy_and_law_return_complete', 'actual_raw_dependency_modules', 'controller_snapshot', 'expected_roots', 'elapsed_seconds', 'log_sha256'}
SCOPE={'physical_size': 4, 'diary_qubits': 1, 'formation_qubits': 1, 'diary_label': 0, 'formation_label': 0, 'source_variant': 'original conditioned classical 00', 'quantum_diary': False, 'formation_purified': False, 'environment_wire_cardinality': 0, 'entropy_reference_q': 0, 'actual_original_zero_blanks': True, 'actual_legal_geometric_root_then_left_chronology': True, 'actual_literal_Bell_and_three_CX_swap': True, 'all_Nat_named_original_entropy_paths_terminal_absorbing': True, 'paths_derived_not_supplied_as_premises': True, 'actual_sourceIndex_in_EntropyGrid4': True, 'Bool_to_grid01_injective': True, 'same_fair_schedule_bit_sampled_once_all_five_clocks': True, 'all_five_one_time_entropy_laws_equal': True, 'both_supported_grid01_rows_mass_half': True, 'supported_Bayes_row_TV_one': True, 'actual_joint_TV_one': True, 'no_entire_marginal_profile_row_reconstructor_for_both_experiments': True, 'unsupported_grid234_rows_not_charged': True, 'finite_law_resampling_and_deterministic_controls': True, 'resampling_substituted_for_retained_source': False, 'equal_density_laws_claim': False, 'single_process_nonMarkov_claim': False, 'deterministic_Page_curve_refutation': False, 'all_size_uniform_ensemble_or_gravity_claim': False, 'native_decide_numeric_axiom_or_supplied_state_entropy_field': False, 'new_numeric_or_N5_member_evaluation': False, 'full_P6_row_or_goal_complete': False}
AUTHORSHIP={'P200': {'proof_author': 'partial_cut_compiler', 'controller_author': 'partial_cut_compiler'}, 'P202': {'construction_and_numerical_producer_author': 'root', 'proof_author': 'root', 'controller_author': 'root', 'focused_proof_operator': 'root'}, 'P216': {'proof_author': 'partial_cut_compiler', 'controller_author': 'partial_cut_compiler'}}
ROOT_ROLE='P202_construction_numerical_producer_finite_law_Lean_controller_author_and_focused_operator; P200_P216_target_route_scope_advice; acceptance_staging_compiler_authority'
REVIEWS=[{'check': 'review/P210_ENTROPY_AMBIGUITY_REVIEW_CHECK.json', 'expected_status': 'PASS_INDEPENDENT_PUBLIC_GEOMETRIC_SOURCE_AND_FINITE_LAW_REVIEW', 'review_kind': 'independent_existing_P202_finite_law_and_prior_numerical_review_count_only'}, {'check': 'review/P220_ORIGINAL_ENTROPY_AMBIGUITY_PROOF_REVIEW_CHECK.json', 'expected_status': 'PASS_RAW_ORIGINAL_ENTROPY_AMBIGUITY_PROOF_REVIEW', 'review_kind': 'existing_independent_P216_raw_review_reused_by_configuration_author'}, {'check': 'review/P210_ROOT_ACCEPTANCE_v01.json', 'expected_status': 'PASS_PUBLIC_NUMERICAL_SOURCE_AND_FINITE_LAW_SCOPE', 'review_kind': 'root_P202_existing_scoped_acceptance'}, {'check': 'review/P220_ROOT_RAW_ACCEPTANCE_v01.json', 'expected_status': 'PASS_RAW_ORIGINAL_SOURCE_AND_LAW_RETURN', 'review_kind': 'root_P216_raw_source_return_acceptance'}, {'check': 'review/execution/P221_ROOT_COMPONENT_ACCEPTANCE_v02.json', 'expected_status': 'PASS_REVIEWED_PROPER_COMPONENT_AND_CANONICAL_CONTROLS', 'review_kind': 'root_accepted_P221_proper_base_with_disclosed_author_controls'}]
CORRECTION={'archive_index': 'review/execution/P224_CONFIG_V01_ARCHIVE_INDEX.json', 'kind': 'component_authorship_only', 'note': 'review/execution/P224_PROVENANCE_CORRECTION_v02.md', 'v01_readiness_current_acceptance': False}
IMPORTS=FOREIGN|OWN
PROCESS_KEYS=['monitor_errors','maximum_descendant_compilers_observed','maximum_repo_compilers_observed','compiler_samples','environment_overrides']

def need(v,message):
    if not v:raise ValueError(message)

def bootstrap():
    path=ROOT/BASE_HELPER
    need(path.resolve()==path and hashlib.sha256(path.read_bytes()).hexdigest()==BASE_HELPER_SHA,'frozen full P221 canonical base')
    spec=importlib.util.spec_from_file_location('entropy_ambiguity_full_base',path)
    h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h);return h

def local_name(n):
    need(type(n)is str and n and not Path(n).is_absolute()and str(Path(n))==n and'..'not in Path(n).parts and'.lake'not in Path(n).parts,'repository-relative authority')
    need(n not in {'lean/SixBirdsBH/Theory.lean','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}and not n.startswith(FORBIDDEN)and '/P225'not in n,'no live registration/management/concurrent-branch authority')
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
    for before in NS_ORDER:text=text.replace(before,NAMESPACE[before])
    return text

def whole_body(text):
    return '\n'.join('import '+IMPORTS.get(line[7:],line[7:])if line.startswith('import ')else relocation(line)for line in text.splitlines())+'\n'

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
        need(not required,'P224 actual proper report is still pending');return False
    report=read(h,BUILD);names.add(BUILD)
    need(report['schema']=='p224-proper-entropy-ambiguity-source-build-v1'and report['status']=='PASS'and report['exception']is None and report['source_edits_during_build']is False,'actual whole proper successful terminal and stability')
    need(type(report['module_count'])is int and report['module_count']==9 and type(report['queried_root_count'])is int and report['queried_root_count']==62 and len(report['modules'])==9,'typed actual proper9/62')
    need(report['promotion_manifest']==PROMOTION and report['promotion_manifest_sha256']==h.sha(safe(h,PROMOTION))and report['staging_script_sha256']==STAGE_SHA,'actual proper controller/promotion chain')
    need(report['historical_registration_bindings']=={}and manifest['historical_registration_evidence']==selection['historical_registration_evidence']=={},'no invented/live registration prerequisites')
    required_pins=dict(selection['frozen_evidence']);required_pins.update(manifest['raw_and_owned_Lean_source_closure'])
    required_pins.update({SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA})
    need(all(report['frozen_source_bindings'].get(n)==v for n,v in required_pins.items()),'complete actual proper math/evidence freeze')
    verify(h,report['frozen_source_bindings'],names)
    snapshots=report['before_run_snapshots'];need(len(snapshots)==3,'all three before-run snapshots')
    for role,n in [('STAGE',STAGE),('SELECTION',SELECTION),('PROMOTION',PROMOTION)]:
        found=[p for p in snapshots if re.fullmatch(r'review/execution/P224_'+role+r'_v[0-9]{2,}_snapshot'+re.escape(Path(n).suffix),p)]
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
    need(seen==set(wanted)and artifacts==45,'whole proper9/62/45 coverage')
    need(all(report[k]is False for k in ['full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'no proper-to-global scope promotion')
    return True

def raw_receipt(h,r,row,leaf,names):
    module=row['raw_module'];version=leaf['version'];islaw=module==ORDER[0]
    keys=RAW_P202_KEYS if islaw else RAW_P216_KEYS
    need(type(r)is dict and set(r)==keys and len(keys)==(30 if islaw else 32),'literal actual P20230/P21632-key protocol')
    need(r['schema']==('p202-finite-law-entropy-ambiguity-focused-check-v1'if islaw else'p216-geometric-frontier-focused-kernel-check-v1'),'actual distinct raw schema')
    need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual stable raw success')
    source='review/exploration/'+module+'.lean';snapshot='review/exploration/'+module+'_'+version+'.lean'
    controller='review/exploration/'+('P202_ENTROPY_AMBIGUITY'if islaw else'P216_AMBIGUITY')+'_BUILD.py';csnapshot='review/exploration/'+module+'_'+version+'_CONTROLLER.py'
    need(r['source']==source==row['source']and r['snapshot']==snapshot==row['raw_snapshot'],'actual source/snapshot roles')
    need(type(r['source_sha256'])is str and r['source_sha256']==r['snapshot_sha256']==row['source_sha256']==r['source_bindings'][source],'actual scalar source hash')
    need(r['controller_source']==controller==row['raw_controller_source']and r['controller_snapshot']==csnapshot==row['raw_controller_snapshot'],'actual controller and success snapshot')
    need(r['monitor_errors']==[]and typed_equal(r['environment_overrides'],{'LEAN_NUM_THREADS':'1'}),'actual monitored thread-one raw run')
    for k,limit in [('maximum_descendant_compilers_observed',1),('maximum_repo_compilers_observed',2)]:need(type(r[k])is int and 0<=r[k]<=limit,'actual raw process limits')
    need(type(r['compiler_samples'])is list and r['compiler_samples']and all(type(x)is dict and type(x['pid'])is int and x['pid']>0 and type(x['command'])is str and x['LEAN_NUM_THREADS']in{'1','exited before environment sample'}for x in r['compiler_samples']),'actual raw compiler samples')
    process={k:r[k]for k in PROCESS_KEYS};need(typed_equal(process,row['raw_process_evidence'])and typed_equal(process,leaf['raw_process_evidence']),'actual populated raw process evidence')
    need(type(r['command'])is list and all(type(x)is str for x in r['command'])and r['command'][:4]==['lake','env','bash','-c']and 'lean -j1 -R ../review/exploration'in r['command'][4]and r['command'][-2]=='../review/exploration/'+module+'.lean','actual raw command')
    need(type(r['elapsed_seconds'])in{int,float}and r['elapsed_seconds']>=0 and type(r['queried_root_count'])is int and r['queried_root_count']==len(r['queried_roots']),'typed raw elapsed/count')
    need(r['full_goal_complete']is False,'raw no full goal claim')
    if islaw:
        need(r['full_P6_TWO_TIME_complete']is False and r['original_source_Lean_entropy_evaluation_proved']is False,'P202 original historical finite-law flags retained')
        flags={k:r[k]for k in ['full_P6_TWO_TIME_complete','original_source_Lean_entropy_evaluation_proved','full_goal_complete']};kind='P202_MONITORED_FINITE_LAW_SCALAR_HASH_REAL_CONTROLLER_SNAPSHOT'
    else:
        need(type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0 and r['original_source_entropy_and_law_return_complete']is False,'P216 actual legacy scope flags retained')
        flags={k:r[k]for k in ['size5_members_evaluated','original_source_entropy_and_law_return_complete','full_goal_complete']};kind='P216_MONITORED_SOURCE_RETURN_SCALAR_HASH_REAL_GRAPH_AND_CONTROLLER_SNAPSHOT'
    need(row['receipt_kind']==leaf['receipt_kind']==kind and typed_equal(row['raw_scope_flags'],flags)and typed_equal(leaf['raw_scope_flags'],flags),'distinct receipt kind and all actual flags')
    need(row['recorded_source_bindings']==r['source_bindings'],'complete actual raw binding map')
    history=[]
    for n,v in r['source_bindings'].items():
        if n==controller and h.sha(safe(h,n))!=v:
            need(v==r['controller_snapshot_sha256'],'only exact historical controller binding resolution');verify(h,{csnapshot:v},names);history.append(dict(original_path=n,historical_sha256=v,snapshot=csnapshot))
        else:verify(h,{n:v},names)
    need(row['historical_controller_roles']==history and row['raw_historical_controller_sha256']==r['source_bindings'][controller],'actual historical controller roles, no skip')
    need(row['raw_controller_source_sha256']==h.sha(safe(h,controller))and row['raw_controller_snapshot_sha256']==r['controller_snapshot_sha256'],'current and historical controller bytes distinct')
    verify(h,{snapshot:r['snapshot_sha256'],csnapshot:r['controller_snapshot_sha256'],r['log']:r['log_sha256']},names)
    need(safe(h,snapshot).read_bytes()==safe(h,source).read_bytes(),'actual successful source snapshot')
    need(row['raw_log']==r['log']and row['raw_log_sha256']==r['log_sha256']and row['raw_snapshot_sha256']==r['snapshot_sha256'],'actual raw log and snapshot hashes')
    need(r['export']==f'/tmp/{module}_{version}/{module}.olean'and type(r['export_sha256'])is str and re.fullmatch('[0-9a-f]{64}',r['export_sha256'])and row['historical_raw_export_sha256']==leaf['historical_raw_export_sha256']==r['export_sha256'],'historical export metadata only')
    graph=source_graph(h,[source],names);need(set(graph)<=set(r['source_bindings']),'actual raw closure fully frozen')
    deps=sorted(Path(n).stem for n in graph if n.startswith('review/exploration/')and n!=source)
    need(set(deps)=={Path(n).stem for n in r['private_dependencies']},'actual complete raw private dependency edge set')
    if islaw:evidence=dict(kind='NO_RECORDED_RAW_GRAPH_FIELD_SOURCE_DERIVED',derived_source_count=len(graph))
    else:
        need(type(r['actual_Lean_source_graph'])is dict and type(r['actual_raw_dependency_modules'])is list and r['actual_Lean_source_graph']==graph and r['actual_raw_dependency_modules']==deps,'actual P216 recorded graph and dependency order')
        evidence=dict(kind='RECORDED_ACTUAL_RAW_GRAPH',graph=graph,raw_dependency_modules=deps)
    need(typed_equal(evidence,row['raw_graph_evidence'])and typed_equal(evidence,leaf['raw_graph_evidence']),'honest recorded versus derived raw graph roles')

def archive_provenance(h,s,m,names):
    need(s['configuration_provenance_correction']==m['configuration_provenance_correction']==CORRECTION,'actual component-only correction role')
    a=read(h,CORRECTION['archive_index']);names.add(CORRECTION['archive_index']);names.add(CORRECTION['note'])
    need(a['status']=='PRESERVED_SUPERSEDED_AUTHORSHIP_CONFIGURATION_NOT_ACCEPTED_FOR_STAGE'and a['no_raw_math_or_receipt_edits']is True and a['no_staging_or_Lean']is True,'historical v01 archive not current acceptance')
    need(type(a['original_files'])is dict and len(a['original_files'])==11,'all eleven pre-correction files preserved')
    for n,v in a['original_files'].items():local_name(n);verify(h,{v['snapshot']:v['sha256']},names)
    verify(h,{a['original_readiness_source_map_snapshot']:a['original_readiness_source_map_snapshot_sha256'],a['reviewer_capture_map']:a['reviewer_capture_map_sha256']},names)
    prior=read(h,a['original_files']['review/execution/P224_CONFIG_READY_v01.json']['snapshot']);expect=read(h,a['original_readiness_source_map_snapshot'])
    need(prior['source_sha256']==expect and len(expect)==3036,'exact historical v01 source expectations')
    capture=read(h,a['reviewer_capture_map']);need(len(capture)==5,'independent v01 authority captures')
    for n,v in capture.items():need(a['original_files'][n]['sha256']==v['sha256'],'archive agrees independent capture');verify(h,{v['snapshot']:v['sha256']},names)
    for n,v in expect.items():
        if n in a['original_files']:need(a['original_files'][n]['sha256']==v,'explicit archive resolution for superseded configuration')
        else:verify(h,{n:v},names)

def check(sources_only=False):
    need(type(sources_only)is bool,'literal source-only flag')
    base=bootstrap();result=base.check(False)
    need(result['status']=='PASS_OWNED_GEOMETRIC_FRONTIER_SOURCES'and type(result['combined_modules'])is int and result['combined_modules']==136 and type(result['combined_roots'])is int and result['combined_roots']==796 and result['new_proper_verified']is True,'mandatory unchanged actual full P221 base136/796')
    h=base
    while not hasattr(h,'proper_sources'):h=h.bootstrap()
    names,done=h.proper_sources(True);need(done is True,'mandatory actual proper P119 base');names=set(names)
    names.update([BASE_HELPER,'scripts/primary_clifford/source_protocol.py'])
    verify(h,{SELECTION:SELECTION_SHA,PROMOTION:PROMOTION_SHA,STAGE:STAGE_SHA,MONITOR:MONITOR_SHA,BUNDLE:BUNDLE_SHA},names)
    s=read(h,SELECTION);m=read(h,PROMOTION);b=read(h,BUNDLE)
    need(s['status']=='FROZEN_REVIEWED_RAW_SELECTION_NOT_STAGED'and s['schema']=='p224-reviewed-original-entropy-ambiguity-source-selection-v2'and m['status']=='STAGED'and m['schema']=='p224-entropy-ambiguity-source-proof-ownership-v2','actual v02 source/promotion schemas')
    for d in [s,m]:
        need(type(d['module_count'])is int and d['module_count']==9 and type(d['curated_root_count'])is int and d['curated_root_count']==62,'literal typed9/62')
        need(d['own_import_module_map']==OWN and d['foreign_import_module_map']==FOREIGN and d['import_module_map']==IMPORTS and d['accepted_old_raw_module_owner_map']==OLD,'own9/accepted old21/direct foreign2 distinct')
        need(d['namespace_map']==NAMESPACE and d['namespace_replacement_order']==NS_ORDER,'literal three namespace relocation order')
        need(typed_equal(d['scope'],SCOPE),'complete recursively typed scientific scope')
        need(d['mathematical_body_changes']is False and d['existing_owned_files_modified']==[]and d['canonical_validator_requires_private_exports_or_sibling_paths']is False,'whole bodies and no private authority')
        need(all(d[k]is False for k in ['proper_build_complete','full_checkpoint_complete','original_rows_promoted','full_goal_complete']),'component not global/row completion')
        need(d['historical_registration_evidence']=={}and d['historical_registration_current_path_not_required']is True,'no live Theory mathematical authority')
        need(d['configuration_author']=='native_selective'and typed_equal(d['raw_component_authorship'],AUTHORSHIP)and d['root_role']==ROOT_ROLE and 'raw_math_author'not in d and d['P220_reuse_by_configuration_author_disclosed']is True,'corrected exact component authorship and review reuse')
    need(m['source_selection']==SELECTION and m['source_selection_sha256']==SELECTION_SHA and m['staging_script']==STAGE and m['staging_script_sha256']==STAGE_SHA and m['process_monitor']==MONITOR and m['process_monitor_sha256']==MONITOR_SHA,'actual pinned controller/selection/promotion chain')
    need(s['frozen_evidence']==m['frozen_evidence'],'same complete source evidence freeze');verify(h,s['frozen_evidence'],names)
    need(s['independent_reviews']==m['independent_reviews']==REVIEWS[:2]and s['root_proof_reviews']==m['root_proof_reviews']==REVIEWS[2:]and s['required_reviews']==m['required_reviews']==REVIEWS,'actual independent and root review roles')
    for x in REVIEWS:need(read(h,x['check'])['status']==x['expected_status'],'actual accepted review scope')
    archive_provenance(h,s,m,names)
    expected=read(h,'docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json')['base_proper_packets']+[dict(promotion_manifest='docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json',proper_build='review/execution/P221_OWNED_BUILD_CHECK.json',source_selection='docs/sources/P221_GEOMETRIC_FRONTIER_SOURCE_SELECTION.json',module_count=21,curated_root_count=135,documentary_artifact_count=105)]
    for d in [s,m]:need(d['base_proper_packets']==expected and typed_equal(d['base_counts'],dict(modules=136,roots=796,documentary_artifacts=680))and typed_equal(d['combined_after_proper_build'],dict(modules=145,roots=858,documentary_artifacts=725)),'actual P221 branch counts; no P225 coupling')
    old=s['prior_owned_math_source_sha256'];need(m['prior_owned_math_source_sha256']==old and len(old)==650,'all650 prior mathematical owners unchanged');verify(h,old,names)
    p210=read(h,REVIEWS[0]['check']);p220=read(h,REVIEWS[1]['check']);r202=read(h,'review/exploration/P202_ENTROPY_AMBIGUITY_LAWS_v01.json')
    need(type(p210['evidence']['finite_law_roots'])is int and p210['evidence']['finite_law_roots']==14,'actual independent P210 count-only coverage')
    cov=dict(stored_root_axis_map=False,declared_finite_law_root_count=14,author_terminal_provenance=p210['evidence']['author_Lean_terminal_provenance'],review=REVIEWS[0]['check'],meaning='P202 actual source/log axis maps retained separately; no fabricated independent map or terminal note')
    need(typed_equal(s['P202_independent_review_coverage'],cov)and typed_equal(m['P202_independent_review_coverage'],cov),'actual P210 count/provenance, not invented axis array')
    need(s['raw_scope']==m['raw_scope']==dict(P202_receipt_flags={k:r202[k]for k in ['full_P6_TWO_TIME_complete','original_source_Lean_entropy_evaluation_proved','full_goal_complete']},P216_bundle_scope=b['scope']),'actual distinct raw historical scope flags')
    need(s['joint_replay']==m['joint_replay']==dict(**b['joint_check'],role='P21648-root replay documentary only; NOT another module or extra roots'),'joint48 documentary not owner10')
    need(s['preserved_failures']==m['preserved_failures']==dict(P216_actual_Lean_failures=b['preserved_Lean_failures'],P216_actual_Lean_failure_count=14,P216_pre_child_failure=b['pre_child_failure'],P210_prior_reviewer_execution_history='review/P210_ENTROPY_AMBIGUITY_FREEZE_v01.json'),'actual failed Lean/setup/prior reviewer history')
    need(b['mathematical_proof_leaves']==8 and b['distinct_curated_roots']==48,'actual distinct raw source bridge count')
    rows=m['files'];leaves=s['leaves'];need(len(rows)==len(leaves)==9 and [r['raw_module']for r in rows]==[r['raw_module']for r in leaves]==ORDER,'literal topological ORDER independent of JSON dictionary order')
    raw_receipts={}
    old_manifest=read(h,'docs/sources/P221_GEOMETRIC_FRONTIER_PROMOTION.json');need(old_manifest['own_import_module_map']==OLD,'accepted complete old owner catalogue')
    for f in old_manifest['files']:raw_receipts[f['raw_module']]=read(h,f['source_receipt'])
    roots={};rawroots={};seen=set(FOREIGN)
    for i,(row,leaf) in enumerate(zip(rows,leaves)):
        mod=row['raw_module'];dst='lean/'+OWN[mod].replace('.','/')+'.lean'
        need(row['owned_module']==OWN[mod]and row['target']==leaf['target']==dst and row['target_sha256']==leaf['target_sha256']and row['mathematical_body_changes']is False,'literal target and no mathematical edits')
        need((row['source'],row['source_sha256'],row['source_receipt'],row['source_receipt_sha256'])==(leaf['source'],leaf['source_sha256'],leaf['receipt'],leaf['receipt_sha256']),'exact selected raw owner receipt')
        verify(h,{row['source']:row['source_sha256'],dst:row['target_sha256'],leaf['receipt']:leaf['receipt_sha256']},names)
        text=safe(h,row['source']).read_text();need(safe(h,dst).read_text()==whole_body(text),'complete import/namespace-only mathematical body')
        need(not re.search(r'^\s*axiom\s|\b(?:sorry|admit|native_decide)\b',text,re.M),'no holes/custom/native execution')
        r=read(h,leaf['receipt']);raw_receipt(h,r,row,leaf,names);raw_receipts[mod]=r
        a=printed(h,r['log'],names);need(row['raw_queried_roots']==leaf['queried_roots']==r['queried_roots']and set(a)==set(r['expected_roots'])==set(r['queried_roots'])and all(a[n]==set(v)<=ALLOWED for n,v in r['queried_roots'].items()),'actual complete raw queries/log/standard axioms')
        need(row['raw_log_queried_roots']==leaf['log_queried_roots']and all(a[n]==set(v)for n,v in row['raw_log_queried_roots'].items())and set(a)==set(row['raw_log_queried_roots']),'both original raw/log arrays retained')
        moved={relocation(n):v for n,v in r['queried_roots'].items()};need(row['owned_queried_roots']==moved and not set(roots)&set(moved)and not set(rawroots)&set(r['queried_roots']),'unique raw and relocated root union');roots.update(moved);rawroots.update(r['queried_roots'])
        q=re.findall(r'^#print axioms\s+(\S+)\s*$',safe(h,dst).read_text(),re.M);resolved=[[n for n in moved if n==v or n.endswith('.'+v)]for v in q]
        need(len(q)==len(moved)and all(len(x)==1 for x in resolved)and{x[0]for x in resolved}==set(moved),'actual owned source queried declarations')
        deps=[n for n in re.findall(r'^import\s+(\S+)\s*$',text,re.M)if n.startswith('P')]
        need(set(deps)<=seen and row['raw_dependencies']==leaf['raw_dependencies']==deps and row['owned_dependencies']==[IMPORTS[n]for n in deps],'actual topological imports and direct foreign aliases');seen.add(mod)
        if i==0:need(leaf['observed_terminal_provenance']==cov['author_terminal_provenance'],'P202 actual parent-observed provenance, no invented terminal file')
        else:
            selected=b['selected_leaves'][i-1];need(leaf['receipt']==selected['receipt']and leaf['receipt_sha256']==selected['receipt_sha256']and leaf['observed_terminal']==selected['observed_terminal'],'actual selected P216 source/outer terminal binding');term=read(h,leaf['observed_terminal']);names.add(leaf['observed_terminal']);need(type(term['actual_exit_code'])is int and term['actual_exit_code']==0,'actual selected P216 outer0')
    for d in [s,m]:need(d['combined_raw_queried_roots']==rawroots and d['raw_P202_receipt_queried_roots']==r202['queried_roots']and d['raw_P216_bundle_queried_roots']==b['queried_roots']and d['raw_P216_independent_review_queried_roots']==p220['queried_roots'],'actual distinct P202receipt/P216bundle/P220review root arrays')
    need(len(roots)==62 and len(r202['queried_roots'])==14 and len(b['queried_roots'])==len(p220['queried_roots'])==48 and set(b['queried_roots'])==set(p220['queried_roots'])and all(set(v)==set(p220['queried_roots'][n])for n,v in b['queried_roots'].items()),'actual joint62 without duplicated documentary roots')
    need(len(m['root_relocations'])==62 and {(x['raw'],x['owned'],x['raw_source'],x['owned_source'])for x in m['root_relocations']}=={(n,relocation(n),r['source'],r['target'])for r in rows for n in r['raw_queried_roots']},'all explicit62 root relocations')
    rawg=source_graph(h,[r['source']for r in rows],names);ownedg=source_graph(h,[r['target']for r in rows],names)
    need(len(rawg)==len(ownedg)==337 and len(set(rawg)|set(ownedg))==355 and rawg==b['mathematical_source_graph'],'actual source graphs337/337/355')
    for role,g in [('raw',rawg),('owned',ownedg)]:
        need(s[role+'_Lean_source_graph']==m[role+'_Lean_source_graph']==g,'actual full import adjacency');hashes={n:h.sha(safe(h,n))for n in g};need(s[role+'_Lean_source_closure']==m[role+'_Lean_source_closure']==hashes,'actual full dependency hashes')
    need(m['raw_and_owned_Lean_source_closure']==m['raw_Lean_source_closure']|m['owned_Lean_source_closure'],'actual union hash closure')
    need(not any(n.startswith('review/exploration/')for n in ownedg)and {Path(n).stem for n in rawg if n.startswith('review/exploration/')}<=set(OWN)|set(OLD),'actual closed known raw/proper graphs')
    for k,c in [('raw_source_count',337),('owned_source_count',337),('raw_and_owned_union_source_count',355)]:need(type(s[k])is int and type(m[k])is int and s[k]==m[k]==c,'typed actual closure counts')
    for mod in ORDER:
        for n,v in raw_receipts[mod]['private_dependencies'].items():
            dep=raw_receipts[Path(n).stem];need(dep['export']==n and dep['export_sha256']==v,'exact historical private edge, no cached export read')
    complete=require_proper(h,s,m,names,required=not sources_only)
    return dict(status='PASS_OWNED_ENTROPY_AMBIGUITY_SOURCES',sources=len(names),new_modules=9,new_roots=62,new_documentary_artifacts=45,combined_modules=145 if complete else 136,combined_roots=858 if complete else 796,new_proper_verified=complete,scientific_reconstruction_performed=False,size5_members_evaluated=0,full_goal_complete=False)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--sources-only',action='store_true');args=parser.parse_args();print(json.dumps(check(args.sources_only),sort_keys=True))
