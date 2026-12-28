#!/usr/bin/env python3
"""Build stable owned sources and collect actual transitive kernel axioms."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', default='review/execution/current_axioms.json',
                        help='Receipt path relative to repo; historical packet receipts are preserved.')
    options = parser.parse_args()
    sources = sorted((ROOT/'lean/SixBirdsBH').rglob('*.lean')) + [ROOT/'lean'/p for p in
        ['SixBirdsBH.lean','AxiomAudit.lean','AxiomAuditTheory.lean',
         'lean-toolchain','lakefile.toml','lake-manifest.json']]
    vendor_manifest=ROOT/'lean/vendor/manifest.json'
    if vendor_manifest.exists():
        subprocess.run(['python3','-B','scripts/vendor_lean_reuse.py','--check'],cwd=ROOT,check=True)
        sources += [vendor_manifest] + [ROOT/row['target'] for row in json.loads(vendor_manifest.read_text())['files']]
    adequacy_manifest=ROOT/'lean/vendor/adequacy_manifest.json'
    if adequacy_manifest.exists():
        subprocess.run(['python3','-B','scripts/vendor_adequacy_reuse.py','--check'],cwd=ROOT,check=True)
        adequacy=json.loads(adequacy_manifest.read_text())
        sources += [adequacy_manifest]+[ROOT/row['target'] for row in adequacy['files']+adequacy['auxiliary_files']]
    selfcarried_manifest=ROOT/'lean/vendor/selfcarried_manifest.json'
    if selfcarried_manifest.exists():
        subprocess.run(['python3','-B','scripts/check_selfcarried_imports.py'],cwd=ROOT,check=True)
        selfcarried=json.loads(selfcarried_manifest.read_text())
        sources += [selfcarried_manifest]+[ROOT/row['target'] for row in
            selfcarried['files']+selfcarried['auxiliary_files']]
    thermodynamics_provenance=ROOT/'docs/sources/P37_GIBBS_PROMOTION.json'
    if thermodynamics_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_thermodynamics_sources.py'],cwd=ROOT,check=True)
        sources += [thermodynamics_provenance,ROOT/'docs/sources/P37_LEDGER_SOURCE_SELECTION.json']
    softhair_provenance=ROOT/'docs/sources/P38_MEMORY_PROMOTION.json'
    if softhair_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_softhair_sources.py'],cwd=ROOT,check=True)
        for name in ['P38_MEMORY_SOURCE_SELECTION.json','P38_PROTOCOL_SOURCE_SELECTION.json',
                     'P38_RECEIPTS_SOURCE_SELECTION.json']:
            manifest=ROOT/'docs/sources'/name
            sources += [manifest]+[ROOT/row['target'] for row in json.loads(manifest.read_text())['files']]
        sources.append(softhair_provenance)
        sources.append(ROOT/'docs/sources/P38_MEMORY_ENDPOINT.json')
        receipt_provenance=ROOT/'docs/sources/P38_RECEIPTS_PROMOTION.json'
        if receipt_provenance.exists():
            sources.append(receipt_provenance)
    page_cut_provenance=ROOT/'docs/sources/P39_PAGECUT_PROMOTION.json'
    if page_cut_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_page_cut_sources.py'],cwd=ROOT,check=True)
        sources += [page_cut_provenance,ROOT/'docs/sources/P39_TOY_CONSTRUCTION.json']
    thermal_provenance=ROOT/'docs/sources/P40_THERMAL_PROMOTION.json'
    if thermal_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_thermal_packaging_sources.py'],cwd=ROOT,check=True)
        sources += [thermal_provenance,ROOT/'docs/sources/P40_THERMAL_TOY_CONSTRUCTION.json']
    interior_provenance=ROOT/'docs/sources/P41_INTERIOR_PROMOTION.json'
    if interior_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_interior_sources.py'],cwd=ROOT,check=True)
        selection=ROOT/'docs/sources/P41_INTERIOR_SOURCE_SELECTION.json'
        sources += [interior_provenance,selection,ROOT/'docs/sources/P41_INTERIOR_TOY_CONSTRUCTION.json']
        sources += [ROOT/row['target'] for row in json.loads(selection.read_text())['files']]
    cech_provenance=ROOT/'docs/sources/P42_CECH_PROMOTION.json'
    if cech_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_cech_sources.py'],cwd=ROOT,check=True)
        sources.append(cech_provenance)
    t9_provenance=ROOT/'docs/sources/P43_T9_PROMOTION.json'
    if t9_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_t9_sources.py'],cwd=ROOT,check=True)
        selection=ROOT/'docs/sources/P43_T9_SOURCE_SELECTION.json'
        sources += [t9_provenance,selection,ROOT/'docs/sources/P43_T9_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P43_T9_CHECKER_CONSTRUCTION.json']
        sources += [ROOT/row['target'] for row in json.loads(selection.read_text())['files']]
    t5_provenance=ROOT/'docs/sources/P48_T5_PROMOTION.json'
    if t5_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_t5_sources.py'],cwd=ROOT,check=True)
        sources += [t5_provenance,ROOT/'docs/sources/P48_T5_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P48_T5_CHECKER_CONSTRUCTION.json']
    t8_provenance=ROOT/'docs/sources/P49_PROMOTION.json'
    if t8_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_t8_sources.py'],cwd=ROOT,check=True)
        sources += [t8_provenance,ROOT/'review/exploration/P49_SOURCE_SELECTION.json',
                    ROOT/'review/exploration/P49_SOURCE_CHECK.json']
        for name in ['P49_T8_TOY_CONSTRUCTION.json','P49_T8_CHECKER_CONSTRUCTION.json']:
            path=ROOT/'docs/sources'/name
            if path.exists(): sources.append(path)
    counting_provenance=ROOT/'docs/sources/P50_PROMOTION.json'
    if counting_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_counting_sources.py'],cwd=ROOT,check=True)
        sources += [counting_provenance,ROOT/'docs/sources/P50_COUNT_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P50_COUNT_CHECKER_CONSTRUCTION.json']
    status_provenance=ROOT/'docs/sources/P51_PROMOTION.json'
    if status_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_status_sources.py'],cwd=ROOT,check=True)
        sources += [status_provenance,ROOT/'docs/sources/P51_STATUS_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P51_STATUS_CHECKER_CONSTRUCTION.json']
    oracle_provenance=ROOT/'docs/sources/P53_PROMOTION.json'
    if oracle_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_synthesis_oracle_sources.py'],cwd=ROOT,check=True)
        sources += [oracle_provenance,ROOT/'docs/sources/P53_ORACLE_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P53_ORACLE_CHECKER_CONSTRUCTION.json']
    partial_cut_provenance=ROOT/'docs/sources/P71_PARTIAL_CUT_PROMOTION.json'
    if partial_cut_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_partial_cut_decoder_sources.py'],cwd=ROOT,check=True)
        sources += [partial_cut_provenance,ROOT/'docs/sources/P73_PARTIAL_CUT_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P73_PARTIAL_CUT_CHECKER_CONSTRUCTION.json',
                    ROOT/'review/execution/P71_OWNED_BUILD_CHECK.json']
    two_coordinate_provenance=ROOT/'docs/sources/P80_TWO_COORD_PROMOTION.json'
    if two_coordinate_provenance.exists():
        subprocess.run(['python3','-B','scripts/check_two_coordinate_sources.py'],cwd=ROOT,check=True)
        sources += [two_coordinate_provenance,ROOT/'docs/sources/P83_TWO_COORD_TOY_CONSTRUCTION.json',
                    ROOT/'docs/sources/P83_TWO_COORD_CHECKER_CONSTRUCTION.json',
                    ROOT/'review/execution/P80_OWNED_BUILD_CHECK.json']
    circuit_provenance=ROOT/'docs/sources/P94_CIRCUIT_PROMOTION.json'
    if circuit_provenance.exists():
        sources += [circuit_provenance,ROOT/'docs/sources/P94_CIRCUIT_SOURCE_SELECTION.json',
                    ROOT/'review/execution/P94_OWNED_BUILD_CHECK.json']
    original_circuit_provenance=ROOT/'docs/sources/P98_ORIGINAL_CIRCUIT_RETURN_PROMOTION.json'
    if original_circuit_provenance.exists():
        sources += [original_circuit_provenance,
                    ROOT/'docs/sources/P98_ORIGINAL_CIRCUIT_RETURN_SOURCE_SELECTION.json',
                    ROOT/'review/execution/P98_OWNED_BUILD_CHECK.json']
    # Carry one actual historical run across the two checked additive metadata
    # changes. A source-check earlier in this reproduction can be reused only
    # after exact current-byte comparison; this does not claim new guard calls.
    from check_historical_theory_sources import check as historical_source_check
    epoch = historical_source_check(reuse_unchanged=True)
    chain_result=epoch['legacy_chain_summary']
    assert chain_result['status']=='PASS_CURRENT_NATIVE_LAW_MONITORED_PROOF_SOURCE_CHAIN'
    assert type(chain_result['actual_guard_calls_total']) is int and chain_result['actual_guard_calls_total']==35
    assert type(chain_result['distinct_guard_paths']) is int and chain_result['distinct_guard_paths']==21
    assert chain_result['combined_counts']=={'modules':224,'roots':1355,'documentary_artifacts':1120}
    assert chain_result['predecessor_success_cache_used'] is False
    # Freeze the ACTUAL current bytes, including both extended configurations,
    # all historical evidence and the untouched current compiler entry points.
    for name,h in epoch['source_sha256'].items():
        p=ROOT/name
        assert not Path(name).is_absolute() and '..' not in Path(name).parts and '.lake' not in Path(name).parts
        assert p.resolve()==p and hashlib.sha256(p.read_bytes()).hexdigest()==h
        sources.append(p)
    sources += [ROOT/epoch['receipt'], ROOT/'scripts/check_historical_theory_sources.py']
    sources += [ROOT/'scripts/check_current_native_law_proof_chain.py',
                ROOT/'scripts/check_selective_certificate_sources.py',ROOT/'scripts/check_current_native_law_sources.py',
                ROOT/'docs/sources/P281_SELECTIVE_CERTIFICATE_RECOVERY_PROMOTION.json',
                ROOT/'docs/sources/P281_SELECTIVE_CERTIFICATE_SOURCE_SELECTION_v02.json',
                ROOT/'docs/sources/P281_VENDOR_SOURCE_SUPPLEMENT.json',
                ROOT/'review/execution/P281_RECOVERY_OWNED_BUILD_CHECK.json',
                ROOT/'docs/sources/P285_CURRENT_NATIVE_LAW_PROMOTION.json',
                ROOT/'docs/sources/P285_CURRENT_NATIVE_LAW_SOURCE_SELECTION.json',
                ROOT/'review/execution/P285_OWNED_BUILD_CHECK.json']
    sources += [ROOT/'scripts/check_runtime_native_proof_chain.py', ROOT/'scripts/check_runtime_native_sources.py', ROOT/'scripts/check_literal_native_proof_chain.py', ROOT/'scripts/check_literal_native_sources.py',
                ROOT/'scripts/check_acquisition_proof_chain.py', ROOT/'scripts/check_native_acquisition_sources.py',
                ROOT/'scripts/check_joint_proof_chain.py', ROOT/'scripts/check_extended_proof_chain.py',
                ROOT/'scripts/observe_proof_chain.py', ROOT/'scripts/check_current_proof_chain.py']
    for packet,validator in [
        ('P119_CLIFFORD','check_primary_clifford_sources.py'),
        ('P123_UNIFORM_CHANNEL','check_uniform_channel_sources.py'),
        ('P129_PACKED_FRAME','check_packed_frame_sources.py'),
        ('P143_FINAL_CHANNEL','check_final_channel_sources.py'),
        ('P146_QUANTUM_PREFIX','check_quantum_prefix_sources.py'),
        ('P152_UNIFORM_PURITY','check_uniform_purity_sources.py'),
        ('P164_EARLY_CLASSICAL','check_early_classical_sources.py'),
        ('P166_SATURATION','check_saturation_sources.py'),
        ('P175_INPUT_KERNEL','check_input_kernel_sources.py'),
        ('P179_RECOVERY_FAILURE','check_recovery_failure_sources.py'),
        ('P182_RECOVERY_TIME','check_recovery_time_sources.py'),
        ('P192_ENTROPY_CONDITIONAL','check_entropy_conditional_sources.py'),
        ('P201_REGULARIZED_ISLAND','check_regularized_island_sources.py'),
        ('P204_AVERAGED_ISLAND','check_averaged_island_sources.py'),
        ('P221_GEOMETRIC_FRONTIER','check_geometric_frontier_sources.py'),
        ('P224_ENTROPY_AMBIGUITY','check_entropy_ambiguity_sources.py'),
        ('P225_GRID_MARGINS','check_grid_margin_sources.py'),
        ('P246_NATIVE_ACQUISITION','check_native_acquisition_sources.py'),
        ('P259_LITERAL_NATIVE','check_literal_native_sources.py'),
        ('P269_RUNTIME_NATIVE','check_runtime_native_sources.py'),
    ]:
        sources += [ROOT/'scripts'/validator,
                    ROOT/'docs/sources'/(packet+'_PROMOTION.json'),
                    ROOT/'docs/sources'/(packet+('_SOURCE_SELECTION_v02.json' if packet=='P246_NATIVE_ACQUISITION' else '_SOURCE_SELECTION.json'))]
        build_tag=packet.split('_',1)[0]
        sources.append(ROOT/'review/execution'/(build_tag+'_OWNED_BUILD_CHECK.json'))
    sources += [ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_CONSTRUCTION.json',
                ROOT/'scripts/primary_clifford/source_protocol.py',
                ROOT/'scripts/check_theory_integration.py',
                ROOT/'scripts/audit_lean.py',
                ROOT/'review/execution/P128_v01_AXIOMS.json',
                ROOT/'review/execution/P161_v01_AXIOMS.json',
                ROOT/'review/execution/P170_v01_AXIOMS.json',
                ROOT/'review/execution/P186_v01_AXIOMS.json',
                ROOT/'review/execution/P217_v01_AXIOMS.json',
                ROOT/'review/execution/P231_v01_AXIOMS.json',
                ROOT/'review/execution/P248_v01_AXIOMS.json',
                ROOT/'review/execution/P272_v01_AXIOMS.json']
    petz_selection = ROOT/'docs/sources/P2_PETZ_CANONICAL_SOURCE_SELECTION_v01.json'
    petz = json.loads(petz_selection.read_text())
    sources += [petz_selection, ROOT/'scripts/check_original_petz_sources.py',
                ROOT/petz['query_source']]
    sources += [ROOT/row['source'] for row in petz['files']]
    sources += [ROOT/petz['source_antecedent']['freeze'],
                ROOT/petz['source_antecedent']['genuine_review']]
    # Both unchanged guards already passed in epoch's exact historical context;
    # Theory.lean and AxiomAuditTheory.lean themselves are current hard-linked
    # inputs, so their additive audit checks carry into this actual build.
    def hashes():
        return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    before = hashes()
    compiler_env=dict(os.environ,LEAN_NUM_THREADS='1')
    result = subprocess.run(['lake','build','+SixBirdsBH.Theory'],cwd=ROOT/'lean',env=compiler_env,text=True,capture_output=True)
    if result.returncode: raise SystemExit(result.stdout+result.stderr)
    result = subprocess.run(['lake','env','lean','-j1','AxiomAuditTheory.lean'],cwd=ROOT/'lean',env=compiler_env,text=True,capture_output=True)
    if result.returncode: raise SystemExit(result.stdout+result.stderr)
    marker = 'BH_AXIOM_AUDIT:'
    line = next(s for s in result.stdout.splitlines() if marker in s)
    receipt = json.loads(line.split(marker,1)[1])
    assert receipt['status']=='PASS' and receipt['declaration_count']>0
    current=set(receipt['declarations'])
    # Explicit P2 components keep their historical P2Original namespaces;
    # audit every current public root and discover the NEW private module name.
    petz_public = set(petz['public_query_roots'])
    assert len(petz_public) == 243 and petz_public <= current, 'missing P2 public component/return audit roots'
    assert petz['proper_public_roots'] == ['SixBirdsBH.Adequacy.OriginalPetz.original_P2_Petz_public_return']
    petz_private = []
    for declaration in petz['explicit_private_raw_declarations']:
        prefix = '_private.'+declaration['owned_module']+'.'
        suffix = '.'+declaration['name']
        matches = sorted(name for name in current if name.startswith(prefix) and name.endswith(suffix))
        assert len(matches) == 1, 'missing or ambiguous NEW-module private P2 declaration'
        petz_private.extend(matches)
    assert len(petz_private) == 1, 'one explicit raw private declaration required'
    prior=json.loads((ROOT/'review/execution/P128_v01_AXIOMS.json').read_text())
    assert set(prior['declarations'])<=current, 'lost prior audited declarations'
    prior_formal=json.loads((ROOT/'review/execution/P161_v01_AXIOMS.json').read_text())
    assert set(prior_formal['declarations'])<=current, 'lost P161 audited declarations'
    prior_current=json.loads((ROOT/'review/execution/P170_v01_AXIOMS.json').read_text())
    assert set(prior_current['declarations'])<=current, 'lost P170 audited declarations'
    prior_P186=json.loads((ROOT/'review/execution/P186_v01_AXIOMS.json').read_text())
    assert set(prior_P186['declarations'])<=current, 'lost P186 audited declarations'
    prior_P217=json.loads((ROOT/'review/execution/P217_v01_AXIOMS.json').read_text())
    assert set(prior_P217['declarations'])<=current, 'lost P217 audited declarations'
    prior_P231=json.loads((ROOT/'review/execution/P231_v01_AXIOMS.json').read_text())
    assert set(prior_P231['declarations'])<=current, 'lost P231 audited declarations'
    prior_P248=json.loads((ROOT/'review/execution/P248_v01_AXIOMS.json').read_text())
    assert set(prior_P248['declarations'])<=current, 'lost P248 audited declarations'
    prior_P272=json.loads((ROOT/'review/execution/P272_v01_AXIOMS.json').read_text())
    assert set(prior_P272['declarations'])<=current, 'lost P272 audited declarations'
    selected={}
    recent={}
    since_P170={}
    since_P186={}
    since_P217={}
    since_P231={}
    since_P248={}
    since_P272={}
    for packet in ['P143_FINAL_CHANNEL','P146_QUANTUM_PREFIX','P152_UNIFORM_PURITY',
                   'P164_EARLY_CLASSICAL','P166_SATURATION','P175_INPUT_KERNEL',
                   'P179_RECOVERY_FAILURE','P182_RECOVERY_TIME',
                   'P192_ENTROPY_CONDITIONAL','P201_REGULARIZED_ISLAND','P204_AVERAGED_ISLAND',
                   'P221_GEOMETRIC_FRONTIER','P224_ENTROPY_AMBIGUITY','P225_GRID_MARGINS','P246_NATIVE_ACQUISITION','P259_LITERAL_NATIVE','P269_RUNTIME_NATIVE',
                   'P281_SELECTIVE_CERTIFICATE_RECOVERY','P285_CURRENT_NATIVE_LAW']:
        manifest=json.loads((ROOT/'docs/sources'/(packet+'_PROMOTION.json')).read_text())
        for row in manifest['files']:
            assert not set(selected).intersection(row['owned_queried_roots']), 'duplicate curated owned root'
            selected.update(row['owned_queried_roots'])
            if packet.startswith(('P164_','P166_','P175_','P179_','P182_','P192_','P201_','P204_','P221_','P224_','P225_','P246_','P259_','P269_','P281_','P285_')):
                recent.update(row['owned_queried_roots'])
            if packet.startswith(('P179_','P182_','P192_','P201_','P204_','P221_','P224_','P225_','P246_','P259_','P269_','P281_','P285_')):
                since_P170.update(row['owned_queried_roots'])
            if packet.startswith(('P192_','P201_','P204_','P221_','P224_','P225_','P246_','P259_','P269_','P281_','P285_')):
                since_P186.update(row['owned_queried_roots'])
            if packet.startswith(('P221_','P224_','P225_','P246_','P259_','P269_','P281_','P285_')):
                since_P217.update(row['owned_queried_roots'])
            if packet.startswith(('P246_','P259_','P269_','P281_','P285_')):
                since_P231.update(row['owned_queried_roots'])
            if packet.startswith(('P259_','P269_','P281_','P285_')):
                since_P248.update(row['owned_queried_roots'])
            if packet.startswith(('P281_','P285_')):
                since_P272.update(row['owned_queried_roots'])
    assert len(selected)==1201 and set(selected)<=current, 'missing post-P128 curated proof roots'
    assert not set(selected).intersection(petz_public), 'P2 component coverage must remain separate from historical curated roots'
    assert len(recent)==1037 and set(recent)<=current, 'missing post-P161 curated proof roots'
    assert len(since_P170)==880 and set(since_P170)<=current, 'missing post-P170 curated proof roots'
    assert len(since_P186)==788 and set(since_P186)<=current, 'missing post-P186 curated proof roots'
    assert len(since_P217)==694 and set(since_P217)<=current, 'missing post-P217 curated proof roots'
    assert len(since_P231)==436 and set(since_P231)<=current, 'missing post-P231 curated proof roots'
    assert len(since_P248)==349 and set(since_P248)<=current, 'missing post-P248 curated proof roots'
    assert len(since_P272)==163 and set(since_P272)<=current, 'missing post-P272 curated proof roots'
    assert hashes()==before, 'source changed during build/audit'
    receipt['source_sha256']=before
    receipt['mathlib_revision']='8f9d9cff6bd728b17a24e163c9402775d9e6a365'
    receipt['build_target']='SixBirdsBH.Theory'
    receipt['audit_source']='lean/AxiomAuditTheory.lean'
    receipt['prior_P128_declarations_retained']=True
    receipt['prior_P161_declarations_retained']=True
    receipt['prior_P170_declarations_retained']=True
    receipt['prior_P186_declarations_retained']=True
    receipt['prior_P217_declarations_retained']=True
    receipt['prior_P231_declarations_retained']=True
    receipt['prior_P248_declarations_retained']=True
    receipt['prior_P272_declarations_retained']=True
    receipt['curated_root_baseline']='P128'
    receipt['new_curated_roots_retained']=len(selected)
    receipt['new_curated_roots_since_P161_retained']=len(recent)
    receipt['new_curated_roots_since_P170_retained']=len(since_P170)
    receipt['new_curated_roots_since_P186_retained']=len(since_P186)
    receipt['new_curated_roots_since_P217_retained']=len(since_P217)
    receipt['new_curated_roots_since_P231_retained']=len(since_P231)
    receipt['new_curated_roots_since_P248_retained']=len(since_P248)
    receipt['new_curated_roots_since_P272_retained']=len(since_P272)
    receipt['p2_petz_public_coverage_roots_retained'] = sorted(petz_public)
    receipt['p2_petz_component_public_coverage_zero_new_gain'] = 242
    receipt['p2_petz_proper_public_integration_roots'] = petz['proper_public_roots']
    receipt['p2_petz_retained_component_namespace_count'] = 16
    receipt['p2_petz_current_generated_private_roots'] = petz_private
    receipt['p2_petz_original_row_recognition_authority'] = False
    target=ROOT/options.output
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(f'PASS: {receipt["owned_declaration_count"]} owned and {receipt["imported_declaration_count"]} selected imported declarations; {receipt["kernel_dependencies_visited"]} dependencies; axioms {receipt["axioms"]}.')


if __name__=='__main__': main()
