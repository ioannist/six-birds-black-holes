#!/usr/bin/env python3
"""Typed finite partial-cut decoder certificate and immutable source protocol."""
import hashlib
import json
from pathlib import Path
from check_partial_cut_decoder_core import (audit as core_audit, mutation_checks,
    parser_and_baseline_guards, strict_load, unique_pairs, reject_constant)
ROOT=Path(__file__).resolve().parents[1]
SCOPE=('certificate_alone_full_partial_cut_compiler','all_n_proof_from_enumeration',
       'universal_zero_ancilla_decoder_claim','generic_empty_diary_measurement_price_claim','full_goal_complete')
PROMOTION='docs/sources/P71_PARTIAL_CUT_PROMOTION.json'
BUILD='review/execution/P71_OWNED_BUILD_CHECK.json'
NONPROOF_SOURCES=(
 'src/six_birds_bh/partial_cut_arithmetic.py','src/six_birds_bh/partial_cut_decoders.py',
 'scripts/run_partial_cut_decoder_models.py','scripts/check_partial_cut_decoder_core.py',
 'scripts/check_partial_cut_decoder_models.py','scripts/check_partial_cut_decoder_sources.py',
 'tests/test_partial_cut_decoder_models.py',
 'docs/sources/P73_PARTIAL_CUT_TOY_CONSTRUCTION.json','docs/sources/P73_PARTIAL_CUT_CHECKER_CONSTRUCTION.json',
 'review/execution/P73_STAGE_PYTHON.py','review/execution/P73_NUMERIC_SMOKE.py','review/execution/P73_FINISH_NUMERICS.py',
 'docs/sources/P71_PARTIAL_CUT_PROMOTION.json','review/execution/P71_STAGE.py',
 'review/execution/P71_OWNED_BUILD_CHECK.json','lean/lean-toolchain',
 'review/exploration/P54_PARTIAL_CUT_COMPILER.py',
 'review/exploration/P58_CONTROLLED_PAULI_MODELS.py','review/exploration/P58_CONTROLLED_PAULI_SWAP.lean',
 'review/exploration/P62_MULTI_ANCILLA_MODELS.py','review/exploration/P62_MULTI_ANCILLA_MODELS.json',
 'review/exploration/P62_MULTI_ANCILLA_CHECK.json','review/exploration/P62_MULTI_ANCILLA_MODELS_regenerated.json',
 'review/exploration/P69_MULTI_ANCILLA_AUDIT.py','review/exploration/P69_MULTI_ANCILLA_AUDIT.json',
 'review/exploration/P69_MULTI_ANCILLA_CHECK.json','review/exploration/P69_MULTI_ANCILLA_REVIEW.md',
 'review/exploration/P69_MULTI_ANCILLA_AUDIT_regenerated.json',
)
EXPECTED_PAIRS={'review/exploration/P54_PARTIAL_CUT_BELL_ATTACHMENT.lean': 'lean/SixBirdsBH/Decoding/PartialCut/BellAttachment.lean',
 'review/exploration/P54_PARTIAL_CUT_CLASSICAL_FRAME.lean': 'lean/SixBirdsBH/Decoding/PartialCut/ClassicalFrame.lean',
 'review/exploration/P54_PARTIAL_CUT_CLASSICAL_KERNEL.lean': 'lean/SixBirdsBH/Decoding/PartialCut/ClassicalKernel.lean',
 'review/exploration/P54_PARTIAL_CUT_CLASSICAL_RELATIONS.lean': 'lean/SixBirdsBH/Decoding/PartialCut/ClassicalRelations.lean',
 'review/exploration/P54_PARTIAL_CUT_CLEANING.lean': 'lean/SixBirdsBH/Decoding/PartialCut/Cleaning.lean',
 'review/exploration/P54_PARTIAL_CUT_LOGICAL_CLEANING.lean': 'lean/SixBirdsBH/Decoding/PartialCut/LogicalCleaning.lean',
 'review/exploration/P54_PARTIAL_CUT_PHASE_KICKBACK.lean': 'lean/SixBirdsBH/Decoding/PartialCut/PhaseKickback.lean',
 'review/exploration/P54_PARTIAL_CUT_SIGNED_FRAME.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SignedFrame.lean',
 'review/exploration/P54_PARTIAL_CUT_SINGLE_BIT_ALGEBRA.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SingleBit/Algebra.lean',
 'review/exploration/P54_PARTIAL_CUT_SINGLE_BIT_LAYER.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SingleBit/Layer.lean',
 'review/exploration/P54_PARTIAL_CUT_SINGLE_BIT_NATIVE.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SingleBit/Native.lean',
 'review/exploration/P54_PARTIAL_CUT_SINGLE_BIT_SOURCE.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SingleBit/Source.lean',
 'review/exploration/P54_PARTIAL_CUT_SOURCE_FRAME_RETURN.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SourceFrameReturn.lean',
 'review/exploration/P54_PARTIAL_CUT_SOURCE_KERNEL.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SourceKernel.lean',
 'review/exploration/P54_PARTIAL_CUT_SUPPORTED_SYMMETRY.lean': 'lean/SixBirdsBH/Decoding/PartialCut/SupportedSymmetry.lean',
 'review/exploration/P54_PARTIAL_CUT_SYMPLECTIC.lean': 'lean/SixBirdsBH/Decoding/PartialCut/Symplectic.lean',
 'review/exploration/P54_PARTIAL_CUT_TERMINAL_BIT_ALGEBRA.lean': 'lean/SixBirdsBH/Decoding/PartialCut/TerminalBit/Algebra.lean',
 'review/exploration/P54_PARTIAL_CUT_TERMINAL_BIT_LAYER.lean': 'lean/SixBirdsBH/Decoding/PartialCut/TerminalBit/Layer.lean',
 'review/exploration/P54_PARTIAL_CUT_TERMINAL_BIT_NATIVE.lean': 'lean/SixBirdsBH/Decoding/PartialCut/TerminalBit/Native.lean',
 'review/exploration/P54_PARTIAL_CUT_TERMINAL_BIT_SOURCE.lean': 'lean/SixBirdsBH/Decoding/PartialCut/TerminalBit/Source.lean',
 'review/exploration/P57_BELL_RETURN.lean': 'lean/SixBirdsBH/Decoding/BellReturn.lean',
 'review/exploration/P58_CONTROLLED_PAULI.lean': 'lean/SixBirdsBH/Decoding/ControlledPauli/Core.lean',
 'review/exploration/P58_CONTROLLED_PAULI_LOCAL.lean': 'lean/SixBirdsBH/Decoding/ControlledPauli/Local.lean',
 'review/exploration/P58_CONTROLLED_PAULI_SWAP.lean': 'lean/SixBirdsBH/Decoding/ControlledPauli/Swap.lean',
 'review/exploration/P58_CONTROLLED_PAULI_TENSOR.lean': 'lean/SixBirdsBH/Decoding/ControlledPauli/Tensor.lean',
 'review/exploration/P58_CONTROLLED_PAULI_WORD.lean': 'lean/SixBirdsBH/Decoding/ControlledPauli/Word.lean',
 'review/exploration/P60_MULTI_ANCILLA_FRAME.lean': 'lean/SixBirdsBH/Decoding/MultiAncilla/Frame.lean',
 'review/exploration/P60_MULTI_ANCILLA_LIFT.lean': 'lean/SixBirdsBH/Decoding/MultiAncilla/Lift.lean',
 'review/exploration/P60_MULTI_ANCILLA_OPERATORS.lean': 'lean/SixBirdsBH/Decoding/MultiAncilla/Operators.lean',
 'review/exploration/P60_MULTI_ANCILLA_SEQUENCE.lean': 'lean/SixBirdsBH/Decoding/MultiAncilla/Sequence.lean',
 'review/exploration/P61_NATIVE_OUTPUT_CHARTS.lean': 'lean/SixBirdsBH/Decoding/NativeOutput/Charts.lean',
 'review/exploration/P61_NATIVE_OUTPUT_PREPARE.lean': 'lean/SixBirdsBH/Decoding/NativeOutput/Prepare.lean',
 'review/exploration/P61_NATIVE_OUTPUT_RUN.lean': 'lean/SixBirdsBH/Decoding/NativeOutput/Run.lean',
 'review/exploration/P63_NATIVE_LEFT_RETURN.lean': 'lean/SixBirdsBH/Decoding/NativeLeftReturn.lean',
 'review/exploration/P64_ORIGINAL_COHERENT_COMPILER.lean': 'lean/SixBirdsBH/Decoding/PartialCutCoherentCompiler.lean',
 'review/exploration/P65_NATIVE_CLASSICAL_OUTPUT_BASIS.lean': 'lean/SixBirdsBH/Decoding/NativeClassicalOutput/Basis.lean',
 'review/exploration/P65_NATIVE_CLASSICAL_OUTPUT_CODE.lean': 'lean/SixBirdsBH/Decoding/NativeClassicalOutput/Code.lean',
 'review/exploration/P65_NATIVE_CLASSICAL_OUTPUT_PHYSICAL.lean': 'lean/SixBirdsBH/Decoding/NativeClassicalOutput/Physical.lean',
 'review/exploration/P65_NATIVE_CLASSICAL_OUTPUT_RETURN.lean': 'lean/SixBirdsBH/Decoding/NativeClassicalOutput/Return.lean',
 'review/exploration/P67_CLASSICAL_NATIVE_WORD.lean': 'lean/SixBirdsBH/Decoding/ClassicalNativeWord.lean',
 'review/exploration/P68_ORIGINAL_CLASSICAL_COMPILER.lean': 'lean/SixBirdsBH/Decoding/PartialCutClassicalCompiler.lean'}

def read_authority_json(path):
    # Immutable proof receipts have measured float elapsed times. Scientific
    # model JSON retains the stricter integer/rational-string parser.
    return json.loads(Path(path).read_text(),object_pairs_hook=unique_pairs,parse_constant=reject_constant)
read_json=strict_load

def promotion():
    p=read_authority_json(ROOT/PROMOTION)
    if type(p) is not dict or p.get('module_count')!=41 or p.get('explicit_relocated_roots')!=191:
        raise ValueError('exact forty-one proof leaves / 191 roots')
    if type(p.get('files')) is not list or len(p['files'])!=41 or {r['source']:r['target'] for r in p['files']}!=EXPECTED_PAIRS:
        raise ValueError('exact independently declared raw/owned proof ownership pairs')
    return p

def required_sources():
    p=promotion();names=set(NONPROOF_SOURCES)|set(EXPECTED_PAIRS)|set(EXPECTED_PAIRS.values())
    names.update(p['frozen_evidence'])
    for row in p['files']:
        names.update([row['source_receipt'],row['raw_log']])
        names.update(evidence['path'] for evidence in row['supplemental_evidence'])
        for imp in row['raw_imports']:
            if imp.startswith('SixBirdsBH.'):
                owner='lean/'+imp.replace('.','/')+'.lean'
                if not (ROOT/owner).is_file():raise ValueError('existing source import absent: '+imp)
                names.add(owner)
    # Raw historical evidence is read/hash-bound; no raw export is reopened.
    for name in ('review/exploration/P62_MULTI_ANCILLA_CHECK.json','review/exploration/P69_MULTI_ANCILLA_CHECK.json'):
        r=read_authority_json(ROOT/name);names.update(r['logs'])
    raw_audit=read_authority_json(ROOT/'review/exploration/P69_MULTI_ANCILLA_CHECK.json')
    names.add(raw_audit['successful_snapshot']['path'])
    # A final proper report contributes only in-repo frozen source/log evidence.
    # Cached .olean/.ilean/.trace/.c/.setup bytes may later regenerate.
    build=read_authority_json(ROOT/BUILD)
    if type(build.get('modules')) is not list or len(build['modules'])!=41:raise ValueError('proper forty-one-target owned report pending')
    names.update(r['log'] for r in build['modules'])
    return names

def audit(data):
    if type(data) is not dict or set(data)!={'schema','decoder_family','scope'}:raise ValueError('closed partial-cut decoder wrapper')
    if type(data['schema']) is not str or data['schema']!='finite-partial-cut-decoders-v1':raise ValueError('partial-cut decoder wrapper version')
    scope=data['scope']
    if type(scope) is not dict or set(scope)!=set(SCOPE) or any(type(scope[k]) is not bool or scope[k] for k in SCOPE):
        raise ValueError('typed false partial-cut decoder scope flags')
    return core_audit(data['decoder_family'])

def check_manifest(data,artifact='certificates/partial_cut_decoders_v1/models.json'):
    if type(data) is not dict or set(data)!={'sources','artifacts'}:raise ValueError('closed partial-cut decoder manifest')
    if type(data['sources']) is not dict or set(data['sources'])!=required_sources():raise ValueError('complete exact partial-cut decoder source protocol')
    if type(data['artifacts']) is not dict or set(data['artifacts'])!={artifact}:raise ValueError('exact partial-cut decoder artifacts')
    for name,digest in {**data['sources'],**data['artifacts']}.items():
        if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:raise ValueError('source/artifact SHA: '+name)

def main():
    base=ROOT/'certificates/partial_cut_decoders_v1';data=read_json(base/'models.json')
    audit(data);check_manifest(read_json(base/'manifest.json'))
    changes=mutation_checks(data['decoder_family']);guards=parser_and_baseline_guards(data['decoder_family'])
    print(f'PASS: finite original partial-cut decoders; {len(required_sources())} sources; 37 scientific +9 parser/baseline guards; all-n authority remains separate.')
if __name__=='__main__':main()
