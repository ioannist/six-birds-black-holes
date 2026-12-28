#!/usr/bin/env python3
"""Typed finite synthesis-oracle certificate and exact source protocol."""
import hashlib
from pathlib import Path
from check_synthesis_oracle_core import audit as core_audit, mutation_checks, parser_and_baseline_controls, read_json

ROOT=Path(__file__).resolve().parents[1]
SCOPE=('certificate_alone_full_C4','quantum_or_randomized_query_bound',
       'decoder_execution_lower_bound','internal_oracle_runtime_bound','full_goal_complete')
UPSTREAM=('Basic','Language/Contracts','Language/Model','Oracle/Contracts','Oracle/Basic',
          'Oracle/DecisionTree','Search/FiniteWitness','Search/OR')
NONPROOF_SOURCES=(
 'src/six_birds_bh/synthesis_oracle.py','scripts/run_synthesis_oracle_models.py',
 'scripts/check_synthesis_oracle_core.py','scripts/check_synthesis_oracle_models.py',
 'scripts/check_synthesis_oracle_sources.py','tests/test_synthesis_oracle_models.py',
 'docs/sources/P53_ORACLE_TOY_CONSTRUCTION.json','docs/sources/P53_ORACLE_CHECKER_CONSTRUCTION.json',
 'docs/sources/P53_PROMOTION.json','review/execution/P53_STAGE.py',
 'review/execution/P53_OWNED_BUILD_CHECK.json',
 'review/exploration/P53_ORACLE_MODELS.py','review/exploration/P53_ORACLE_MODELS.json',
 'review/exploration/P53_ORACLE_AUDIT.py','review/exploration/P53_ORACLE_AUDIT.json',
 'review/exploration/P53_ORACLE_TREE_CHECK.json','review/exploration/P53_ORACLE_NATIVE_CHECK.json',
 'review/exploration/P53_SOURCE_SELECTION.json','review/exploration/P53_SOURCE_CHECK.json',
 'review/exploration/P53_ORACLE_PACKET_CHECKPOINT.json','review/exploration/P53_ORACLE_SCOUT.md',
 'review/exploration/P53_ROOT_PROOF_CHECK.py','review/exploration/P53_ROOT_PROOF_CHECK.json',
 'review/P53_ORACLE_PROOF_REVIEW.md','review/P53_ORACLE_MODEL_REVIEW.md',
 'review/exploration/P53_SOURCE/PRIMARY_RGAT5.tex',
 'lean/SixBirdsBH/Decoding/Counting.lean','lean/SixBirdsBH/Decoding/Counting/Core.lean',
 'lean/SixBirdsBH/Decoding/Counting/NativeZero.lean','lean/SixBirdsBH/Decoding/Counting/Source.lean',
 'lean/SixBirdsBH/Decoding/Counting/Readout.lean','proposal_black_holes_six_birds/FINAL_PROPOSAL.md',
)

def expected_pairs():
    pairs={f'review/exploration/P53_SOURCE/ResourceAccessibility/{p}.lean':
           f'lean/SixBirdsBH/Decoding/OracleSource/{p}.lean' for p in UPSTREAM}
    pairs.update({'review/exploration/P53_ORACLE_TREE.lean':'lean/SixBirdsBH/Decoding/OracleQueries.lean',
                  'review/exploration/P53_ORACLE_NATIVE.lean':'lean/SixBirdsBH/Decoding/SynthesisOracle.lean'})
    return pairs

def required_sources():
    promotion=read_json(ROOT/'docs/sources/P53_PROMOTION.json')
    if type(promotion['files']) is not list or len(promotion['files'])!=10 or {r['source']:r['target'] for r in promotion['files']}!=expected_pairs():
        raise ValueError('exact ten raw/owned source pairs')
    return set(NONPROOF_SOURCES)|set(expected_pairs())|set(expected_pairs().values())

def audit(data):
    if type(data) is not dict or set(data)!={'schema','oracle_family','scope'}:
        raise ValueError('closed synthesis-oracle wrapper')
    if type(data['schema']) is not str or data['schema']!='finite-synthesis-oracle-v1':
        raise ValueError('synthesis-oracle wrapper version')
    scope=data['scope']
    if type(scope) is not dict or set(scope)!=set(SCOPE) or any(type(scope[k]) is not bool or scope[k] for k in SCOPE):
        raise ValueError('synthesis oracle scope flags must be typed false')
    return core_audit(data['oracle_family'])

def check_manifest(data,artifact='certificates/synthesis_oracle_v1/models.json'):
    if type(data) is not dict or set(data)!={'sources','artifacts'}:
        raise ValueError('closed synthesis oracle manifest')
    if type(data['sources']) is not dict or set(data['sources'])!=required_sources():
        raise ValueError('complete exact synthesis oracle source protocol')
    if type(data['artifacts']) is not dict or set(data['artifacts'])!={artifact}:
        raise ValueError('exact synthesis oracle artifact coverage')
    for name,digest in {**data['sources'],**data['artifacts']}.items():
        if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('source/artifact hash: '+name)

def main():
    base=ROOT/'certificates/synthesis_oracle_v1';data=read_json(base/'models.json')
    audit(data);check_manifest(read_json(base/'manifest.json'))
    mutations=mutation_checks(data['oracle_family']);guards=parser_and_baseline_controls(data['oracle_family'])
    print(f'PASS: actual source/code synthesis oracle; {len(required_sources())} bound sources; {len(mutations)} corruptions +{len(guards)} parser/baseline guards.')

if __name__=='__main__':main()
