"""T8 certificate coverage, resource semantics and finite-scope boundaries."""
import ast
import importlib
import json
import sys
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
CHECK=importlib.import_module('check_t8_sweep_models')
BASE=ROOT/'certificates/t8_sweep_v1'
def payload():return json.loads((BASE/'models.json').read_text())
def manifest():return json.loads((BASE/'manifest.json').read_text())

def test_exact_quantum_source_memory_and_sweep_return():
 CHECK.audit(payload())
 CHECK.check_manifest(manifest())

def test_actual_source_channel_and_resource_corruptions_are_rejected():
 # Includes mathematical corruption, rather than just a false completion flag.
 rejected=CHECK.mutation_checks(payload()['closed_decoder'])
 assert len(rejected)>=35

@pytest.mark.parametrize('flag',CHECK.SCOPE)
def test_finite_result_cannot_claim_physical_or_goal_completion(flag):
 d=payload();d['scope'][flag]=True
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.audit(d)

@pytest.mark.parametrize('flag',CHECK.SCOPE)
def test_zero_is_not_a_boolean_scope_certificate(flag):
 d=payload();d['scope'][flag]=0
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.audit(d)

@pytest.mark.parametrize('source',[
 'lean/SixBirdsBH/Decoding/Memory/Positive.lean',
 'lean/SixBirdsBH/Decoding/Memory/Rank.lean',
 'lean/SixBirdsBH/Decoding/Address.lean',
 'lean/SixBirdsBH/Decoding/AddressWitness.lean',
 'lean/SixBirdsBH/Decoding/Sweep.lean',
 'lean/SixBirdsBH/Decoding/Surrogate/CompletionStability.lean',
 'lean/SixBirdsBH/Interior/AtlasTolerance.lean',
 'scripts/check_t8_sweep_core.py',
 'review/exploration/P49_T8_RETURN.lean',
])
def test_actual_proof_and_independent_arithmetic_sources_required(source):
 d=manifest();del d['sources'][source]
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.check_manifest(d)

def test_altered_proof_digest_rejected():
 d=manifest();d['sources']['lean/SixBirdsBH/Decoding/Memory/Bound.lean']='0'*64
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.check_manifest(d)

def test_undeclared_scientific_conclusion_rejected():
 d=payload();d['coherent_gravitational_decoder']=True
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.audit(d)

def test_duplicate_json_claim_rejected(tmp_path):
 p=tmp_path/'duplicate.json';p.write_text('{"scope":false,"scope":true}')
 with pytest.raises((ValueError,TypeError,AssertionError)):CHECK.read_json(p)

def test_independent_numerical_authority_has_no_producer_or_sympy_import():
 tree=ast.parse((ROOT/'scripts/check_t8_sweep_core.py').read_text())
 for n in ast.walk(tree):
  if isinstance(n,ast.Import):names=[x.name for x in n.names]
  elif isinstance(n,ast.ImportFrom):names=[n.module or '']
  else:continue
  assert all('sympy' not in s and 'six_birds_bh' not in s and 'P49_T8_MODELS' not in s for s in names)
