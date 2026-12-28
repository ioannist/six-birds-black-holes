#!/usr/bin/env python3
"""Independently check finite T8 arithmetic and the exact source protocol."""
import hashlib
import json
from pathlib import Path
from check_t8_sweep_core import audit as core_audit,mutation_checks
ROOT=Path(__file__).resolve().parents[1]
SCOPE=('certificate_alone_full_T8','physical_geometric_foliation',
 'existing_decoder_language_coverage','full_hardware_peak_optimality','full_goal_complete')
NONPROOF_SOURCES=(
 'src/six_birds_bh/t8_sweep.py','scripts/run_t8_sweep_models.py',
 'scripts/check_t8_sweep_models.py','scripts/check_t8_sweep_core.py',
 'scripts/check_t8_sources.py','tests/test_t8_sweep_models.py',
 'docs/sources/P49_PROMOTION.json','docs/sources/P49_T8_TOY_CONSTRUCTION.json',
 'docs/sources/P49_T8_CHECKER_CONSTRUCTION.json',
 'review/exploration/P49_T8_MODELS.py','review/exploration/P49_T8_AUDIT.py',
 'review/exploration/P49_SOURCE_SELECTION.json','review/exploration/P49_SOURCE_CHECK.json',
 'review/exploration/P49_PROOF_POSTCHECK.py','review/exploration/P49_PROOF_POSTCHECK.json',
)

def audit(data):
 if not isinstance(data,dict) or set(data)!={'schema','closed_decoder','scope'}:raise ValueError('closed T8 outer schema')
 if data['schema']!='finite-t8-charged-memory-sweep-v1':raise ValueError('T8 schema version')
 s=data['scope']
 if not isinstance(s,dict) or set(s)!=set(SCOPE) or any(type(s[k]) is not bool or s[k] for k in SCOPE):
  raise ValueError('finite T8 scope overclaim')
 return core_audit(data['closed_decoder'])

def required_sources():
 m=json.loads((ROOT/'docs/sources/P49_PROMOTION.json').read_text())
 s=json.loads((ROOT/'review/exploration/P49_SOURCE_SELECTION.json').read_text())
 if len(m['files'])!=17 or len(s['modules'])!=10:raise ValueError('proof/source coverage')
 names=set(NONPROOF_SOURCES)
 names.update(r['target'] for r in m['files'])
 names.update(r['source'] for r in m['files'] if r['kind']=='proof_leaf')
 names.update(r[k] for r in s['modules'] for k in ['raw','compiled'])
 names.update(r['owner'] for r in m['existing_atlas_owners_reused'])
 if len(names)!=65:raise ValueError('complete 65-source protocol')
 return names

def check_manifest(data,artifact='certificates/t8_sweep_v1/models.json'):
 if not isinstance(data,dict) or set(data)!={'sources','artifacts'}:raise ValueError('closed manifest schema')
 if not isinstance(data['sources'],dict) or set(data['sources'])!=required_sources():raise ValueError('exact T8 source coverage')
 if not isinstance(data['artifacts'],dict) or set(data['artifacts'])!={artifact}:raise ValueError('exact artifact coverage')
 for name,digest in {**data['sources'],**data['artifacts']}.items():
  if type(digest) is not str or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:raise ValueError('source/artifact hash: '+name)

def reject_duplicates(pairs):
 out={}
 for key,value in pairs:
  if key in out:raise ValueError('duplicate JSON claim: '+key)
  out[key]=value
 return out

def read_json(path):
 with Path(path).open() as f:return json.load(f,object_pairs_hook=reject_duplicates)

def main():
 base=ROOT/'certificates/t8_sweep_v1';data=read_json(base/'models.json')
 report=audit(data);check_manifest(read_json(base/'manifest.json'))
 mutations=mutation_checks(data['closed_decoder'])
 print('PASS: exact T8 source/channel/memory/sweep reconstruction; complete65source manifest; '+str(len(mutations))+' corrupted certificates rejected.',flush=True)
if __name__=='__main__':main()
