#!/usr/bin/env python3
"""Generate exact finite T8 instances with complete source/proof bindings."""
import hashlib
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.t8_sweep import produce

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

def source_paths():
 m=json.loads((ROOT/'docs/sources/P49_PROMOTION.json').read_text())
 s=json.loads((ROOT/'review/exploration/P49_SOURCE_SELECTION.json').read_text())
 assert len(m['files'])==17 and len(s['modules'])==10
 names=set(NONPROOF_SOURCES)
 names.update(r['target'] for r in m['files'])
 names.update(r['source'] for r in m['files'] if r['kind']=='proof_leaf')
 names.update(r[k] for r in s['modules'] for k in ['raw','compiled'])
 names.update(r['owner'] for r in m['existing_atlas_owners_reused'])
 assert len(names)==65,len(names)
 for name in names:
  if not (ROOT/name).is_file():raise FileNotFoundError(name)
 return sorted(names)

def main():
 names=source_paths()
 data={'schema':'finite-t8-charged-memory-sweep-v1','closed_decoder':produce(),
  'scope':{'certificate_alone_full_T8':False,'physical_geometric_foliation':False,
   'existing_decoder_language_coverage':False,'full_hardware_peak_optimality':False,
   'full_goal_complete':False}}
 base=ROOT/'certificates/t8_sweep_v1';base.mkdir(parents=True,exist_ok=True)
 target=base/'models.json';target.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 manifest={'sources':{n:sha(ROOT/n) for n in names},'artifacts':{str(target.relative_to(ROOT)):sha(target)}}
 (base/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
 print('Generated exact finite T8 source, complete lookup, charged-memory and operational-sweep certificates.',flush=True)
if __name__=='__main__':main()
