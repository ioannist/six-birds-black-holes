#!/usr/bin/env python3
"""Generate a fresh owned reconstruction in the explicitly historical P92 view."""
from pathlib import Path
import json
from primary_clifford import producer,provenance,source_protocol

ROOT=Path(__file__).resolve().parents[1]


def main():
    source_protocol.check_sources()
    payload=provenance.historical_recipe_view(producer.produce())
    target=ROOT/provenance.ARTIFACT
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(json.dumps(payload,sort_keys=True,separators=(',',':'))+'\n')
    manifest=provenance.make_manifest()
    (ROOT/provenance.MANIFEST).write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print('Generated owned tiny primary Clifford artifact; payload header is historical recipe data, actual producer is in manifest.')


if __name__=='__main__':main()
