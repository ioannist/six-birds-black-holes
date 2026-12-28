#!/usr/bin/env python3
"""Fresh independent owned full tiny audit and all117 scientific/parser guards."""
from pathlib import Path
import json
from primary_clifford import audit,provenance,source_protocol

ROOT=Path(__file__).resolve().parents[1]


def main():
    source_protocol.check_sources()
    payload=audit.scientific_file(ROOT/provenance.ARTIFACT)
    manifest=source_protocol.read(provenance.MANIFEST)
    provenance.check_manifest(manifest)
    rejected=audit.corruption_checks(payload)
    families={row['family'] for row in rejected}
    if len(rejected)!=117 or len(families)!=30:
        raise ValueError('complete112scientific+5parser/30family guard return')
    print(json.dumps(dict(status='PASS_OWNED_FULL_TINY_NUMERICAL_AUDIT',
        rejected_corruptions=len(rejected),contract_families=len(families),
        fresh_independent_reconstruction=True,payload_metadata_role=provenance.ROLE,
        general_A4_complete=False,all_size_uniform_sampler=False,full_goal_complete=False),sort_keys=True))


if __name__=='__main__':main()
