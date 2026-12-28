#!/usr/bin/env python3
"""Run independent finite-model computations on the public certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

import check_cech_models as cech
import check_horizon_protocol_models as horizon_protocol
import check_horizon_receipt_models as horizon_receipts
import check_interior_models as interior
import check_island_growth_models as island_growth
import check_page_cut_models as page_cut
import check_singularity_models as singularity
import check_thermal_packaging_models as thermal_packaging
from check_synthesis_oracle_core import read_json


ROOT = Path(__file__).resolve().parents[1]


def check_interior(payload):
    # Keep the original public producer binding alongside the reconstruction.
    producer = ROOT / 'src/six_birds_bh/interior.py'
    interior.need(payload['source_sha256'] == sha256(producer.read_bytes()).hexdigest(), 'model source binding')
    return interior.check_payload(payload)


REPLAYS = {
    'cech': ('cech_v1', cech.audit),
    'horizon-protocol': ('horizon_protocol_v1', horizon_protocol.check_payload),
    'horizon-receipts': ('horizon_receipts_v1', horizon_receipts.check_payload),
    'interior': ('interior_v1', check_interior),
    'island-growth': ('island_growth_v1', island_growth.audit),
    'page-cut': ('page_cut_v1', page_cut.check_payload),
    'singularity': ('singularity_v1', singularity.check_payload),
    'thermal-packaging': ('thermal_packaging_v1', thermal_packaging.check_payload),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('claim', choices=REPLAYS)
    args = parser.parse_args()
    folder, audit = REPLAYS[args.claim]
    result = audit(read_json(ROOT / 'certificates' / folder / 'models.json'))
    print(json.dumps(dict(status='PASS', **result), sort_keys=True))


if __name__ == '__main__':
    main()
