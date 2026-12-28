#!/usr/bin/env python3
"""Check finite native-code growth, actual early loss and a faulty decoder."""
import argparse
import json
from pathlib import Path

from check_cech_models import (
    ROOT, SOURCE_PATHS, SCOPE, closed_record, require, check_scope, read_json, check_manifest,
)
from check_island_growth_core import audit as audit_native

BASE = ROOT / 'certificates/island_growth_v1'


def audit(payload):
    closed_record(payload, {'schema', 'native_code', 'scope'}, 'island growth bundle')
    require(type(payload['schema']) is str and payload['schema'] == 'finite-island-growth-v1',
            'island growth outer schema')
    check_scope(payload['scope'])
    return audit_native(payload['native_code'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--models', type=Path, default=BASE/'models.json')
    parser.add_argument('--manifest', type=Path, default=BASE/'manifest.json')
    args = parser.parse_args()
    counts = audit(read_json(args.models))
    require(args.models.resolve() == (BASE/'models.json').resolve(), 'manifest-bound island model path')
    check_manifest(read_json(args.manifest), 'certificates/island_growth_v1/models.json')
    print('PASS: independent full-matrix native-code growth, early collision and faulty-decoder controls; '
          f'{len(SOURCE_PATHS)} current sources; '+json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
