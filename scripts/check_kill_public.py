#!/usr/bin/env python3
"""Replay the five finite paired controls using their original input contract."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

import check_kill_expected as forecast
import check_kill_tests as scientific
from check_synthesis_oracle_core import read_json


ROOT = Path(__file__).resolve().parents[1]
PUBLIC_CONTRACT = Path('certificates/kill_tests_v1/inputs_and_expectations.json')
FREEZE_SHA = '24cec83c2982dfd5d5c3b8b43af831f7ddf59dbfd22d3653258186c9377f5111'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('claim', choices=('science', 'forecast'))
    args = parser.parse_args()
    path = ROOT / PUBLIC_CONTRACT
    scientific.require(sha256(path.read_bytes()).hexdigest() == scientific.CONTRACT_SHA256,
                       'unchanged original finite source and expectation contract')
    contract = read_json(path)
    packet = read_json(ROOT / scientific.MODEL)
    if args.claim == 'science':
        result = scientific.check_payload(packet, contract, FREEZE_SHA)
    else:
        scientific.same(packet['contract'], dict(path=scientific.CONTRACT, sha256=scientific.CONTRACT_SHA256),
                        'same input contract for both control checks')
        result = forecast.check_expected(packet, contract)
    print(json.dumps(dict(status='PASS', **result), sort_keys=True))


if __name__ == '__main__':
    main()
