#!/usr/bin/env python3
"""Reconstruct the finite shell sign controls and their original quantum source."""

import json
from pathlib import Path

import check_shells
import check_temperature_sign
from check_synthesis_oracle_core import read_json


ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'certificates/independent_shells_v1.json'
SIGN = 'certificates/temperature_sign_v1.json'


def main():
    data = read_json(ROOT / SIGN)
    check_temperature_sign.need(data['parent_certificate'] == SOURCE, 'original quantum shell source')
    source = check_shells.verify(read_json(ROOT / SOURCE))
    result = check_temperature_sign.verify(data)
    result['quantum_shell_source'] = source
    result['rejected_corruptions'] = check_temperature_sign.corruptions(data)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
