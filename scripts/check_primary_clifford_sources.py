#!/usr/bin/env python3
"""Check canonical numerical ownership and the exact proper17/91/85 proof gate."""
import argparse
import json
from primary_clifford.source_protocol import check_sources


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--sources-only',action='store_true',help='Prebuild source mode; never proof acceptance.')
    options=parser.parse_args()
    print(json.dumps(check_sources(sources_only=options.sources_only),sort_keys=True))


if __name__=='__main__':main()
