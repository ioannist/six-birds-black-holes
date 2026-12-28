"""Explicit historical payload view and actual canonical generation provenance.

This module imports no producer or numerical helper. Legacy payload metadata
names an archived recipe; the separate owned manifest names the real executable.
"""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parents[2]
ARCHIVE=ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_PROTOCOL'
PRODUCER='scripts/primary_clifford/producer.py'
ARTIFACT='certificates/primary_clifford_v1/models.json'
MANIFEST='certificates/primary_clifford_v1/manifest.json'
ROLE='historical_raw_recipe_snapshot'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def historical_header():
    with (ARCHIVE/'HISTORICAL_HEADER.json').open() as stream:
        value=json.load(stream)
    if type(value) is not dict or set(value)!={'schema','metadata','scope'}:
        raise ValueError('closed historical header archive')
    return value


def historical_recipe_view(payload):
    """Replace only owner metadata, explicitly, preserving all science/scope."""
    header=historical_header()
    if type(payload) is not dict or set(payload)!={'schema','metadata','scope','groups',
                                                  'fixtures','matrix_pool','access_pool','controls'}:
        raise ValueError('closed primary payload')
    if payload['schema']!=header['schema'] or payload['scope']!=header['scope']:
        raise ValueError('adapter cannot conceal a changed schema or scope')
    result=dict(payload)
    result['metadata']=header['metadata']
    return result


def make_manifest(artifact=ARTIFACT):
    from . import source_protocol
    sources=source_protocol.required_sources(require_proper=True)
    legacy=historical_header()['metadata']
    return dict(schema='owned-primary-clifford-manifest-v1',payload_metadata_role=ROLE,
        canonical_reproducer=dict(source=PRODUCER,source_sha256=sha(ROOT/PRODUCER),
            module='primary_clifford.producer',function='produce',
            adapter='primary_clifford.provenance.historical_recipe_view',
            command=['python3','-B','scripts/run_primary_clifford_models.py']),
        historical_raw_recipe=dict(source=legacy['producer'],source_sha256=legacy['producer_sha256'],
            executed_by_canonical_generator=False),
        sources={name:sha(ROOT/name) for name in sorted(sources)},
        artifacts={artifact:sha(ROOT/artifact)},
        scope=dict(full_checkpoint_complete=False,general_A4_complete=False,
                   all_size_uniform_sampler=False,general_ranklaw_complete=False,
                   full_goal_complete=False))


def check_manifest(value,artifact=ARTIFACT):
    if type(value) is not dict or set(value)!={'schema','payload_metadata_role','canonical_reproducer',
        'historical_raw_recipe','sources','artifacts','scope'}:
        raise ValueError('closed canonical primary provenance manifest')
    # All current source/owner/proper-proof bindings are independently rebuilt.
    expected=make_manifest(artifact)
    from .group_reference import compare
    compare(value,expected,'$manifest')
