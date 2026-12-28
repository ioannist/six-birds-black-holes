"""Exact closed metadata/scope component for the joined independent P92 audit."""
from pathlib import Path
import ast
import hashlib
import json
from . import group_reference as a

ROOT = Path(__file__).resolve().parents[2]
B = ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_PROTOCOL'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected_header():
    contract = json.loads((B/'P92_UNIFORM_CLIFFORD_SCHEMA_CONTRACT.json').read_text())
    paths = contract['expected_metadata_source_paths']
    assert len(paths) == len(set(paths)) == contract['metadata_source_paths_count'] == 19
    for name, sha in dict(contract['addon_bindings'], **contract['frozen_protocol']).items():
        assert digest(ROOT/name) == sha, name
    hashes = {name: digest(ROOT/name) for name in paths}
    reuse = dict(path='src/six_birds_bh/stabilizer.py',
                 declarations=['Pauli', 'StabilizerState', 'binary_rank'],
                 mode='read_only_numerical_import',
                 changes='none; producer constructs original sources and projectors independently of old ensemble/recovery producers',
                 sha256=hashes['src/six_birds_bh/stabilizer.py'])
    metadata = dict(
        allowed_reuse=[reuse],
        model_phase='exact_finite_computation; independent_audit_and_formal_normalizer_identification_separate',
        numerical_engine='signed_pauli_group_and_exact_dyadic_source_projectors',
        producer=contract['producer_path'], producer_sha256=hashes[contract['producer_path']],
        protocol='review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.md',
        protocol_manifest='review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.json',
        protocol_manifest_sha256=hashes['review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.json'],
        protocol_sha256=hashes['review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.md'],
        schema_addon=contract['artifact_schema'], schema_addon_sha256=hashes[contract['artifact_schema']],
        schema_notes='review/exploration/P92_UNIFORM_CLIFFORD_SCHEMA_NOTES.md',
        schema_notes_sha256=hashes['review/exploration/P92_UNIFORM_CLIFFORD_SCHEMA_NOTES.md'],
        source_hashes=hashes)
    scope = dict(
        Lean_census_theorem_claim=False,
        all_known_schedules_share_one_unknown_schedule_decoder=False,
        all_n_uniform_sampler=False,
        formation_purifier_inaccessible=True,
        full_goal_complete=False,
        general_A4_complete=False,
        general_P2_rank_distribution_complete=False,
        general_python_interpreter_proof=False,
        hidden_schedule_true_law_loss_assumed_zero=False,
        independent_per_step_uniform_projective_draws=True,
        known_and_hidden_schedule_hosts_distinct=True,
        mandatory_terminal_absorption=True,
        native_runtime_optimality=False,
        physical_Hawking_or_gravity_claim=False,
        state_orbit_measure_substituted=False,
        tiny_n_le_two_only=True)
    return dict(schema=contract['artifact_schema_id'], metadata=metadata, scope=scope)


def producer_import_boundary():
    # Static import evidence complements source pins; it is not an interpreter
    # correctness theorem and the producer is never executed/imported here.
    tree = ast.parse((ROOT/'scripts/primary_clifford/producer.py').read_text())
    permitted = {'collections', 'fractions', 'itertools', 'math', 'pathlib',
                 'argparse', 'hashlib', 'json', 'sys', 'jsonschema'}
    packed = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            assert all(x.name in permitted for x in node.names), ast.unparse(node)
        elif isinstance(node, ast.ImportFrom):
            if node.module == 'six_birds_bh.stabilizer':
                packed.append([x.name for x in node.names])
            else:
                assert node.module in permitted and node.level == 0, ast.unparse(node)
    assert packed == [['Pauli', 'StabilizerState', 'binary_rank']]


def audit_header(payload):
    a.need(type(payload) is dict, '$', 'top-level object')
    a.need(set(payload) == {'schema', 'metadata', 'scope', 'groups', 'fixtures',
                           'matrix_pool', 'access_pool', 'controls'}, '$', 'closed top-level fields')
    for key, expected in expected_header().items():
        a.compare(payload[key], expected, '$.'+key)
    producer_import_boundary()
