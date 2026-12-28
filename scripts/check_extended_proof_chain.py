#!/usr/bin/env python3
"""Run the unchanged full proof guards through the averaged-island cohort.

Observes actual calls and successful returns. It stores no predecessor PASS.
The primary numerical-source validator remains independently mandatory.
"""
from pathlib import Path
import ast
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
OBSERVER = 'scripts/observe_proof_chain.py'
OBSERVER_SHA = '955bc4627ae6312fd9568aeae455bd36322002a22c999b317a2b98ac6a6bb8f9'
LEGACY = 'scripts/check_current_proof_chain.py'
LEGACY_SHA = '46701c2e2c1e57416d9b485b75b1712b7068fec60f6e5993b4c15d138f791418'
TOP = 'scripts/check_averaged_island_sources.py'
TOP_SHA = '3b9a1ad5e22a8d658d69a6a816debb80e2c8500b699e90468fec393d056129f1'
EXPECTED = {
    'scripts/check_uniform_channel_sources.py': ('PASS_OWNED_UNIFORM_CHANNEL_SOURCES', 21, 116),
    'scripts/check_packed_frame_sources.py': ('PASS_OWNED_PACKED_FRAME_SOURCES', 27, 154),
    'scripts/check_final_channel_sources.py': ('PASS_OWNED_FINAL_CHANNEL_SOURCES', 32, 186),
    'scripts/check_quantum_prefix_sources.py': ('PASS_OWNED_QUANTUM_PREFIX_SOURCES', 42, 240),
    'scripts/check_uniform_purity_sources.py': ('PASS_OWNED_UNIFORM_PURITY_SOURCES', 57, 318),
    'scripts/check_early_classical_sources.py': ('PASS_OWNED_EARLY_CLASSICAL_SOURCES', 72, 406),
    'scripts/check_saturation_sources.py': ('PASS_OWNED_SATURATION_SOURCES', 75, 425),
    'scripts/check_input_kernel_sources.py': ('PASS_OWNED_INPUT_KERNEL_SOURCES', 82, 475),
    'scripts/check_recovery_failure_sources.py': ('PASS_OWNED_RECOVERY_FAILURE_SOURCES', 90, 519),
    'scripts/check_recovery_time_sources.py': ('PASS_OWNED_RECOVERY_TIME_SOURCES', 102, 567),
    'scripts/check_entropy_conditional_sources.py': ('PASS_OWNED_ENTROPY_CONDITIONAL_SOURCES', 107, 607),
    'scripts/check_regularized_island_sources.py': ('PASS_OWNED_REGULARIZED_ISLAND_SOURCES', 112, 632),
    TOP: ('PASS_OWNED_AVERAGED_ISLAND_SOURCES', 115, 661),
}


def pinned(name, digest):
    path = ROOT / name
    if path.resolve() != path or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError('frozen owned observer/guard: ' + name)
    return path


def check():
    # Read the historical expectation table as syntax/data. Do not execute
    # its older global profiler. Every one of its guards still runs below.
    tree = ast.parse(pinned(LEGACY, LEGACY_SHA).read_text())
    definitions = {n.targets[0].id: n.value for n in tree.body
                   if isinstance(n, ast.Assign) and len(n.targets) == 1
                   and isinstance(n.targets[0], ast.Name)}
    prior_top = ast.literal_eval(definitions['TOP'])
    old = definitions['EXPECTED']
    if not isinstance(old, ast.Dict):
        raise ValueError('historical literal guard table')
    prior = {(prior_top if isinstance(k, ast.Name) and k.id == 'TOP' else ast.literal_eval(k)):
             ast.literal_eval(v) for k, v in zip(old.keys, old.values)}
    if len(prior) != 10 or any(EXPECTED.get(n) != value for n, value in prior.items()):
        raise ValueError('every historical full guard and result must be retained')
    path = pinned(OBSERVER, OBSERVER_SHA)
    spec = importlib.util.spec_from_file_location('extended_full_chain_observer', path)
    observer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(observer)
    result = observer.run(TOP, TOP_SHA, EXPECTED)
    pinned(OBSERVER, OBSERVER_SHA)
    pinned(LEGACY, LEGACY_SHA)
    if result['canonical_result']['combined_modules'] != 115 or result['canonical_result']['combined_roots'] != 661:
        raise ValueError('complete extended proper cohort')
    return dict(result, extended_wrapper='thirteen unchanged full guards through P204',
                historical_observer_source_retained=True,
                historical_guard_expectations_retained=len(prior),
                observer_sha256=OBSERVER_SHA, historical_observer_sha256=LEGACY_SHA)


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
