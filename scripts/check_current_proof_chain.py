#!/usr/bin/env python3
"""Run the complete pinned proof-source chain once, with actual call coverage.

The independent primary numerical-source guard must run separately. This
validator executes every predecessor's real full check; it caches no PASS.
"""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TOP = 'scripts/check_recovery_time_sources.py'
TOP_SHA = '4f76a3544f51b67f468409be6ec27c9965948b983067b210ea0aaba4d4e85af5'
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
    TOP: ('PASS_OWNED_RECOVERY_TIME_SOURCES', 102, 567),
}
PROTOCOL = 'scripts/primary_clifford/source_protocol.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(name):
    path = ROOT/name
    require(path.resolve() == path and path.is_file(), 'exact owned source path: '+name)
    return path


def digest(name):
    return hashlib.sha256(source(name).read_bytes()).hexdigest()


def check():
    require(digest(TOP) == TOP_SHA, 'frozen current full proof guard')
    paths = {str(source(n)): n for n in EXPECTED}
    protocol_path = str(source(PROTOCOL))
    before = {n: digest(n) for n in [*EXPECTED, PROTOCOL]}
    calls = {n: 0 for n in EXPECTED}
    returns = {n: 0 for n in EXPECTED}
    proper_calls = 0
    proper_returns = 0
    errors = []

    def observe(frame, event, value):
        nonlocal proper_calls, proper_returns
        if frame.f_code.co_name == 'check':
            name = paths.get(frame.f_code.co_filename)
            if name is None:
                return
            if event == 'call':
                calls[name] += 1
                if frame.f_locals.get('sources_only') is not False:
                    errors.append('non-full call: '+name)
            elif event == 'return':
                expected_status, modules, roots = EXPECTED[name]
                if (type(value) is not dict or value.get('status') != expected_status
                    or type(value.get('combined_modules')) is not int
                    or value.get('combined_modules') != modules
                    or type(value.get('combined_roots')) is not int
                    or value.get('combined_roots') != roots
                    or value.get('new_proper_verified') is not True):
                    errors.append('missing actual full successful return: '+name)
                else:
                    returns[name] += 1
        elif frame.f_code.co_name == 'proper_sources' and frame.f_code.co_filename == protocol_path:
            if event == 'call':
                proper_calls += 1
                if frame.f_locals.get('require') is not True:
                    errors.append('P119 proper sources not required')
            elif event == 'return':
                if type(value) is tuple and len(value) == 2 and value[1] is True:
                    proper_returns += 1
                else:
                    errors.append('P119 full proper sources did not succeed')

    spec = importlib.util.spec_from_file_location('current_pinned_proof_guard', source(TOP))
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    require(sys.getprofile() is None, 'an existing Python profiler cannot be overwritten')
    sys.setprofile(observe)
    try:
        result = guard.check(False)
    finally:
        sys.setprofile(None)
    require(not errors, 'actual proof-chain coverage: '+repr(errors))
    require(all(calls[n] >= 1 and calls[n] == returns[n] for n in EXPECTED),
            'every pinned predecessor must actually run and succeed')
    require(proper_calls >= 1 and proper_calls == proper_returns,
            'actual required P119 source/proper gate coverage')
    require({n: digest(n) for n in before} == before, 'guard code changed during validation')
    require(result['combined_modules'] == 102 and result['combined_roots'] == 567,
            'complete current proof cohort')
    return dict(status='PASS_CURRENT_PROOF_SOURCE_CHAIN',
        canonical_result=result, full_guard_calls=calls, full_guard_successful_returns=returns,
        P119_required_proper_calls=proper_calls, P119_successful_proper_returns=proper_returns,
        guard_source_sha256=before, predecessor_success_cache_used=False,
        primary_numerical_source_check_included=False,
        scientific_reconstruction_performed=False, full_goal_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
