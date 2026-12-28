#!/usr/bin/env python3
"""Observe real full guard calls/returns with CPython's local event monitor.

This module supplies observation, never cached validation. A caller declares
the exact top guard, its digest and every required predecessor's result. All
guards still execute their unchanged full checks. The primary numerical-source
guard remains a separate duty at the global entry points.
"""
from pathlib import Path
import hashlib
import importlib.util
import sys

ROOT = Path(__file__).resolve().parents[1]
PROTOCOL = 'scripts/primary_clifford/source_protocol.py'
TOOL = 4
TOOL_NAME = 'six-birds-full-proof-chain'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source(name):
    require(type(name) is str and name and not Path(name).is_absolute()
            and '..' not in Path(name).parts and str(Path(name)) == name,
            'relative owned source path')
    path = ROOT / name
    require(path.resolve() == path and path.is_file(), 'exact owned source: ' + name)
    return path


def digest(name):
    return hashlib.sha256(source(name).read_bytes()).hexdigest()


def run(top, top_digest, expected):
    """Run one real full guard and require successful coverage of its chain.

    expected maps repo guard names to (literal status, modules, roots). Code
    objects are tracked by ID: separately reloaded but structurally equal code
    must each have its own local events removed during cleanup.
    """
    require(type(expected) is dict and top in expected, 'declared exact guard cohort')
    require(all(type(n) is str and type(v) is tuple and len(v) == 3
                and type(v[0]) is str and type(v[1]) is int and type(v[2]) is int
                for n, v in expected.items()), 'literal typed guard expectations')
    require(digest(top) == top_digest, 'frozen top full proof guard')
    before = {n: digest(n) for n in [*expected, PROTOCOL]}
    paths = {str(source(n)): n for n in expected}
    protocol_path = str(source(PROTOCOL))
    calls = {n: 0 for n in expected}
    returns = {n: 0 for n in expected}
    proper_calls = 0
    proper_returns = 0
    errors = []
    tracked = {}
    require(hasattr(sys, 'monitoring'), 'CPython local event monitoring is required')
    monitor = sys.monitoring
    require(sys.getprofile() is None, 'an existing Python profiler cannot be overwritten')
    require(monitor.get_tool(TOOL) is None, 'monitor slot is already owned')

    def kind(code):
        if code.co_name == 'check' and code.co_filename in paths:
            return paths[code.co_filename]
        if code.co_name == 'proper_sources' and code.co_filename == protocol_path:
            return PROTOCOL
        return None

    def on_start(code, _offset):
        nonlocal proper_calls
        name = kind(code)
        if name is None:
            return monitor.DISABLE
        frame = sys._getframe(1)
        require(frame.f_code is code, 'actual monitored guard frame')
        tracked[id(code)] = code
        monitor.set_local_events(TOOL, code, monitor.events.PY_RETURN)
        if name == PROTOCOL:
            proper_calls += 1
            if frame.f_locals.get('require') is not True:
                errors.append('P119 proper sources not required')
        else:
            calls[name] += 1
            if frame.f_locals.get('sources_only') is not False:
                errors.append('non-full guard call: ' + name)

    def on_return(code, _offset, value):
        nonlocal proper_returns
        name = kind(code)
        require(name is not None and id(code) in tracked, 'actual tracked return')
        if name == PROTOCOL:
            if type(value) is tuple and len(value) == 2 and value[1] is True:
                proper_returns += 1
            else:
                errors.append('P119 full proper sources did not succeed')
        else:
            status, modules, roots = expected[name]
            if (type(value) is dict and value.get('status') == status
                and type(value.get('combined_modules')) is int
                and value.get('combined_modules') == modules
                and type(value.get('combined_roots')) is int
                and value.get('combined_roots') == roots
                and value.get('new_proper_verified') is True):
                returns[name] += 1
            else:
                errors.append('missing actual full successful return: ' + name)

    # Loading the top source precedes observation as in the original runner;
    # every actual check call, including the top call below, is observed.
    spec = importlib.util.spec_from_file_location('observed_pinned_full_guard', source(top))
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    monitor.use_tool_id(TOOL, TOOL_NAME)
    try:
        monitor.register_callback(TOOL, monitor.events.PY_START, on_start)
        monitor.register_callback(TOOL, monitor.events.PY_RETURN, on_return)
        monitor.set_events(TOOL, monitor.events.PY_START)
        result = guard.check(False)
        require(monitor.get_tool(TOOL) == TOOL_NAME, 'monitor ownership changed during run')
    finally:
        monitor.set_events(TOOL, 0)
        for code in tracked.values():
            monitor.set_local_events(TOOL, code, 0)
        monitor.register_callback(TOOL, monitor.events.PY_START, None)
        monitor.register_callback(TOOL, monitor.events.PY_RETURN, None)
        monitor.free_tool_id(TOOL)
    require(sys.getprofile() is None and monitor.get_tool(TOOL) is None,
            'observation cleanup and profiler preserved')
    require(not errors, 'actual full proof-chain coverage: ' + repr(errors))
    require(all(calls[n] >= 1 and calls[n] == returns[n] for n in expected),
            'every declared predecessor must actually run and succeed')
    require(proper_calls >= 1 and proper_calls == proper_returns,
            'actual required P119 proper-source coverage')
    require({n: digest(n) for n in before} == before, 'guard code changed during validation')
    return dict(status='PASS_MONITORED_FULL_PROOF_CHAIN', canonical_result=result,
                full_guard_calls=calls, full_guard_successful_returns=returns,
                P119_required_proper_calls=proper_calls, P119_successful_proper_returns=proper_returns,
                guard_source_sha256=before, tracked_code_object_count=len(tracked),
                observation='CPython PY_START and target-local PY_RETURN',
                predecessor_success_cache_used=False, monitor_slot_released=True,
                primary_numerical_source_check_included=False,
                scientific_reconstruction_performed=False, full_goal_complete=False)
