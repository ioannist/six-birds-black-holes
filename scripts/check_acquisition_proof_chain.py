#!/usr/bin/env python3
"""Run the unchanged joint chain plus the actual proper acquisition guard.

Candidate for scripts/check_acquisition_proof_chain.py. No execution or global
registration is authorized by creating this source. The primary numerical gate,
Theory import gate and global axiom audit remain independent duties.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
SELF = 'scripts/check_acquisition_proof_chain.py'
JOINT = 'scripts/check_joint_proof_chain.py'
JOINT_SHA = '928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b'
ACQUISITION = 'scripts/check_native_acquisition_sources.py'
ACQUISITION_SHA = '2139d729f28d162b00b40ab39d31c960a2eff72b82718e288466b2f59c25e47f'
TOOL = 3
TOOL_NAME = 'six-birds-native-acquisition'
COUNTS = {'modules': 166, 'roots': 1006, 'documentary_artifacts': 830}


def require(value, message):
    if not value:
        raise ValueError(message)


def source(name):
    require(type(name) is str and name and not Path(name).is_absolute()
            and str(Path(name)) == name and '..' not in Path(name).parts
            and '.lake' not in Path(name).parts, 'repository source/evidence path')
    p = ROOT/name
    require(p.resolve() == p and p.is_file(), 'actual repository source '+name)
    return p


def digest(name):
    return hashlib.sha256(source(name).read_bytes()).hexdigest()


def load(name, expected):
    require(digest(name) == expected, 'frozen guard source '+name)
    spec = importlib.util.spec_from_file_location('p248_'+Path(name).stem, source(name))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def observe_acquisition(guard):
    """One actual check_sources(True), with a checked full proper return."""
    require(hasattr(sys, 'monitoring') and sys.getprofile() is None,
            'local CPython observation without overwriting a profiler')
    monitor = sys.monitoring
    require(monitor.get_tool(TOOL) is None, 'acquisition monitor slot free')
    filename = str(source(ACQUISITION))
    calls, returns, errors, tracked = [], [], [], {}

    def target(code):
        return code.co_name == 'check_sources' and code.co_filename == filename

    def on_start(code, _offset):
        if not target(code):
            return monitor.DISABLE
        frame = sys._getframe(1)
        require(frame.f_code is code, 'actual acquisition guard frame')
        tracked[id(code)] = code
        monitor.set_local_events(TOOL, code, monitor.events.PY_RETURN)
        calls.append(frame.f_locals.get('require_proper') is True)

    def on_return(code, _offset, value):
        require(target(code) and id(code) in tracked, 'actual acquisition return frame')
        valid = (type(value) is dict
            and value.get('status') == 'PASS_OWNED_NATIVE_ACQUISITION_SOURCES'
            and type(value.get('module_count')) is int and value['module_count'] == 12
            and type(value.get('curated_root_count')) is int and value['curated_root_count'] == 87
            and value.get('proper_checked') is True and value.get('combined_counts') == COUNTS)
        if valid:
            returns.append(True)
        else:
            errors.append('actual proper acquisition return did not match')

    monitor.use_tool_id(TOOL, TOOL_NAME)
    try:
        monitor.register_callback(TOOL, monitor.events.PY_START, on_start)
        monitor.register_callback(TOOL, monitor.events.PY_RETURN, on_return)
        monitor.set_events(TOOL, monitor.events.PY_START)
        result = guard.check_sources(True)
        require(monitor.get_tool(TOOL) == TOOL_NAME, 'acquisition monitor ownership')
    finally:
        monitor.set_events(TOOL, 0)
        for code in tracked.values():
            monitor.set_local_events(TOOL, code, 0)
        monitor.register_callback(TOOL, monitor.events.PY_START, None)
        monitor.register_callback(TOOL, monitor.events.PY_RETURN, None)
        monitor.free_tool_id(TOOL)
    require(calls == [True] and returns == [True] and not errors,
            'exactly one actual proper=True call and successful return')
    require(sys.getprofile() is None and monitor.get_tool(TOOL) is None,
            'acquisition observer released without changing profiler')
    return result, dict(calls=1, successful_returns=1, require_proper=True,
                        tracked_code_objects=len(tracked), monitor_slot_released=True)


def merge_bindings(bindings, values):
    require(type(values) is dict, 'actual source binding map')
    for name, h in values.items():
        require(type(h) is str and len(h) == 64 and digest(name) == h,
                'fresh pre/post source binding '+name)
        require(name not in bindings or bindings[name] == h, 'stable actual source '+name)
        bindings[name] = h


def freeze_inputs(joint, acquisition, code_before):
    # Metadata reconstruction only. This is NOT a substitute for either actual
    # full guard phase below. Freeze all consumed proper/raw/input evidence now.
    bindings = dict(code_before)
    selection = acquisition.validate_selection()
    merge_bindings(bindings, selection['frozen_evidence'])
    merge_bindings(bindings, selection['owned_Lean_source_closure'])
    for name in (acquisition.SELECTION, acquisition.PROMOTION, acquisition.STAGE,
                 acquisition.SELF, acquisition.MONITOR):
        merge_bindings(bindings, {name: digest(name)})
    # Old guard source code is frozen before the new phase as well.
    paths = set(joint.literal_table(joint.EXTENDED, 13)) | {
        joint.EXTENDED, joint.LEGACY, joint.OBSERVER, joint.PROTOCOL,
        joint.GEOMETRIC, joint.AMBIGUITY, joint.MARGINS}
    merge_bindings(bindings, {name: digest(name) for name in paths})
    old = joint.proper_union(joint.AMBIGUITY, joint.AMBIGUITY_SHA, bindings)
    descriptor = joint.own_descriptor(acquisition.PROMOTION, acquisition.BUILD,
                                     acquisition.SELECTION, 12, 87)
    new = joint.packet(descriptor, bindings)
    build = joint.json_record(acquisition.BUILD, bindings)
    merge_bindings(bindings, build['frozen_source_bindings'])
    merge_bindings(bindings, build['before_run_snapshots'])
    require(joint.count(old) == {'modules': 154, 'roots': 919, 'documentary_artifacts': 770},
            'pre-run actual old qualified metadata')
    require(joint.count(new) == {'modules': 12, 'roots': 87, 'documentary_artifacts': 60},
            'pre-run actual new qualified metadata')
    require(not set(old['owners']).intersection(new['owners'])
            and not set(old['roots']).intersection(new['roots']), 'pre-run disjoint owners/roots')
    union = joint.combine([old, new])
    require(joint.count(union) == COUNTS, 'pre-run actual qualified union')
    require(all(digest(name) == h for name, h in bindings.items()), 'fresh complete pre-run evidence')
    return union, bindings


def check():
    joint = load(JOINT, JOINT_SHA)
    acquisition = load(ACQUISITION, ACQUISITION_SHA)
    before = {SELF: digest(SELF), JOINT: JOINT_SHA, ACQUISITION: ACQUISITION_SHA}
    # This genuinely runs the full new proper guard and freezes its evidence.
    # Slot3 is released before the old joint wrapper takes slot4.
    qualified_before, bindings = freeze_inputs(joint, acquisition, before)
    new, observed = observe_acquisition(acquisition)
    merge_bindings(bindings, new['source_sha256'])
    # Two genuine old 15-guard branches; nothing is replaced by new's base data.
    old = joint.check()
    require(old['status'] == 'PASS_JOINT_MONITORED_PROOF_SOURCE_CHAIN'
            and old['actual_guard_calls_total'] == 30 and old['distinct_guard_paths'] == 16
            and old['predecessor_success_cache_used'] is False, 'actual unchanged old chain')
    require(joint.count(old['qualified_proper_union'])
            == {'modules': 154, 'roots': 919, 'documentary_artifacts': 770}, 'actual old qualified union')
    for name, h in old['source_sha256'].items():
        require(name not in bindings or bindings[name] == h, 'same actual source across phases')
        bindings[name] = h
    descriptor = joint.own_descriptor(acquisition.PROMOTION, acquisition.BUILD,
                                     acquisition.SELECTION, 12, 87)
    owned = joint.packet(descriptor, bindings)
    require(not set(owned['owners']).intersection(old['qualified_proper_union']['owners'])
            and not set(owned['roots']).intersection(old['qualified_proper_union']['roots']),
            'new owners and roots disjoint from actual old union')
    union = joint.combine([old['qualified_proper_union'], owned])
    require(joint.count(union) == new['combined_counts'] == COUNTS, 'actual complete qualified union')
    require(union == qualified_before, 'same actual qualified union before and after ALL full guard phases')
    for name, h in before.items():
        require(name not in bindings or bindings[name] == h, 'same wrapper sources')
        bindings[name] = h
    require(all(digest(name) == h for name, h in bindings.items()),
            'all actual source/evidence bindings stable after both phases')
    return dict(status='PASS_ACQUISITION_MONITORED_PROOF_SOURCE_CHAIN',
        combined_counts=COUNTS, qualified_proper_union=union,
        acquisition_observation=observed, acquisition_result=new, joint_result=old,
        actual_guard_calls_total=31, distinct_guard_paths=17,
        P119_required_proper_calls=old['P119_required_proper_calls'],
        P119_successful_proper_returns=old['P119_successful_proper_returns'],
        source_sha256=bindings, old_wrapper_implementation_unchanged=True,
        source_evidence_frozen_before_all_full_guards=True, qualified_union_unchanged_across_all_full_guards=True,
        predecessor_success_cache_used=False, primary_numerical_source_check_included=False,
        global_Theory_import_or_axiom_audit_performed=False,
        scientific_reconstruction_performed=False, full_goal_complete=False)


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
