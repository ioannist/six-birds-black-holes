#!/usr/bin/env python3
"""Evaluate only after the input/expectation and executable freezes are pinned."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = 'experiments/kill_tests/P5_KILL_INPUTS_AND_EXPECTATIONS_v02.json'
CONTRACT_SHA256 = 'ca85f8e00e9639d42776bcd3faf2a1ab2cec9404ff02aee33b89b67852eecb89'
FREEZE = 'experiments/kill_tests/P5_KILL_EXECUTION_FREEZE_v01.json'
REQUIRED_SOURCES = {
    CONTRACT, 'src/six_birds_bh/kill_physics.py', 'src/six_birds_bh/kill_information.py',
    'src/six_birds_bh/kill_classifier.py', 'scripts/run_kill_tests.py',
    'scripts/check_kill_tests.py', 'scripts/check_kill_information.py',
    'scripts/check_kill_expected.py', 'tests/test_kill_tests.py',
    'src/six_birds_bh/circuits.py', 'src/six_birds_bh/multiwire_programs.py',
    'src/six_birds_bh/classical_adequacy.py', 'src/six_birds_bh/recovery.py',
    'src/six_birds_bh/replacement.py', 'src/six_birds_bh/information.py',
    'scripts/check_multiwire_program_models.py', 'scripts/check_coherent_models.py',
    'scripts/check_recovery_models.py', 'scripts/check_information_models.py',
    'scripts/check_recorded_instrument_models.py',
}
SCOPE = ('Frozen finite five-family paired controls; actual physical densities, '
         'supported laws, three access budgets and native zero-grade statuses; '
         'no held-out, Haar/design, large-system or gravitational claim')


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def main():
    freeze = json.loads((ROOT / FREEZE).read_text())
    if freeze['schema'] != 'p5-kill-execution-freeze-v01':
        raise ValueError('declared pre-evaluation executable freeze')
    if digest(CONTRACT) != CONTRACT_SHA256 or freeze['contract'] != dict(path=CONTRACT, sha256=CONTRACT_SHA256):
        raise ValueError('unchanged pre-evaluation input and analytic expectations')
    if type(freeze['sources']) is not dict or not REQUIRED_SOURCES <= freeze['sources'].keys():
        raise ValueError('incomplete frozen execution source domain')
    for path, expected in freeze['sources'].items():
        if digest(path) != expected:
            raise ValueError('changed frozen execution source: ' + path)
    # No physical case is evaluated, and no panel builder is imported, until
    # this exact frozen source closure and expectation contract have matched.
    sys.path.insert(0, str(ROOT / 'src'))
    from six_birds_bh.kill_physics import build_physics
    from six_birds_bh.kill_classifier import build_panel
    contract = json.loads((ROOT / CONTRACT).read_text())
    physics = []
    for spec in contract['cases']:
        physics.append(build_physics(spec))
        print('Physical case complete:', spec['id'], flush=True)
    panel = build_panel(contract['cases'], contract['analysis'], physics)
    result = dict(schema_version=1, scope=SCOPE,
                  contract=dict(path=CONTRACT, sha256=digest(CONTRACT)),
                  execution_freeze=dict(path=FREEZE, sha256=digest(FREEZE)),
                  physics=physics, **panel)
    output = ROOT / 'certificates/kill_tests_v1'
    output.mkdir(parents=True, exist_ok=True)
    target = output / 'models.json'
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    sources = dict(freeze['sources'])
    sources[FREEZE] = digest(FREEZE)
    manifest = dict(sources=sources,
                    artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (output / 'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    print('Generated frozen five-family controls:', json.dumps(result['coverage'], sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
