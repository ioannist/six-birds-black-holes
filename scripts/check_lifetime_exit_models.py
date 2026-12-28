#!/usr/bin/env python3
"""Independent exhaustive bounded-state transition-table lifetime checker.

Uses integer bitmasks and the full bounded Cartesian state space, then computes
reachability by relation closure. Does not import the producer or its helpers.
"""
import hashlib
import json
from functools import lru_cache
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def exact(actual, expected, label):
    require(type(actual) is type(expected), label + ' type')
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), label + ' fields')
        for k in expected:
            exact(actual[k], expected[k], label + '.' + k)
    elif isinstance(expected, list):
        require(len(actual) == len(expected), label + ' length')
        for a, e in zip(actual, expected, strict=True):
            exact(a, e, label)
    else:
        require(actual == expected, label)


def source_system():
    return {'capabilities': ['area', 'wedge', 'curvature'], 'lifetimes': [1, 2, 2],
            'rules': [{'premises': [0, 1], 'output': 1, 'realizer': 1},
                      {'premises': [0, 1], 'output': 2, 'realizer': 1}],
            'seed': [0, 1], 'target': [1, 2], 'capacity': None, 'exterior': []}


def bits(indices):
    return sum(1 << i for i in set(indices))


def mask_rules(mask, count):
    return [r for r in range(count) if mask & (1 << r)]


def initial_state(s):
    seeded = bits(s['seed'])
    return tuple(s['lifetimes'][c] if seeded & (1 << c) else 0 for c in range(3))


def transition_table(s, *, waive_executor=False, supplied=0):
    """Build all legal moves on ALL bounded states before restricting reach."""
    table = {}
    compiled = [(bits(r['premises']) | (0 if waive_executor else 1 << r['realizer']), r['output'])
                for r in s['rules']]
    for state in product(*(range(L + 1) for L in s['lifetimes'])):
        active = sum(1 << c for c in range(3) if state[c])
        table[state] = []
        for mask in range(1 << len(compiled)):
            if s['capacity'] is not None and mask.bit_count() > s['capacity']:
                continue
            selected = mask_rules(mask, len(compiled))
            if any(required & active != required for r in selected for required, _ in [compiled[r]]):
                continue
            refreshed = supplied
            for r in selected:
                refreshed |= 1 << compiled[r][1]
            successor = tuple(s['lifetimes'][c] if refreshed & (1 << c) else
                              (state[c] - 1 if state[c] else 0) for c in range(3))
            table[state].append((mask, successor))
    return table


def relation_closure(table, seeds):
    reached = set(seeds)
    while True:
        enlarged = reached | {nxt for state in reached for _, nxt in table[state]}
        if enlarged == reached:
            return sorted(reached)
        reached = enlarged


def record(s, states, masks):
    targets = bits(s['target'])
    active = [sum(1 << c for c in range(3) if state[c]) for state in states]
    any_rounds = [t for t, present in enumerate(active) if targets & present]
    whole_rounds = [t for t, present in enumerate(active) if targets & present == targets]
    return {'states': [list(v) for v in states],
            'fires': [mask_rules(mask, len(s['rules'])) for mask in masks],
            'any_present_rounds': any_rounds, 'whole_present_rounds': whole_rounds,
            'last_any_in_window': any_rounds[-1] if any_rounds else None,
            'last_whole_in_window': 'perpetual' if not targets else whole_rounds[-1] if whole_rounds else None}


@lru_cache(maxsize=12)
def reconstruct_case(index):
    require(type(index) is int and 0 <= index < 12, 'declared fixture index')
    scenario = ['seeded', 'absent_area', 'empty_target'][index // 4]
    cap = [None, 0, 1, 2][index % 4]
    s = source_system()
    s['capacity'] = cap
    if scenario == 'absent_area':
        s['seed'] = [1]
    if scenario == 'empty_target':
        s['target'] = []
    label = scenario + '_' + ('unbounded' if cap is None else str(cap))
    table = transition_table(s)
    reached = relation_closure(table, [initial_state(s)])
    transitions = [dict(source=list(v), fires=mask_rules(mask, len(s['rules'])), target=list(nxt))
                   for v in reached for mask, nxt in table[v]]
    transitions.sort(key=lambda row: (row['source'], row['fires'], row['target']))
    front = [{initial_state(s)}]
    paths = [([initial_state(s)], [])]
    for _ in range(6):
        front.append({nxt for v in front[-1] for _, nxt in table[v]})
        paths = [(states + [nxt], masks + [mask]) for states, masks in paths
                 for mask, nxt in table[states[-1]]]
    seed_age = s['lifetimes'][0] * (0 in s['seed'])
    longest = max([s['lifetimes'][c] for c in s['target']] or [0])
    cutoff = seed_age + longest
    after = relation_closure(table, front[cutoff])
    target_bits = bits(s['target'])
    require(all(not target_bits & sum(1 << c for c in range(3) if v[c]) for v in after),
            'infinite finite-graph tail excludes all targets')
    runs = []
    for states, masks in paths:
        row = record(s, states, masks)
        row['last_any'] = row['last_any_in_window']
        row['last_whole'] = row['last_whole_in_window']
        if row['last_any'] is not None:
            require(row['last_any'] < cutoff, 'strict any-target last bound')
        if s['target'] and row['last_whole'] is not None:
            require(row['last_whole'] < cutoff, 'strict whole-target last bound')
        runs.append(row)
    runs.sort(key=lambda row: row['fires'])
    return dict(name=label, system=s, observed_transitions=6, seed_lifetime=seed_age,
                max_target_lifetime=longest, common_cutoff=cutoff,
                original_last_bound=s['lifetimes'][0] + longest - 1,
                reachable_states=[list(v) for v in reached], transitions=transitions,
                round_frontiers=[[list(v) for v in sorted(F)] for F in front],
                post_cutoff_closure=[list(v) for v in after], runs=runs)


def selected_trace(s, *, idle=False, waive_executor=False, supplied=0):
    table = transition_table(s, waive_executor=waive_executor, supplied=supplied)
    states, masks = [initial_state(s)], []
    for _ in range(6):
        moves = table[states[-1]]
        mask, nxt = min(moves, key=lambda move: (move[0].bit_count(), move[0])) if idle else max(
            moves, key=lambda move: (move[0].bit_count(), move[0]))
        states.append(nxt)
        masks.append(mask)
    return record(s, states, masks)


def flags(s, provided):
    return dict(no_area_output=not any(r['output'] == 0 for r in s['rules']),
                target_producers_require_area=all((bits(r['premises']) | (1 << r['realizer'])) & 1 != 0
                    for r in s['rules'] if bits(s['target']) & (1 << r['output'])),
                empty_contract=provided == 0)


@lru_cache(maxsize=1)
def reconstruct_controls():
    s = source_system()
    maximal, idle = selected_trace(s), selected_trace(s, idle=True)
    require(maximal['states'][:4] == [[1, 2, 0], [0, 2, 2], [0, 1, 1], [0, 0, 0]],
            'actual Lean prototype indexing and sharpness')
    require(maximal['last_any_in_window'] == maximal['last_whole_in_window'] == 2,
            'sharp last round two')
    require(all(v[2] == 0 for v in idle['states']), 'idle target never present')
    renew = source_system()
    renew['rules'] += [{'premises': [0, 1], 'output': 0, 'realizer': 1}]
    bypass = source_system()
    bypass['rules'] = [{'premises': [1], 'output': c, 'realizer': 1} for c in [1, 2]]
    supplied = source_system()
    supplied['exterior'] = [0]
    failed = {}
    for name, spec, provided in [('area_renewal', renew, 0), ('target_without_area', bypass, 0),
                                 ('nonempty_contract', supplied, 1)]:
        trace = selected_trace(spec, supplied=provided)
        targets = bits(spec['target'])
        violation = min(t for t, v in enumerate(trace['states']) if t >= 3 and
                        sum(1 << c for c in range(3) if v[c]) & targets == targets)
        require(violation == 3, 'false hypothesis actually violates nominal bound')
        failed[name] = dict(system=spec, supplied_each_transition=[c for c in range(3) if provided & (1 << c)],
            hypotheses=flags(spec, provided), nominal_cutoff=3, violation_round=violation, trace=trace)
    missing = source_system()
    missing['seed'] = [0]
    missing['rules'] = [{'premises': [0], 'output': c, 'realizer': 1} for c in [1, 2]]
    legal, waived = selected_trace(missing), selected_trace(missing, waive_executor=True)
    require(legal['fires'][0] == [] and waived['fires'][0] == [0, 1],
            'declared-only bootstrap is illegal without named realizer')
    require(legal['last_any_in_window'] is None and waived['last_any_in_window'] == 2,
            'waiving the realizer changes actual target presence')
    failed['realizer_waived'] = dict(system=missing, legal=legal, illegal_declared_only=waived,
        first_illegal_fires=waived['fires'][0], declared_requirements_available=True,
        named_realizer_available=False)
    return dict(maximal=maximal, idle=idle, sharp_last_round=2, permanent_absence_from=3,
        empty_whole_target='perpetual even after every capability expires', false_hypotheses=failed)


SCOPE = dict(finite_rules=True, lifetimes='positive integer remaining lives',
    firing_index='state j is read; outputs reset in state j+1',
    premises='declared premises union named realizer; read, not consumed',
    capacities=[None, 0, 1, 2], actual_empty_contract=True,
    all_reachable_states_and_firing_sets=True, all_policy_prefixes_through_six_transitions=True,
    infinite_tail_evidence='finite reachable post-cutoff closure excludes every target member',
    general_lifetime_theorem='Lean Singularity.LifetimeExit; not inferred from fixture enumeration',
    physical_clock=False, curvature_return=False, F36_completion=False,
    full_T9_complete=False, gravitational_closure=False)


def check_case(row, index):
    exact(row, reconstruct_case(index), 'independent complete lifetime case')


def check_payload(data):
    require(type(data) is dict and data.keys() == {'version', 'cases', 'controls', 'scope'}, 'lifetime payload fields')
    exact(data['version'], 1, 'lifetime version')
    exact(data['scope'], SCOPE, 'finite H9 lifetime scope')
    require(type(data['cases']) is list and len(data['cases']) == 12, 'all capacities and seed/target cases')
    for index, row in enumerate(data['cases']):
        check_case(row, index)
    exact(data['controls'], reconstruct_controls(), 'independent hypothesis controls')
    return dict(cases=12, capacities=4,
        reachable_states=sum(len(reconstruct_case(i)['reachable_states']) for i in range(12)),
        graph_transitions=sum(len(reconstruct_case(i)['transitions']) for i in range(12)),
        policy_prefixes=sum(len(reconstruct_case(i)['runs']) for i in range(12)),
        sharp_last_round=2, permanent_absence_from=3, false_hypothesis_controls=3,
        realizer_waiver_control=True, finite_instance_enumeration_only=True,
        physical_clock=False, curvature_return=False, full_T9_complete=False)


def main():
    base = ROOT / 'certificates/lifetime_exit_v1'
    manifest = json.loads((base / 'manifest.json').read_text())
    for group in ['sources', 'artifacts']:
        for rel, digest in manifest[group].items():
            require(hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == digest, 'lifetime provenance ' + rel)
    result = check_payload(json.loads((base / 'models.json').read_text()))
    print('PASS independent finite lifetime state-graph check: ' + json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
