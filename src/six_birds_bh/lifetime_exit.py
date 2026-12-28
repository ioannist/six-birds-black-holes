"""Exact finite operational-rule lifetime models.

Rules read their declared premises AND their named realizer. Firings at state
round j reset outputs in state round j+1; premises are never consumed. The
fixtures enumerate every admissible firing choice, not only a maximal policy.
"""
from collections import deque
from itertools import combinations


CAPABILITIES = ['area', 'wedge', 'curvature']


def base_system():
    return dict(capabilities=CAPABILITIES.copy(), lifetimes=[1, 2, 2],
                rules=[dict(premises=[0, 1], output=1, realizer=1),
                       dict(premises=[0, 1], output=2, realizer=1)],
                seed=[0, 1], target=[1, 2], capacity=None, exterior=[])


def specifications():
    rows = []
    for scenario in ['seeded', 'absent_area', 'empty_target']:
        for capacity in [None, 0, 1, 2]:
            s = base_system()
            s['capacity'] = capacity
            if scenario == 'absent_area':
                s['seed'] = [1]
            elif scenario == 'empty_target':
                s['target'] = []
            rows.append((scenario + '_' + ('unbounded' if capacity is None else str(capacity)), s))
    return rows


def initial(s):
    return tuple(L if c in s['seed'] else 0 for c, L in enumerate(s['lifetimes']))


def enabled(s, state, *, realized=True):
    result = []
    for r, rule in enumerate(s['rules']):
        required = set(rule['premises'])
        if realized:
            required.add(rule['realizer'])
        if all(state[c] > 0 for c in required):
            result.append(r)
    return result


def firing_sets(s, state, *, realized=True):
    es = enabled(s, state, realized=realized)
    limit = len(es) if s['capacity'] is None else min(len(es), s['capacity'])
    return [tuple(F) for size in range(limit + 1) for F in combinations(es, size)]


def step(s, state, fires, supplied=(), *, realized=True):
    if tuple(fires) not in firing_sets(s, state, realized=realized):
        raise ValueError('inadmissible firing set')
    if not set(supplied) <= set(s['exterior']):
        raise ValueError('undeclared exterior supply')
    renewed = {s['rules'][r]['output'] for r in fires} | set(supplied)
    return tuple(L if c in renewed else max(age - 1, 0)
                 for c, (L, age) in enumerate(zip(s['lifetimes'], state, strict=True)))


def presence(s, state):
    return [c for c, age in enumerate(state) if age > 0]


def graph(s, starts=None):
    todo = deque([initial(s)] if starts is None else starts)
    states = set(todo)
    edges = []
    while todo:
        state = todo.popleft()
        for fires in firing_sets(s, state):
            nxt = step(s, state, fires)
            edges.append(dict(source=list(state), fires=list(fires), target=list(nxt)))
            if nxt not in states:
                states.add(nxt)
                todo.append(nxt)
    return sorted(states), sorted(edges, key=lambda e: (e['source'], e['fires'], e['target']))


def run_record(s, states, fires):
    any_rounds = [t for t, state in enumerate(states) if set(s['target']) & set(presence(s, state))]
    whole_rounds = [t for t, state in enumerate(states) if set(s['target']) <= set(presence(s, state))]
    return dict(states=[list(state) for state in states], fires=[list(F) for F in fires],
                any_present_rounds=any_rounds, whole_present_rounds=whole_rounds,
                last_any_in_window=max(any_rounds, default=None),
                last_whole_in_window='perpetual' if not s['target'] else max(whole_rounds, default=None))


def all_runs(s, rounds):
    partial = [([initial(s)], [])]
    for _ in range(rounds):
        following = []
        for states, choices in partial:
            for F in firing_sets(s, states[-1]):
                following.append((states + [step(s, states[-1], F)], choices + [F]))
        partial = following
    return sorted([run_record(s, states, fires) for states, fires in partial], key=lambda r: r['fires'])


def case(name, s, rounds=6):
    states, edges = graph(s)
    frontiers = [{initial(s)}]
    for _ in range(rounds):
        frontiers.append({step(s, state, F) for state in frontiers[-1] for F in firing_sets(s, state)})
    seed_life = s['lifetimes'][0] if 0 in s['seed'] else 0
    max_target = max((s['lifetimes'][c] for c in s['target']), default=0)
    cutoff = seed_life + max_target
    post, _ = graph(s, frontiers[cutoff])
    if any(set(s['target']) & set(presence(s, state)) for state in post):
        raise AssertionError('finite post-cutoff closure contains target')
    runs = all_runs(s, rounds)
    for run in runs:
        run['last_any'] = run['last_any_in_window']
        run['last_whole'] = run['last_whole_in_window']
    return dict(name=name, system=s, observed_transitions=rounds,
                seed_lifetime=seed_life, max_target_lifetime=max_target, common_cutoff=cutoff,
                original_last_bound=s['lifetimes'][0] + max_target - 1,
                reachable_states=[list(state) for state in states], transitions=edges,
                round_frontiers=[[list(state) for state in sorted(front)] for front in frontiers],
                post_cutoff_closure=[list(state) for state in post], runs=runs)


def chosen_trace(s, rounds=6, *, idle=False, realized=True, supplied=()):
    states, choices = [initial(s)], []
    for _ in range(rounds):
        es = enabled(s, states[-1], realized=realized)
        F = () if idle else tuple(es if s['capacity'] is None else es[:s['capacity']])
        choices.append(F)
        states.append(step(s, states[-1], F, supplied, realized=realized))
    return run_record(s, states, choices)


def hypothesis_flags(s, supplied=()):
    return dict(no_area_output=all(r['output'] != 0 for r in s['rules']),
                target_producers_require_area=all(0 in set(r['premises']) | {r['realizer']}
                    for r in s['rules'] if r['output'] in s['target']),
                empty_contract=not supplied)


def controls():
    basic = base_system()
    maximal = chosen_trace(basic)
    idle = chosen_trace(basic, idle=True)
    # Hypotheses are changed independently of the old nominal cutoff 3.
    renew = base_system()
    renew['rules'].append(dict(premises=[0, 1], output=0, realizer=1))
    no_area = base_system()
    no_area['rules'] = [dict(premises=[1], output=c, realizer=1) for c in [1, 2]]
    supply = base_system()
    supply['exterior'] = [0]
    failed = {}
    for name, s, provided in [('area_renewal', renew, ()),
                              ('target_without_area', no_area, ()),
                              ('nonempty_contract', supply, (0,))]:
        trace = chosen_trace(s, supplied=provided)
        violation_round = next(t for t, state in enumerate(trace['states'])
                               if t >= 3 and set(s['target']) <= set(presence(s, state)))
        failed[name] = dict(system=s, supplied_each_transition=list(provided),
                            hypotheses=hypothesis_flags(s, provided), nominal_cutoff=3,
                            violation_round=violation_round, trace=trace)
    # The prototype's realizer already occurs in its premises. This new control
    # separates declared premises from realized ones with an absent executor.
    missing = base_system()
    missing['seed'] = [0]
    missing['rules'] = [dict(premises=[0], output=c, realizer=1) for c in [1, 2]]
    legal = chosen_trace(missing)
    waived = chosen_trace(missing, realized=False)
    failed['realizer_waived'] = dict(system=missing, legal=legal, illegal_declared_only=waived,
        first_illegal_fires=waived['fires'][0],
        declared_requirements_available=True, named_realizer_available=False)
    return dict(maximal= maximal, idle=idle, sharp_last_round=2, permanent_absence_from=3,
                empty_whole_target='perpetual even after every capability expires',
                false_hypotheses=failed)


SCOPE = dict(finite_rules=True, lifetimes='positive integer remaining lives',
    firing_index='state j is read; outputs reset in state j+1',
    premises='declared premises union named realizer; read, not consumed',
    capacities=[None, 0, 1, 2], actual_empty_contract=True,
    all_reachable_states_and_firing_sets=True, all_policy_prefixes_through_six_transitions=True,
    infinite_tail_evidence='finite reachable post-cutoff closure excludes every target member',
    general_lifetime_theorem='Lean Singularity.LifetimeExit; not inferred from fixture enumeration',
    physical_clock=False, curvature_return=False, F36_completion=False,
    full_T9_complete=False, gravitational_closure=False)


def build_models():
    return dict(version=1, cases=[case(name, s) for name, s in specifications()],
                controls=controls(), scope=SCOPE.copy())
