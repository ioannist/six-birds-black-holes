"""Actual finite native-code acquisitions with declared historical token costs.

The external supplier and internal request compiler install the same executable.
Their prices are a bookkeeping policy, with no physical cost calibration.
"""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json

AXES = ['assumptions', 'sourceAccess', 'interfaceCost', 'apparatusCost',
        'computation', 'auditCost', 'maintenance', 'observerCost', 'residualDebt']
ALPHABET = ['fetch01', 'fetch10', 'fetch0', 'rent', 'observe', 'compile',
            'audit', 'maintain', 'install']
EXTERNAL = ['fetch01', 'rent', 'observe', 'install']
INTERNAL = ['compile', 'audit', 'maintain', 'install']


def initial():
    return dict(buffer=None, checked=False, installed=None, external=False,
                apparatusReady=False, maintained=False, price=[0]*9, history=[])


def tariff(command):
    price = [0]*9
    coordinate, cost = {'fetch01': (1, 1), 'fetch10': (1, 1), 'fetch0': (1, 1),
        'rent': (3, 1), 'observe': (7, 1), 'compile': (4, 1), 'audit': (5, 1),
        'maintain': (6, 1), 'install': (2, 3)}[command]
    price[coordinate] = cost
    return price


def step(state, command, budget):
    st = deepcopy(state)
    if command.startswith('fetch'):
        st.update(buffer=list(map(int, command[5:])), checked=False, external=True)
    elif command == 'compile':
        st.update(buffer=[0, 1], checked=False, external=False)
    elif command == 'rent':
        st['apparatusReady'] = True
    elif command == 'maintain':
        st['maintained'] = True
    elif command in ('observe', 'audit'):
        allowed = (st['external'] and st['apparatusReady']) if command == 'observe' else not st['external']
        if not allowed or st['buffer'] != [0, 1]:
            return None
        st['checked'] = True
    elif command == 'install':
        if not st['checked'] or not (st['external'] or st['maintained']) or st['buffer'] is None:
            return None
        st['installed'] = st['buffer'][:]
    else:
        raise ValueError(command)
    st['price'] = [a+b for a, b in zip(st['price'], tariff(command), strict=True)]
    if sum(st['price']) > budget:
        return None
    st['history'].append(command)
    return st


def acquire(commands, budget=6):
    state = initial()
    for command in commands:
        state = step(state, command, budget)
        if state is None:
            break
    return state


def native_column(program, column):
    """Three native wires [hidden false, hidden true, emitted sector]."""
    bits = [(column >> i) & 1 for i in range(3)]
    for control in program:
        bits[2] ^= bits[control]
    return sum(bit << i for i, bit in enumerate(bits))


def digest(rows):
    h = sha256()
    for row in rows:
        h.update((json.dumps(row, sort_keys=True, separators=(',', ':'))+'\n').encode())
    return h.hexdigest()


def build_models():
    routes = []
    for name, commands in [('external', EXTERNAL), ('internal', INTERNAL)]:
        state = acquire(commands)
        price = state['price']
        native = []
        for source in range(2):
            initial_column = 1 << source
            output = native_column(state['installed'], initial_column)
            native.append(dict(source=source, initial=initial_column, prepared=output,
                current_sector=(output >> 2) & 1, terminal_physical_order=output,
                terminal_emission_order=sum(((output >> wire) & 1) << i
                                            for i, wire in enumerate([2, 0, 1]))))
        routes.append(dict(name=name, commands=commands, final=state,
            prefixes=[acquire(commands[:n]) for n in range(5)],
            budget_runs=[dict(budget=b, result=acquire(commands, b)) for b in range(10)],
            source_kinds=['external' if op.startswith('fetch') else 'generated'
                          for op in state['history'] if op.startswith('fetch') or op == 'compile'],
            native=native, structural_profile=[1, 1, 0, 0, 0, 0, 0, 2],
            historical_interface_price=price[2], total=sum(price)))
    programs = [list(p) for n in range(5) for p in product(range(2), repeat=n)]
    words = [dict(program=p, columns=[native_column(p, i) for i in range(8)],
        goal=all(native_column(p, 1 << h) == (1 << h)+4 for h in range(2))) for p in programs]
    scans = []
    for budget in [0, 3, 5, 6, 9]:
        accepted = installed = count = 0
        rows = []
        for n in range(5):
            for ops in product(ALPHABET, repeat=n):
                state = acquire(ops, budget)
                count += 1
                accepted += state is not None
                installed += state is not None and state['installed'] is not None
                rows.append([list(ops), state])
        scans.append(dict(budget=budget, max_length=4, words=count, accepted=accepted,
                          installed=installed, result_sha256=digest(rows)))
    failures = []
    for name, ops in [('empty_install', ['install']), ('no_audit', ['compile', 'maintain', 'install']),
        ('no_maintenance', ['compile', 'audit', 'install']),
        ('no_apparatus', ['fetch01', 'observe', 'install']),
        ('bad_code', ['fetch0', 'rent', 'observe', 'install']),
        ('correct_unregistered_code', ['fetch10', 'rent', 'observe', 'install'])]:
        failures.append(dict(name=name, commands=ops, result=acquire(ops)))
    return dict(schema='six-birds-bh-horizon-receipts-v1', price_axes=AXES,
        program=[0, 1], physical_wires=3, current_reached_classes=1,
        observation_horizon=1, native_serial_depth=2, alphabet=ALPHABET,
        emission_order=[2, 0, 1],
        routes=routes, native_programs=words, exhaustive_acquisitions=scans,
        failed_guard_controls=failures,
        holonomy=dict(same_program=True, same_current=True, same_structural_cost=True,
            same_scalar_price=True, same_interface_price=True, price_incomparable=True,
            acquisition_signature_equal=False, source_kinds_equal=False),
        scope=dict(physical_price_calibration=False, complete_candidate_family=False,
            audit_semantically_complete=False, zero_reuse_policy=True,
            historical_price_removed_on_reuse=False, native_program_input_reads_source_label=False,
            acquisition_is_physical_evaporation_time=False))
