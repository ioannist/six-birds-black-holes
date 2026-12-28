#!/usr/bin/env python3
"""Recompute the original held-out source paths and score all 192 forecasts."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb
import json
from pathlib import Path
import sys

from check_budget_profiles import base_constraints, constraint_rows, in_span, signed_columns
from check_synthesis_oracle_core import need, read_json, same


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.circuits import Gate, Step, initial_state, mismatch_sets, trajectory
from six_birds_bh.stabilizer import StabilizerState


N = 5
SLOTS = {
    'geometric': ((0, 2, 0), (0, 1, 0), (2, 3, 2), (3, 4, 3)),
    'gate': ((0, 4, 0), (1, 3, 0), (0, 2, 0), (2, 4, 0)),
    'brick': ((0, 1, 0), (2, 3, 0), (1, 2, 1), (2, 3, 2)),
}
REGISTRY_SHA = '2ab6e3678832b81a06e398eda59d1364a9c1beb7181d8d0a363db8c861b45ebd'
TRAINING_SOURCE_SHA = 'e5aba2fcb5452ac66fddf71e5e615b0601f763fbb169f705dace94bf364b47a5'


def schedule(family, label):
    words = [[] for _ in range(N)]
    for (first, second, clock), letter in zip(SLOTS[family], label, strict=True):
        h, cx, s = Gate('h', (first,)), Gate('cx', (first, second)), Gate('s', (first,))
        words[clock].extend(((), (cx,), (h, cx), (h, cx, s))[letter])
    return tuple(Step(tuple(word), clock) for clock, word in enumerate(words))


def budget_paths(steps):
    classical, coherent = [], []
    prefix = []
    for clock in range(N + 1):
        if clock:
            prefix.extend((gate.name, *gate.wires) for gate in steps[clock - 1].gates)
        columns, _ = signed_columns(N, prefix)
        rows = constraint_rows(N, columns)
        blank_products = [0]
        for wire in range(2, N):
            blank_products += [p ^ columns[N + wire] for p in blank_products]
        x_coset = [columns[0] ^ blank for blank in blank_products]
        z_coset = [columns[N] ^ blank for blank in blank_products]
        cl_grades, co_grades = [], []
        for mask in range(1 << (N - clock)):
            access = tuple(range(clock)) + tuple(q for q in range(clock, N) if mask & (1 << (q - clock)))
            outside = sum(1 << q for q in range(N) if q not in access)
            on_outside = outside | (outside << N)
            # The input coordinates of a bad Pauli lie in the kernel of
            # these rows. X on a blank must vanish and formation is free.
            # A diary coordinate vanishes throughout the kernel exactly
            # when its row lies in the span. Test every interior subset.
            basis = base_constraints(N, 1, 1, rows, access)
            has_z, has_x = in_span(basis, 1), in_span(basis, 1 << N)
            need(has_z == any(p & on_outside == 0 for p in z_coset) and
                 has_x == any(p & on_outside == 0 for p in x_coset), 'rank and supported logical Pauli criteria')
            if has_z:
                cl_grades.append(mask.bit_count())
                if has_x:
                    co_grades.append(mask.bit_count())
        classical.append(min(cl_grades))
        coherent.append(min(co_grades))
    return classical, coherent


def entropy_head(path, reference_width):
    n = len(path) - 1
    ideal = [min(t, n - t + reference_width) for t in range(n + 1)]
    differences = mismatch_sets(path, n, reference_width)
    hawking, island = differences['hawking'], differences['island']
    saturation = differences['saturation']
    values = dict(z1=Fraction(saturation, n), z2=Fraction(min(hawking, default=n), n),
                  z3=Fraction(sum(abs(ideal[t] - path[t]) for t in range(1, n)), n * (n - 1)))
    diagnostics = dict(star=saturation, whole_tropical=path == ideal,
                       mean_H_fraction=Fraction(len(hawking), n), mean_I_fraction=Fraction(len(island), n))
    return values, diagnostics


def resource_head(budget_c, budget_q):
    n = len(budget_c) - 1
    hp_c, hp_q = budget_c.index(0), budget_q.index(0)
    resource = dict(HP_C_over_n=Fraction(hp_c, n), HP_Q_over_n=Fraction(hp_q, n),
                    HP_gap_over_n=Fraction(hp_q - hp_c, n),
                    positive_clock_area_C=Fraction(sum(budget_c[1:]), n*n),
                    positive_clock_area_Q=Fraction(sum(budget_q[1:]), n*n))
    for numerator, name in [(1, 'quarter'), (2, 'half'), (3, 'three_quarters')]:
        clock = n*numerator//4
        resource['budget_C_at_' + name] = Fraction(budget_c[clock], n)
        resource['budget_Q_at_' + name] = Fraction(budget_q[clock], n)
    return hp_c, hp_q, resource


def member(family, label):
    steps = schedule(family, label)
    classical = initial_state(StabilizerState, N, m=1, k=1)
    quantum = initial_state(StabilizerState, N, m=1, k=1, quantum_diary=True)
    entropy_c, diag_c = entropy_head(trajectory(classical, N, steps), 0)
    entropy_q, diag_q = entropy_head(trajectory(quantum, N, steps), 1)
    budget_c, budget_q = budget_paths(steps)
    need(budget_c[0] == budget_q[0] == 1 and budget_c[-1] == budget_q[-1] == 0, 'original budget endpoints')
    need(all(c <= q for c, q in zip(budget_c, budget_q)), 'coherent success implies classical success')
    hp_c, hp_q, resource = resource_head(budget_c, budget_q)
    # Every interior mask was tested in budget_paths, so the counts below
    # refer to failed masks for this schedule, clock and recovery criterion.
    radiation_failures = sum(b > 0 for path in (budget_c, budget_q) for b in path)
    smaller_exclusions = sum(comb(N - clock, k) for path in (budget_c, budget_q)
                             for clock, b in enumerate(path) for k in range(b))
    return dict(radiation_failures=radiation_failures, smaller_exclusions=smaller_exclusions,
                entropy_C=entropy_c, entropy_Q=entropy_q, resource=resource, classical=diag_c, quantum=diag_q,
                HP_C=hp_c, HP_Q=hp_q, starC=diag_c['star'], starQ=diag_q['star'])


def inside(box, features):
    need(box.keys() == features.keys(), 'complete forecast box coordinates')
    return all(Fraction(box[k]['lower']) <= v <= Fraction(box[k]['upper']) for k, v in features.items())


def statistic(spec, members, boxes):
    kind, branch = spec['kind'], spec['branch']
    if kind in ('feature_quantile', 'box_mass'):
        head = 'resource' if spec['head'] == 'resource' else {'classical': 'entropy_C', 'quantum': 'entropy_Q'}[branch]
        if kind == 'feature_quantile':
            values = sorted(row[head][spec['coordinate']] for row in members)
            rank = Fraction(spec['quantile']) * len(values)
            nearest_rank = (rank.numerator + rank.denominator - 1) // rank.denominator
            return values[nearest_rank - 1]
        return Fraction(sum(inside(boxes[head], row[head]) for row in members), len(members))
    if kind == 'joint_box_mass':
        return Fraction(sum(all(inside(box, row[head]) for head, box in boxes.items()) for row in members), len(members))
    if kind == 'paired_star_order_mass':
        return Fraction(sum(row['starQ'] >= row['starC'] for row in members), len(members))
    if kind == 'matched_HP_star_mass':
        hp, star = {'HP_C>=starC': ('HP_C', 'starC'), 'HP_Q>=starQ': ('HP_Q', 'starQ')}[spec['relation']]
        return Fraction(sum(row[hp] >= row[star] for row in members), len(members))
    if kind == 'whole_tropical_mass':
        return Fraction(sum(row[branch]['whole_tropical'] for row in members), len(members))
    need(kind in ('mean_H_fraction', 'mean_I_fraction'), 'original scored statistic')
    return sum(row[branch][kind] for row in members) / len(members)


def has_logical_axis(n, columns, axis, blank_products):
    supported = [False] * (1 << n)
    for blank in blank_products:
        pauli = columns[axis] ^ blank
        supported[(pauli | (pauli >> n)) & ((1 << n) - 1)] = True
    # Each step adds the option of ignoring this wire. Once all wires are
    # processed, an access mask qualifies if it contains a supported axis.
    for wire in range(n):
        bit = 1 << wire
        for mask in range(1 << n):
            if mask & bit:
                supported[mask] |= supported[mask ^ bit]
    return supported


def training_budgets(n, word):
    columns, _ = signed_columns(n, word)
    blank_products = [0]
    for wire in range(2, n):
        blank_products += [p ^ columns[n + wire] for p in blank_products]
    has_z = has_logical_axis(n, columns, n, blank_products)
    has_x = has_logical_axis(n, columns, 0, blank_products)
    # At clock zero the diary is on wire zero and the word has not executed.
    classical, coherent = [1], [1]
    for clock in range(1, n + 1):
        radiation = (1 << clock) - 1
        accesses = [(mask.bit_count(), radiation | (mask << clock)) for mask in range(1 << (n - clock))]
        classical.append(min(cost for cost, access in accesses if has_z[access]))
        coherent.append(min(cost for cost, access in accesses if has_z[access] and has_x[access]))
    return classical, coherent


def check_training(registry):
    source = ROOT / 'certificates' / 'ensemble_v1' / 'models.json'
    need(sha256(source.read_bytes()).hexdigest() == TRAINING_SOURCE_SHA, 'original 384 training words')
    experiments = {row['n']: row for row in read_json(source)['experiments']}
    need(experiments.keys() == {8, 10, 12}, 'training sizes')
    cohorts = {n: [] for n in experiments}
    seen = set()
    for row in registry['training']:
        n, index = row['key']['n'], row['key']['index']
        corpus = experiments[n]
        need(0 <= index < 128 and (n, index) not in seen, 'literal distinct training index')
        seen.add((n, index))
        alphabet = corpus['gate_alphabet']
        word = [alphabet[letter] for letter in corpus['words'][index]]
        need(len(word) == 8*n*n, 'complete original training word')
        encoded = json.dumps(word, sort_keys=True, ensure_ascii=True, separators=(',', ':')).encode()
        same(sha256(encoded).hexdigest(), row['key']['word_sha256'], 'same training word digest')
        gates = tuple(Gate(name, tuple(wires)) for name, *wires in word)
        steps = (Step(gates, 0),) + tuple(Step((), wire) for wire in range(1, n))
        initial = initial_state(StabilizerState, n, m=1, k=1)
        initial_q = initial_state(StabilizerState, n, m=1, k=1, quantum_diary=True)
        path_c, path_q = trajectory(initial, n, steps), trajectory(initial_q, n, steps)
        same(path_c, row['q0_entropy_path'], 'original training classical entropy path')
        same(path_q, row['q1_entropy_path'], 'original training Bell-diary entropy path')
        budget_c, budget_q = training_budgets(n, word)
        same(budget_c, row['budget_C'], 'original training classical budget')
        same(budget_q, row['budget_Q'], 'original training coherent budget')
        hp_c, hp_q, resource = resource_head(budget_c, budget_q)
        entropy_c, diag_c = entropy_head(path_c, 0)
        entropy_q, diag_q = entropy_head(path_q, 1)
        for key, actual in (('entropy_C', entropy_c), ('entropy_Q', entropy_q), ('resource', resource)):
            same(actual, {k: Fraction(v) for k, v in row[key].items()}, 'training ' + key)
        for key, actual in (('HP_desc', hp_c), ('HP_C', hp_c), ('HP_Q', hp_q),
                            ('starC', diag_c['star']), ('starQ', diag_q['star'])):
            same(actual, row[key], 'training ' + key)
        cohorts[n].append(dict(entropy_C=entropy_c, entropy_Q=entropy_q, resource=resource,
                               classical=diag_c, quantum=diag_q, HP_C=hp_c, HP_Q=hp_q,
                               starC=diag_c['star'], starQ=diag_q['star']))
    same(seen, {(n, i) for n in experiments for i in range(128)}, 'all training schedules')
    members = [member for cohort in cohorts.values() for member in cohort]
    boxes = {entry['head']: entry['coordinates'] for entry in registry['constant_boxes']}
    for head, box in boxes.items():
        for coordinate, interval in box.items():
            values = sorted(member[head][coordinate] for member in members)
            same(values[19], Fraction(interval['lower']), 'training lower box coordinate')
            same(values[364], Fraction(interval['upper']), 'training upper box coordinate')
    for forecast in registry['forecast_cells']:
        values = [statistic(forecast['statistic'], cohort, boxes) for cohort in cohorts.values()]
        same(min(values), Fraction(forecast['interval']['lower']), 'training forecast lower endpoint')
        same(max(values), Fraction(forecast['interval']['upper']), 'training forecast upper endpoint')
    return dict(training_schedules=len(members), training_box_coordinates=sum(map(len, boxes.values())),
                training_intervals=len(registry['forecast_cells']))


def count(rows, no_prediction=0, structural=0):
    return dict(declared_cells=len(rows), passes=sum(hit for hit, _ in rows), failures=sum(not hit for hit, _ in rows),
                invalid_source=0, informative_cells=sum(box['informative'] for _, box in rows),
                informative_passes=sum(hit and box['informative'] for hit, box in rows),
                informative_failures=sum(not hit and box['informative'] for hit, box in rows),
                degenerate_cells=sum(box['degenerate'] for _, box in rows),
                full_range_cells=sum(box['full_conservative_range'] for _, box in rows),
                no_prediction_cells=no_prediction, structural_cells=structural)


def check_scoreboard(registry, board, table, cohorts):
    forecasts = registry['forecast_cells']
    need(len(forecasts) == len({row['cell_id'] for row in forecasts}) == 192, 'all unique precommitted cells')
    boxes = {box['head']: box['coordinates'] for box in registry['constant_boxes']}
    need(boxes.keys() == {'entropy_C', 'entropy_Q', 'resource'}, 'all three forecast boxes')
    rows, families, heads = [], defaultdict(list), defaultdict(list)
    for forecast, score, table_row in zip(forecasts, board['results'], table['forecast_cells'], strict=True):
        family, spec = forecast['family'], forecast['statistic']
        value = statistic(spec, cohorts[family], boxes)
        interval = forecast['interval']
        lower, upper = Fraction(interval['lower']), Fraction(interval['upper'])
        need(0 <= lower <= upper <= 1 and 0 <= value <= 1, forecast['cell_id'] + ' exact probability domain')
        full_range = lower == 0 and upper == 1
        same(interval['full_conservative_range'], full_range, 'whole-range forecast')
        same(interval['informative'], not full_range, 'informative forecast')
        same(interval['degenerate'], lower == upper, 'collapsed forecast interval')
        same(score['informative'], not full_range, 'score informativeness')
        hit = lower <= value <= upper
        expected = dict(cell_id=forecast['cell_id'], observed=str(value), verdict='pass' if hit else 'fail')
        for row in (score, table_row):
            same({key: row[key] for key in expected}, expected, forecast['cell_id'])
        rows.append((hit, interval))
        families[family].append((hit, interval))
        heads[spec['head']].append((hit, interval))
    counts = count(rows, len(registry['no_prediction_cells']), len(registry['structural_cells']))
    family_counts = {family: count(scores) for family, scores in families.items()}
    head_counts = {head: count(scores) for head, scores in heads.items()}
    for record in (board, table):
        same(record['counts'], counts, 'overall score')
        same(record['per_family_counts'], family_counts, 'family scores')
        same(record['per_head_counts'], head_counts, 'head scores')
    return dict(status='PASS', source_schedules=sum(map(len, cohorts.values())), counts=counts,
                per_family_counts=family_counts, per_head_counts=head_counts)


def main():
    base = ROOT / 'certificates' / 'scoreboard'
    frozen = base / 'freeze_registry_v1.json'
    need(sha256(frozen.read_bytes()).hexdigest() == REGISTRY_SHA, 'original precommitted forecast input')
    registry = read_json(frozen)
    board = read_json(base / 'frozen_scoreboard_v1.json')
    table = read_json(base / 'table_returns_v1.json')
    same(board['registry_sha256'], REGISTRY_SHA, 'same frozen forecast input')
    training = check_training(registry)
    labels = tuple(product(range(4), repeat=4))
    cohorts = {family: [member(family, label) for label in labels] for family in SLOTS}
    result = check_scoreboard(registry, board, table, cohorts)
    result.update(training)
    for name, expected in (("radiation_failures", 3992), ("smaller_exclusions", 4592)):
        total = sum(row[name] for cohort in cohorts.values() for row in cohort)
        same(total, expected, name)
        result[name] = total
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
