"""Independent P92 trajectory/law reconstruction from authenticated dense sources.

This module does not import P92 producer code or owned packed-Pauli helpers.
Expected access records must come from the separately authenticated P106 dense
component. Group representatives come from the independent P93/P106 matrices.
No complete-artifact acceptance is asserted by these constructors.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from . import gaussian as g

CRITERIA = ('descriptive', 'classical', 'coherent')
BRANCHES = ('classical', 'quantum')


def prime_factors(value):
    assert type(value) is int and value >= 1
    factors, divisor = {}, 2
    while divisor*divisor <= value:
        while value % divisor == 0:
            factors[divisor] = factors.get(divisor, 0)+1
            value //= divisor
        divisor += 1
    if value > 1:
        factors[value] = factors.get(value, 0)+1
    return factors


def entropy_coefficients(counts):
    """Exact -sum p log p using prime factorization, with no decimal oracle."""
    assert counts and all(type(c) is int and c > 0 for c in counts)
    total = sum(counts)
    coefficients = defaultdict(Fraction)
    for p, power in prime_factors(total).items():
        coefficients[p] += power
    for count in counts:
        for p, power in prime_factors(count).items():
            coefficients[p] -= Fraction(count, total)*power
    return {p: c for p, c in coefficients.items() if c}


def logexpr(coefficients):
    return dict(unit='nats', prime_coefficients={str(p): str(coefficients[p])
        for p in sorted(coefficients) if coefficients[p]})


def count_cells(counts):
    return [dict(value=value, count=counts[value]) for value in sorted(counts) if counts[value]]


def joint_cells(counts):
    return [dict(left=a, right=b, count=counts[a, b]) for a, b in sorted(counts) if counts[a, b]]


def integer_law(paths, factor):
    assert paths and type(factor) is int and factor > 0
    length = len(paths[0]); assert all(len(p) == length for p in paths)
    return dict(denominator=len(paths)*factor,
        marginals=[dict(time=t, cells=count_cells(Counter({v: c*factor for v, c in
            Counter(p[t] for p in paths).items()}))) for t in range(length)],
        two_time=[dict(left_time=t, right_time=u,
            cells=joint_cells(Counter({v: c*factor for v, c in
                Counter((p[t], p[u]) for p in paths).items()})))
            for t in range(length) for u in range(t, length)])


def successor(n, t, current, quantum, island):
    if t == n:
        return current
    if island:
        return min(t+1, n-t-1+int(quantum))
    return min(current+1, n)


def entropy_law(paths, factor, n, k, quantum):
    assert all(len(path) == n+1 for path in paths)
    rows, global_losses = [], []
    for t in range(n+1):
        following = min(t+1, n)
        counts = Counter((p[t], p[following]) for p in paths)
        marginal = Counter(p[t] for p in paths)
        total_coefficients = defaultdict(Fraction)
        for current in sorted(marginal):
            next_counts = Counter({v: c for (u, v), c in counts.items() if u == current})
            coefficients = entropy_coefficients(list(next_counts.values()))
            probability = Fraction(marginal[current], len(paths))
            for prime, coefficient in coefficients.items():
                total_coefficients[prime] += probability*coefficient
            hawking, island = [successor(n, t, current, quantum, is_island) for is_island in [False, True]]
            fractions = {v: Fraction(c, marginal[current]) for v, c in next_counts.items()}
            rows.append(dict(time=t, current=current, current_probability=str(probability),
                next=[dict(value=v, probability=str(fractions[v])) for v in sorted(fractions)],
                true_row_loss_nats=logexpr(coefficients), hawking_target=hawking, island_target=island,
                hawking_tv=str(1-fractions.get(hawking, 0)), island_tv=str(1-fractions.get(island, 0)),
                hawking_kl='zero' if fractions.get(hawking) == 1 else 'infinity',
                island_kl='zero' if fractions.get(island) == 1 else 'infinity'))
        global_losses.append(dict(time=t, loss_nats=logexpr(total_coefficients)))
    curve = [min(t, n-t+int(quantum)) for t in range(n+1)]
    saturation = Counter(next(t for t, entropy in enumerate(path)
        if entropy >= n-t+int(quantum)-1) for path in paths)
    return dict(integer_process=integer_law(paths, factor),
        catalog_multiplicity=1 << (k if quantum else 1+k),
        counts_unit='schedule_classes; catalog multiplicity cancels after checked spectral invariance',
        supported_rows=rows, hidden_schedule_cd_nats=global_losses,
        known_instance_cd_nats=[dict(time=t, loss_nats=logexpr({})) for t in range(n+1)],
        tropical_curve=curve, tropical_count=factor*sum(path == curve for path in paths),
        saturation_counts=count_cells(Counter({t: c*factor for t, c in saturation.items()})),
        hawking_mismatch_counts=[factor*sum(p[t+1] != successor(n, t, p[t], quantum, False)
            for p in paths) for t in range(n)],
        island_mismatch_counts=[factor*sum(p[t+1] != successor(n, t, p[t], quantum, True)
            for p in paths) for t in range(n)])


def expected_laws(trajectories, n, k, suffix_factor):
    laws = {f'primary_{branch}': entropy_law([p[f'entropy_{branch}'] for p in trajectories],
        suffix_factor, n, k, branch == 'quantum') for branch in BRANCHES}
    for branch in BRANCHES:
        laws[f'{branch}_averaged_diagnostic'] = integer_law(
            [p[f'entropy_{branch}_averaged'] for p in trajectories], suffix_factor)
    for field in ['rank_state0', 'logical_response_rank']:
        laws[field] = integer_law([p[field] for p in trajectories], suffix_factor)
    for criterion in CRITERIA:
        laws[criterion] = dict(integer_process=integer_law(
            [[row[criterion]['minimum'] for row in p['budgets']] for p in trajectories], suffix_factor),
            hp_counts=count_cells(Counter({t: c*suffix_factor for t, c in
                Counter(p['hp'][criterion] for p in trajectories).items()})))
    laws['same_time_entropy_recovery'] = [dict(time=t, branch=branch, criterion=criterion,
        cells=joint_cells(Counter({pair: count*suffix_factor for pair, count in
            Counter((p[f'entropy_{branch}'][t], p['budgets'][t][criterion]['minimum'])
                for p in trajectories).items()})))
        for t in range(n+1) for branch in BRANCHES for criterion in CRITERIA]
    laws['total_unsupported_row_rule'] = 'next_clock_same_entropy; terminal_same_clock_same_entropy'
    return laws


def interiors(hole):
    return [list(subset) for size in range(len(hole)+1) for subset in combinations(hole, size)]


def mask_of(wires):
    return sum(1 << q for q in wires)


def terminal_observables(access):
    classical = {r['s2_bits'] for r in access['conditioned_classical']}
    quantum = {r['s2_bits'] for r in access['conditioned_quantum']}
    averaged = {r['s2_bits'] for r in access['averaged_classical']}
    assert len(classical) == len(quantum) == len(averaged) == 1
    return dict(entropy_classical=next(iter(classical)), entropy_quantum=next(iter(quantum)),
        entropy_classical_averaged=next(iter(averaged)),
        entropy_quantum_averaged=access['quantum_purified']['access_s2_bits'],
        rank_state0=access['rank_state0'], logical_response_rank=access['logical_response_rank'],
        **{f'{criterion}_success': access[criterion]['success'] for criterion in CRITERIA})


def trajectory(first, n, cut_rows, profile_ids, accesses, identity, terminal):
    entropy = {branch: [] for branch in BRANCHES}
    averaged = {branch: [] for branch in BRANCHES}
    budgets, buyback, ranks, responses = [], [], [], []
    for cut in cut_rows:
        time = cut['time']
        index = identity if time == 0 else terminal if time == n else first
        selected = [accesses[profile_ids[index][mask]] for mask in cut['access_masks']]
        by_interior = list(zip(cut['interiors'], selected))
        empty_access = next(a for subset, a in by_interior if not subset)
        scalars = terminal_observables(empty_access)
        for branch in BRANCHES:
            entropy[branch].append(scalars[f'entropy_{branch}'])
            averaged[branch].append(scalars[f'entropy_{branch}_averaged'])
        ranks.append(scalars['rank_state0']); responses.append(scalars['logical_response_rank'])
        row = {}
        for criterion in CRITERIA:
            successful = [subset for subset, a in by_interior if a[criterion]['success']]
            assert successful, 'full physical access must reconstruct the diary'
            minimum = min(map(len, successful))
            witness = min(subset for subset in successful if len(subset) == minimum)
            excluded = [subset for subset, a in by_interior if len(subset) < minimum]
            assert all(not a[criterion]['success'] for subset, a in by_interior if len(subset) < minimum)
            row[criterion] = dict(minimum=minimum, witness=witness, excluded=excluded)
        budgets.append(row)
        beta = []
        for b in range(len(cut['hole'])+1):
            candidates = [(len(a['descriptive']['split_pairs']), subset)
                          for subset, a in by_interior if len(subset) == b]
            best, witness = min(candidates)
            beta.append(dict(b=b, minimum_split_pairs=best, witness=witness))
        buyback.append(beta)
    result = dict(first_class=first, budgets=budgets, buyback=buyback,
        rank_state0=ranks, logical_response_rank=responses,
        hp={criterion: next(t for t, row in enumerate(budgets) if row[criterion]['minimum'] == 0)
            for criterion in CRITERIA}, saturation={}, maximal_mixed_cuts={}, mismatches={})
    for branch in BRANCHES:
        quantum = branch == 'quantum'
        path = entropy[branch]
        assert all(abs(path[t+1]-path[t]) <= 1 for t in range(n))
        result[f'entropy_{branch}'] = path
        result[f'entropy_{branch}_averaged'] = averaged[branch]
        result['saturation'][branch] = next(t for t in range(n+1) if path[t] >= n-t+int(quantum)-1)
        result['maximal_mixed_cuts'][branch] = [t for t in range(n+1) if path[t] == t]
        for is_island, name in [(False, 'hawking'), (True, 'island')]:
            result['mismatches'][f'{branch}_{name}'] = [t for t in range(n)
                if path[t+1] != successor(n, t, path[t], quantum, is_island)]
        threshold = result['saturation'][branch]
        assert all(t in result['mismatches'][f'{branch}_hawking'] for t in range(threshold, n))
    return result


def identity_matrix(n):
    return tuple(tuple(g.ONE if i == j else g.ZERO for j in range(1 << n)) for i in range(1 << n))


def multiply_native(a, b):
    size = len(a)
    return g.gauge(tuple(tuple(g.total(g.mul(a[i][k], b[k][j]) for k in range(size))
        for j in range(size)) for i in range(size)))


def embed_one(a, n, wire):
    assert len(a) == 2 and 0 <= wire < n
    idle_mask = ((1 << n)-1) ^ (1 << wire)
    return tuple(tuple(a[(i >> wire) & 1][(j >> wire) & 1]
        if (i & idle_mask) == (j & idle_mask) else g.ZERO
        for j in range(1 << n)) for i in range(1 << n))


@lru_cache(maxsize=4)
def suffix_table(n, order, native, suffix_native):
    lookup = {a: i for i, a in enumerate(native)}
    assert len(lookup) == len(native)
    if n == 1:
        assert len(suffix_native) == 1
        table = [[i] for i in range(len(native))]
    else:
        assert n == 2 and sorted(order) == list(range(n))
        suffixes = [embed_one(a, n, order[1]) for a in suffix_native]
        table = [[lookup[multiply_native(b, a)] for b in suffixes] for a in native]
    for column in zip(*table):
        assert sorted(column) == list(range(len(native)))
    return table


def expected_emission_cases(n, k, native_by_h, profile_ids, accesses):
    assert (n, k) in {(1, 0), (2, 0), (2, 1)}
    native = tuple(row[1] for row in native_by_h[n])
    suffix_native = tuple(row[1] for row in native_by_h[n-1])
    identity = native.index(identity_matrix(n))
    full_access = [accesses[ids[(1 << n)-1]] for ids in profile_ids]
    terminal = terminal_observables(full_access[0])
    assert all(terminal_observables(a) == terminal for a in full_access)
    factor = len(suffix_native)
    cases = []
    for order in ([(0,)] if n == 1 else [(0, 1), (1, 0)]):
        cuts = []
        for t in range(n+1):
            radiation = list(order[:t]); hole = sorted(order[t:])
            subsets = interiors(hole)
            cuts.append(dict(time=t, radiation=radiation, hole=hole, interiors=subsets,
                access_masks=[mask_of(set(radiation) | set(subset)) for subset in subsets],
                class_selector='identity' if t == 0 else 'terminal_product' if t == n else 'first_draw'))
        table = suffix_table(n, order, native, suffix_native)
        trajectories = [trajectory(first, n, cuts, profile_ids, accesses, identity, table[first][0])
                        for first in range(len(native))]
        assert all(p['budgets'][-1][c]['minimum'] == 0 for p in trajectories for c in CRITERIA)
        hole_sizes = list(range(n, 0, -1)); counts = [len(native_by_h[h]) for h in hole_sizes]
        cases.append(dict(emission_order=list(order), draw_law=dict(hole_sizes=hole_sizes,
            class_counts=counts, coordinate_weights=[str(Fraction(1, c)) for c in counts],
            schedule_count=prod(counts), schedule_weight=str(Fraction(1, prod(counts))),
            identity_class=identity, law='independent_product_drawn_once_and_retained_across_clocks'),
            cuts=cuts, terminal_class_table=table,
            suffix_compression=dict(kind='all_full_access_profiles_have_same_terminal_observables',
                suffix_hole_size=n-1, suffix_class_count=factor, factor=factor,
                compressed_first_class_count=len(native), expanded_schedule_count=len(native)*factor,
                terminal_observables=terminal), trajectories=trajectories,
            laws=expected_laws(trajectories, n, k, factor)))
    return cases
