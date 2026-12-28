#!/usr/bin/env python3
"""Independent signed-word/constraint-row-span audit of exact budget profiles.

No budget producer, coset optimizer or paired-kernel routine is imported.
Operator images come from the existing independent ensemble checker.  Success
is tested by input-coordinate row-span membership; beta is tested by rank
jumps, and its collision interpretation is crosschecked on the existing tiny
full-density fixtures.  This checker does not turn finite empirical counts
into a uniform-Clifford, IID-population or asymptotic statement.
"""
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

from check_ensemble_models import alphabet, image_row

ROOT = Path(__file__).resolve().parents[1]
MODEL = 'certificates/recovery/optimized_v1/models.json'
SOURCE = 'certificates/ensemble_v1/models.json'
NAMES = ('descriptive', 'operational_classical', 'operational_coherent')
SCOPE = 'Exact optimized finite empirical profiles; no uniform Clifford/IID/asymptotic claim'
FORMATION = 'uniform unknown formation; coherent criterion retains inaccessible E_F'
CONVENTIONS = dict(input_label='LOW n X bits, then n Z bits',
                   axis_order='all diary Z, then all diary X',
                   blank_coordinates='physical m+k through n-1; formation Z corrections forbidden',
                   clock_zero='original initial state before scrambling',
                   subset_bitsets='bit j denotes local active-wire subset mask j')


def require(test, message):
    if not test:
        raise ValueError(message)


def keys(value, expected, where):
    require(type(value) is dict and set(value) == set(expected), where + ': exact keys')


def natural(value, bound=None, where='natural'):
    require(type(value) is int and value >= 0 and (bound is None or value < bound), where)
    return value


def naturals(values, length, bound, where):
    require(type(values) is list and len(values) == length, where + ': length')
    for v in values:
        natural(v, bound, where)


def hexadecimal(text, bits, where):
    require(type(text) is str and re.fullmatch(r'0|[1-9a-f][0-9a-f]*', text) is not None,
            where + ': canonical hexadecimal')
    value = int(text, 16)
    require(value.bit_length() <= bits, where + ': high bits')
    return value


def read_json(path):
    def pairs(items):
        result = {}
        for k, v in items:
            require(k not in result, 'duplicate JSON key')
            result[k] = v
        return result
    def invalid(value):
        raise ValueError('noninteger JSON number: ' + value)
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_float=invalid, parse_constant=invalid)


def signed_columns(n, word):
    """Tensor-factor operator-image multiplication, not packed conjugate()."""
    rows = [((tuple(int(i == q) for i in range(n)) if kind == 0 else (0,) * n),
             (tuple(int(i == q) for i in range(n)) if kind == 1 else (0,) * n), 0)
            for kind in range(2) for q in range(n)]
    for gate in word:
        rows = [image_row(row, gate) for row in rows]
    return ([sum(bit << q for q, bit in enumerate(x)) |
             sum(bit << (n + q) for q, bit in enumerate(z)) for x, z, _ in rows],
            [phase for _, _, phase in rows])


def add_constraints(basis, rows):
    """Incremental low-pivot ROW span on input coordinates, never a kernel."""
    out = list(basis)
    for row in rows:
        while row:
            pivot = (row & -row).bit_length() - 1
            if out[pivot]:
                row ^= out[pivot]
            else:
                out[pivot] = row
                break
    return tuple(out)


def in_span(basis, row):
    while row:
        pivot = (row & -row).bit_length() - 1
        if not basis[pivot]:
            return False
        row ^= basis[pivot]
    return True


def projection_dimensions(basis, m, k):
    """dim(proj_XDF ker M), dim(proj_XD ker M) via independent rank jumps."""
    old_rank = sum(v != 0 for v in basis)
    diary = add_constraints(basis, (1 << q for q in range(m)))
    all_labels = add_constraints(diary, (1 << q for q in range(m, m + k)))
    return (sum(v != 0 for v in all_labels) - old_rank,
            sum(v != 0 for v in diary) - old_rank)


def constraint_rows(n, columns):
    return [sum(((v >> coordinate) & 1) << j for j, v in enumerate(columns))
            for coordinate in range(2 * n)]


def base_constraints(n, m, k, output_rows, radiation):
    basis = add_constraints((0,) * (2 * n), (1 << q for q in range(m + k, n)))
    for q in radiation:
        basis = add_constraints(basis, (output_rows[q], output_rows[n + q]))
    return basis


def check_positive(proof, coherent, n, m, k, columns, active, radiation, budget):
    expected = ('interior_mask', 'corrections_z', 'corrections_x') if coherent else (
        'interior_mask', 'corrections_z')
    keys(proof, expected, 'positive witness')
    mask = natural(proof['interior_mask'], 1 << len(active), 'positive subset mask')
    require(mask.bit_count() == budget, 'positive witness has minimum cardinality')
    access = sum(1 << q for q in radiation)
    access |= sum(1 << q for j, q in enumerate(active) if mask & (1 << j))
    outside = ((1 << n) - 1) ^ access
    for name, start in [('corrections_z', n)] + ([('corrections_x', 0)] if coherent else []):
        naturals(proof[name], m, 1 << (n - m - k), 'blank-only correction')
        for d, correction in enumerate(proof[name]):
            output = columns[start + d]
            for j in range(n - m - k):
                if correction & (1 << j):
                    output ^= columns[n + m + k + j]
            require(((output | (output >> n)) & outside) == 0,
                    'actual positive logical axis support is inside SAME access')
    return mask


def check_clock(row, n, m, k, columns, t):
    keys(row, ('radiation', 'active', 'successful_subset_bitsets', 'minima', 'witnesses',
               'lower_bound', 'beta_by_grade', 'beta_witness_masks', 'time'), 'clock')
    natural(row['time'], n + 1, 'clock time')
    require(row['time'] == t, 'clock ordering')
    radiation, active = list(range(t)), list(range(t, n))
    naturals(row['radiation'], t, n, 'radiation wires')
    naturals(row['active'], n - t, n, 'active wires')
    require(row['radiation'] == radiation and row['active'] == active, 'literal emission order')
    h, limit = n - t, 1 << (n - t)
    keys(row['successful_subset_bitsets'], ('classical', 'coherent'), 'subset bitsets')
    cbits = hexadecimal(row['successful_subset_bitsets']['classical'], limit, 'classical bitset')
    qbits = hexadecimal(row['successful_subset_bitsets']['coherent'], limit, 'coherent bitset')
    keys(row['minima'], NAMES, 'minima')
    for name in NAMES:
        natural(row['minima'][name], h + 1, 'budget')
    bc, bq = row['minima']['operational_classical'], row['minima']['operational_coherent']
    require(row['minima']['descriptive'] == bc <= bq, 'three source criteria/order')
    keys(row['witnesses'], ('classical', 'coherent'), 'witnesses')
    cw = check_positive(row['witnesses']['classical'], False, n, m, k, columns, active, radiation, bc)
    qw = check_positive(row['witnesses']['coherent'], True, n, m, k, columns, active, radiation, bq)
    negative = row['lower_bound']
    keys(negative, ('classical_grade', 'coherent_grade', 'vector_hex_width', 'subset_count',
                    'bad_input_vectors_hex', 'order'), 'lower bound')
    width = (2 * n + 3) // 4
    for field, expected in [('classical_grade', bc), ('coherent_grade', bq), ('vector_hex_width', width)]:
        require(type(negative[field]) is int and negative[field] == expected, 'negative ' + field)
    require(negative['order'] == 'increasing local subset mask with cardinality below coherent grade',
            'negative certificate subset order')
    count = sum(mask.bit_count() < bq for mask in range(limit))
    require(type(negative['subset_count']) is int and negative['subset_count'] == count,
            'all smaller subsets have explicit exclusions')
    text = negative['bad_input_vectors_hex']
    require(type(text) is str and len(text) == count * width and
            re.fullmatch('[0-9a-f]*', text) is not None, 'fixed-width negative encoding')
    naturals(row['beta_by_grade'], h + 1, None, 'beta counts')
    naturals(row['beta_witness_masks'], h + 1, limit, 'beta attaining masks')
    output_rows = constraint_rows(n, columns)
    bases = [None] * limit
    bases[0] = base_constraints(n, m, k, output_rows, radiation)
    best_c = best_q = None
    beta, beta_masks = [None] * (h + 1), [None] * (h + 1)
    offset = 0
    for mask in range(limit):
        if mask:
            bit = mask & -mask
            wire = active[bit.bit_length() - 1]
            bases[mask] = add_constraints(bases[mask ^ bit], (output_rows[wire], output_rows[n + wire]))
        basis = bases[mask]
        classical = all(in_span(basis, 1 << d) for d in range(m))
        quantum = classical and all(in_span(basis, 1 << (n + d)) for d in range(m))
        require(bool(cbits & (1 << mask)) == classical, 'classical row-span vs every subset bit')
        require(bool(qbits & (1 << mask)) == quantum, 'coherent row-span vs every subset bit')
        grade = mask.bit_count()
        if classical and (best_c is None or (grade, mask) < best_c):
            best_c = grade, mask
        if quantum and (best_q is None or (grade, mask) < best_q):
            best_q = grade, mask
        e, r = projection_dimensions(basis, m, k)
        require(0 <= r <= e <= m + k, 'rank-jump projection dimensions')
        collisions = (1 << (m + k)) * ((1 << e) - (1 << (e - r))) // 2
        if beta[grade] is None or collisions < beta[grade]:
            beta[grade], beta_masks[grade] = collisions, mask
        if grade < bq:
            v = int(text[offset:offset + width], 16)
            offset += width
            require(v.bit_length() <= 2 * n, 'negative input high bits')
            require(all((v & constraint).bit_count() % 2 == 0 for constraint in basis if constraint),
                    'negative input obeys blank-X/access-output-zero constraints')
            diary_x = v & ((1 << m) - 1)
            diary_z = (v >> n) & ((1 << m) - 1)
            require(bool(diary_x) if grade < bc else bool(diary_x or diary_z),
                    'negative input obstructs required classical/coherent diary coordinate')
    require(offset == len(text), 'every negative consumed exactly once')
    require(best_c == (bc, cw) and best_q == (bq, qw), 'minimum/tie-selected successful subset')
    require(row['beta_by_grade'] == beta and row['beta_witness_masks'] == beta_masks,
            'exact beta rank-jump minima and first attaining masks')
    if t == 0:
        require(bc == bq == m, 'original initial b(0)=m BEFORE word')
    if t == n:
        require(bc == bq == 0, 'terminal zero budgets')
    return limit


def check_cohort(cohort, n, m, k, regime, frames):
    keys(cohort, ('n', 'm', 'k', 'regime', 'sample_size', 'formation', 'profiles',
                  'budget_histograms', 'joint_collapse_counts', 'empirical_denominator'), 'cohort')
    for field, expected in [('n', n), ('m', m), ('k', k), ('sample_size', 128), ('empirical_denominator', 128)]:
        require(type(cohort[field]) is int and cohort[field] == expected, 'exact cohort ' + field)
    require(cohort['regime'] == regime and cohort['formation'] == FORMATION, 'formation regime/source')
    require(type(cohort['profiles']) is list and len(cohort['profiles']) == 128, 'all retained members')
    identity = [1 << q for q in range(2 * n)]
    joint, cells = Counter(), 0
    hist = [{name: [0] * (n - t + 1) for name in NAMES} for t in range(n + 1)]
    for i, profile in enumerate(cohort['profiles']):
        keys(profile, ('schedule_index', 'next_schedule_index', 'clocks', 'collapse_times'), 'profile')
        require(type(profile['schedule_index']) is int and profile['schedule_index'] == i and
                type(profile['next_schedule_index']) is int and profile['next_schedule_index'] == i,
                'same physical word at every clock')
        require(type(profile['clocks']) is list and len(profile['clocks']) == n + 1, 'all clocks')
        for t, row in enumerate(profile['clocks']):
            cells += check_clock(row, n, m, k, identity if t == 0 else frames[i], t)
            for name in NAMES:
                hist[t][name][row['minima'][name]] += 1
        keys(profile['collapse_times'], NAMES, 'collapse times')
        times = []
        for name in NAMES:
            actual = next(t for t, row in enumerate(profile['clocks']) if row['minima'][name] == 0)
            require(type(profile['collapse_times'][name]) is int and profile['collapse_times'][name] == actual,
                    'criterion-specific FIRST zero')
            require(all(row['minima'][name] == 0 for row in profile['clocks'][actual:]), 'radiation zero persists')
            times.append(actual)
        require(times[0] == times[1] <= times[2], 'three collapse boundaries')
        joint[tuple(times)] += 1
    require(type(cohort['budget_histograms']) is list and len(cohort['budget_histograms']) == n + 1,
            'all budget histogram clocks')
    for t, row in enumerate(cohort['budget_histograms']):
        keys(row, ('time',) + NAMES, 'histogram')
        require(type(row['time']) is int and row['time'] == t, 'histogram clock')
        for name in NAMES:
            naturals(row[name], n - t + 1, 129, 'empirical fibre counts')
            require(row[name] == hist[t][name] and sum(row[name]) == 128, 'all exact budget fibres/count denominator')
    expected_joint = [dict(times=list(times), count=count) for times, count in sorted(joint.items())]
    require(type(cohort['joint_collapse_counts']) is list, 'joint collapse histogram')
    for row in cohort['joint_collapse_counts']:
        keys(row, ('times', 'count'), 'joint collapse bin')
        naturals(row['times'], 3, n + 1, 'joint collapse times')
        natural(row['count'], 129, 'joint collapse count')
    require(cohort['joint_collapse_counts'] == expected_joint, 'all joint collapse fibres, no deduplication')
    return cells


def check_payload(data, source, source_sha256):
    """Pure supplied-data entry; source_sha256 is the retained file's byte hash."""
    keys(data, ('schema_version', 'scope', 'source_ensemble', 'conventions', 'experiments'), 'payload')
    require(type(data['schema_version']) is int and data['schema_version'] == 1 and data['scope'] == SCOPE,
            'scientific schema/scope')
    require(data['conventions'] == CONVENTIONS, 'input/chart/clock/correction conventions')
    require(type(source_sha256) is str and re.fullmatch('[0-9a-f]{64}', source_sha256) is not None, 'source byte hash')
    require(data['source_ensemble'] == dict(path=SOURCE, sha256=source_sha256), 'retained exact source binding')
    require(type(source) is dict and type(source.get('experiments')) is list and
            len(source['experiments']) == 3, 'retained source experiments')
    require(type(data['experiments']) is list and len(data['experiments']) == 3, 'all three n values')
    cells = 0
    for n, experiment, retained in zip((8, 10, 12), data['experiments'], source['experiments'], strict=True):
        keys(experiment, ('n', 'frames', 'cohorts'), 'experiment')
        require(type(experiment['n']) is int and experiment['n'] == n and
                type(retained['n']) is int and retained['n'] == n, 'literal n ordering')
        gates = alphabet(n)
        require(retained['gate_alphabet'] == gates and type(retained['sample_size']) is int and
                retained['sample_size'] == 128 and retained['word_length'] == 8 * n * n and
                retained['seed'] == 20261023 + n, 'retained word law parameters')
        require(type(retained['words']) is list and len(retained['words']) == 128, 'all128 retained words')
        require(type(experiment['frames']) is list and len(experiment['frames']) == 128, 'all128 signed frames')
        frames = []
        for raw, stored in zip(retained['words'], experiment['frames'], strict=True):
            naturals(raw, 8 * n * n, len(gates), 'literal gate indices')
            columns, phases = signed_columns(n, [gates[i] for i in raw])
            keys(stored, ('packed_columns', 'phase_columns'), 'signed frame')
            naturals(stored['packed_columns'], 2 * n, 1 << (2 * n), 'packed transport columns')
            naturals(stored['phase_columns'], 2 * n, 4, 'signed transport phases')
            require(stored['packed_columns'] == columns and stored['phase_columns'] == phases,
                    'independent full signed operator-image word reconstruction')
            frames.append(columns)
        require(type(experiment['cohorts']) is list and len(experiment['cohorts']) == 4, 'all four diary/formation cohorts')
        parameters = [(m, k, regime) for m in (1, 2) for regime, k in [('low', 1), ('extensive', n // 2)]]
        for cohort, (m, k, regime) in zip(experiment['cohorts'], parameters, strict=True):
            cells += check_cohort(cohort, n, m, k, regime, frames)
    require(cells == 5503488, 'complete exact subset-cell count')
    return dict(experiments=3, cohorts=12, profiles=1536, subset_cells=cells,
                full_signed_word_columns=True, independent_constraint_row_spans=True,
                every_smaller_subset_excluded=True, exact_empirical_fibre_counts=True,
                population_or_asymptotic_claim=False)


def check_tiny_beta():
    """Rank-jump counts versus actual conditioned density equalities, not producer beta."""
    from check_recovery_models import check_payload as check_tiny_recovery
    data = read_json(ROOT / 'certificates/recovery_v1/models.json')
    check_tiny_recovery(data)
    comparisons = 0
    for fixture in data['fixtures']:
        spec = fixture['spec']
        if not spec['primary']:
            continue  # Controlled-H is intentionally outside Clifford applicability.
        n, m, k = spec['n'], spec['m'], spec['k']
        word = []
        for t, clock in enumerate(fixture['clocks']):
            columns, _ = signed_columns(n, word)
            outputs = constraint_rows(n, columns)
            for cell in clock['cuts']:
                access = cell['access']
                basis = base_constraints(n, m, k, outputs, access)
                e, r = projection_dimensions(basis, m, k)
                count = (1 << (m + k)) * ((1 << e) - (1 << (e - r))) // 2
                require(count == cell['split_pair_count'], 'tiny actual-density diary-sensitive collision count')
                comparisons += 1
            if t < n:
                word += [[g['name'], *g['wires']] for g in spec['schedule'][t]['gates']]
    require(comparisons > 0, 'nonempty tiny split-count crosscheck')
    return comparisons


def check_tiny_coherent():
    """Compare row spans with original tiny source matrices retaining Ref/E_F.

    The old validator checks the complete source/density/Kraus/null records.
    This additional comparison rebuilds the physical word independently and
    never uses the field that omits E_F as a recovery criterion.
    """
    from itertools import combinations
    import sympy as sp
    from check_coherent_models import check_payload as check_tiny_payload, read_matrix
    data = read_json(ROOT / 'certificates/coherent_v1/models.json')
    checked = check_tiny_payload(data)
    comparisons = 0
    for fixture in data['fixtures']:
        spec = fixture['spec']
        require(spec['primary'] is True, 'coherent tiny comparison is primary Clifford')
        n, m, k = spec['n'], spec['m'], spec['k']
        word = []
        for t, clock in enumerate(fixture['clocks']):
            columns, _ = signed_columns(n, word)
            outputs = constraint_rows(n, columns)
            classical_winners, coherent_winners = [], []
            for cell in clock['cuts']:
                access = cell['access']
                basis = base_constraints(n, m, k, outputs, access)
                classical = all(in_span(basis, 1 << d) for d in range(m))
                quantum = classical and all(in_span(basis, 1 << (n + d)) for d in range(m))
                require(type(cell['decoupled']) is bool and quantum == cell['decoupled'],
                        'tiny quantum row span equals actual Ref/hole/E_F decoupling')
                size = 1 << len(access)
                dr = 1 << m
                reference_access = read_matrix(cell['reference_access'], dr * size, dr * size)
                # Actual Choi diagonal blocks: the original formation-averaged
                # classical classes, not fitted matrices or a budget field.
                averaged = [dr * reference_access[d * size:(d + 1) * size,
                                                   d * size:(d + 1) * size] for d in range(dr)]
                operational = all(a * b == sp.zeros(size) for a, b in combinations(averaged, 2))
                # check_tiny_payload independently checks original conditioned
                # descriptive success = averaged-class orthogonality on primary.
                require(classical == operational,
                        'tiny classical row span equals actual Choi-diagonal class orthogonality')
                if classical:
                    classical_winners.append(cell['interior'])
                if quantum:
                    coherent_winners.append(cell['interior'])
                comparisons += 1
            require(classical_winners and coherent_winners, 'tiny full access succeeds')
            bc = min(map(len, classical_winners))
            bq = min(map(len, coherent_winners))
            for name in ('descriptive', 'operational'):
                claim = clock['classical_budgets'][name]
                require(type(claim['minimum']) is int and claim['minimum'] == bc and
                        claim['witness'] in classical_winners and len(claim['witness']) == bc,
                        'tiny classical source minimum/witness matches row spans')
                require(claim['excluded'] == [cell['interior'] for cell in clock['cuts']
                                               if len(cell['interior']) < bc],
                        'tiny classical all-smaller source exclusions match row spans')
            claim = clock['coherent_budget']
            require(type(claim['minimum']) is int and claim['minimum'] == bq and
                    claim['witness'] in coherent_winners and len(claim['witness']) == bq,
                    'tiny coherent source minimum/witness matches row spans')
            require(claim['excluded'] == [cell['interior'] for cell in clock['cuts']
                                           if len(cell['interior']) < bq],
                    'tiny coherent all-smaller source exclusions match row spans')
            if t < n:
                for gate in spec['schedule'][t]['gates']:
                    word.append([gate['name'], *gate['wires']])
    require(comparisons == checked['subset_cells'], 'complete coherent tiny cell comparison')
    return dict(fixtures=checked['fixtures'], subset_cells=comparisons,
                actual_classical_density_criteria=True, complete_reference_EF_decoupling=True)


def main():
    manifest = read_json(ROOT / 'certificates/recovery/optimized_v1/manifest.json')
    keys(manifest, ('sources', 'artifacts'), 'manifest')
    expected_sources = {'scripts/run_budget_profiles.py', 'src/six_birds_bh/budget_profiles.py',
                        'src/six_birds_bh/stabilizer.py', SOURCE, 'certificates/ensemble_v1/manifest.json'}
    require(type(manifest['sources']) is dict and set(manifest['sources']) == expected_sources and
            type(manifest['artifacts']) is dict and set(manifest['artifacts']) == {MODEL}, 'exact manifest domains')
    for domain in ('sources', 'artifacts'):
        for name, digest in manifest[domain].items():
            require(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest) is not None and
                    hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, 'current full SHA: ' + name)
    source = read_json(ROOT / SOURCE)
    result = check_payload(read_json(ROOT / MODEL), source, manifest['sources'][SOURCE])
    result['tiny_actual_density_split_counts'] = check_tiny_beta()
    result['tiny_coherent_source_comparison'] = check_tiny_coherent()
    print('PASS exact optimized budget profiles:', json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
