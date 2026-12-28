#!/usr/bin/env python3
"""Exact original-source P77 finite corroboration, using the frozen numeric contract.

Only Gaussian arithmetic, native forward ket propagation and partial trace are
reused. No budget, diary criterion, tableau or decoder helper supplies outputs.
The independent SymPy matrix audit is a separate root-authored implementation.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, product
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
PROTOCOL_PATH = ROOT / 'review/exploration/P77_TWO_COORD_NUMERIC_PROTOCOL.json'
PROTOCOL_SHA = '47bdfebb335890d1aa369c6dc40aa3a30de97de5d7732de2e9b6a51dbb2f1c6c'
ARITHMETIC_PATH = ROOT / 'src/six_birds_bh/partial_cut_arithmetic.py'
KERNEL_PATH = ROOT / 'review/exploration/P77_TWO_COORD_KERNEL_BUNDLE.json'
DEFAULT_OUTPUT = ROOT / 'review/exploration/P77_TWO_COORD_NUMERIC_MODELS.json'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

assert sha(PROTOCOL_PATH) == PROTOCOL_SHA, 'frozen source contract changed'
PROTOCOL = json.loads(PROTOCOL_PATH.read_text())
from six_birds_bh import partial_cut_arithmetic as a
ZERO = (F(0), F(0))
ONE = (F(1), F(0))

def csum(values):
    out = ZERO
    for value in values:
        out = a.add(out, value)
    return out

def zero_matrix(n):
    return [[ZERO for _ in range(n)] for _ in range(n)]

def mscale(matrix, factor):
    return [[(factor*x, factor*y) for x, y in row] for row in matrix]

def msum(matrices):
    assert matrices
    size = len(matrices[0])
    return [[csum(m[i][j] for m in matrices) for j in range(size)] for i in range(size)]

def average(matrices):
    return mscale(msum(matrices), F(1, len(matrices)))

def mmul(left, right):
    n = len(left)
    assert len(right) == n
    return [[csum(a.mul(left[i][k], right[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]

def trace(matrix):
    return csum(matrix[i][i] for i in range(len(matrix)))

def overlap(left, right):
    real, imag = trace(mmul(left, right))
    assert imag == 0 and real >= 0
    return real

def kron(left, right):
    d = len(right)
    return [[a.mul(left[i//d][j//d], right[i%d][j%d])
             for j in range(len(left)*d)] for i in range(len(left)*d)]

def encscalar(z):
    return [str(F(z[0])), str(F(z[1]))]

def encmat(matrix):
    return [[encscalar(z) for z in row] for row in matrix]

def state(n, formation_width, prefix, diary=None, formation=None, purified=False):
    if diary is not None:
        assert formation is not None and not purified
        total, initial, preparation = n, diary+(formation << 1), []
    else:
        total = n+1+(formation_width if purified else 0)
        initial = 0 if purified else formation << 1
        preparation = [('h', 0), ('cx', 0, n)]
        if purified and formation_width:
            preparation += [('h', 1), ('cx', 1, n+1)]
    vector = [a.ZERO]*(1 << total)
    vector[initial] = a.ONE
    vector, h = a.apply_word(vector, preparation+prefix)
    assert sum(x*x+y*y for x, y in vector) == 1 << h
    return vector, h, total

def encket(s):
    vector, h, total = s
    return dict(qubits=total, hadamard_denominator_power=h,
                numerator=[[i, int(x), int(y)] for i, (x, y) in enumerate(vector) if (x, y) != a.ZERO])

def reduced(s, wires):
    vector, h, total = s
    assert len(set(wires)) == len(wires) and all(0 <= q < total for q in wires)
    raw = a.reduced(vector, wires, total)
    matrix = [[(F(x, 1 << h), F(y, 1 << h)) for x, y in row] for row in raw]
    assert trace(matrix) == ONE
    assert all(matrix[i][j] == a.conj(matrix[j][i]) for i, j in product(range(len(matrix)), repeat=2))
    return matrix

def spectrum(matrix):
    square = mmul(matrix, matrix)
    purity, imag = trace(square)
    assert imag == 0 and purity > 0 and square == mscale(matrix, purity)
    assert purity.numerator == 1 and purity.denominator & (purity.denominator-1) == 0
    exponent = purity.denominator.bit_length()-1
    return dict(purity=str(purity), flat=True, flat_rank=1 << exponent, entropy_bits=exponent)

def subsets(wires):
    wires = sorted(wires)
    return [list(cell) for size in range(len(wires)+1) for cell in combinations(wires, size)]

def decoupling(s, n, observed):
    total = s[2]
    comp = [q for q in range(n) if q not in observed]+list(range(n+1, total))
    ref = reduced(s, [n])
    assert ref == [[(F(1, 2), F(0)), ZERO], [ZERO, (F(1, 2), F(0))]]
    rest = reduced(s, comp)
    actual = reduced(s, [n]+comp)
    target = kron(rest, ref)
    first = None
    norm = F(0)
    for i, j in product(range(len(actual)), repeat=2):
        difference = a.add(actual[i][j], a.neg(target[i][j]))
        norm += difference[0]**2+difference[1]**2
        if difference != ZERO and first is None:
            first = dict(row=i, column=j, difference=encscalar(difference))
    assert (norm == 0) == (first is None) == (actual == target)
    return dict(kept_order=[n]+comp, complement_order=comp, reference_density=encmat(ref),
                complement_density=encmat(rest), actual=encmat(actual), product=encmat(target),
                first_defect=first, defect_squared_norm=str(norm))

def access_row(n, fw, radiation, interior, classical, quantum, purified):
    observed = sorted(set(radiation) | set(interior))
    unobserved = [q for q in range(n) if q not in observed]
    cs = {(d, f): reduced(classical[d, f], observed) for d in range(2) for f in range(1 << fw)}
    averaged = {d: average([cs[d, f] for f in range(1 << fw)]) for d in range(2)}
    pairs = [dict(formation_left=f, formation_right=g, equal=cs[0, f] == cs[1, g],
                  overlap=str(overlap(cs[0, f], cs[1, g]))) for f, g in product(range(1 << fw), repeat=2)]
    descriptive = all(not cell['equal'] for cell in pairs)
    operational = overlap(averaged[0], averaged[1]) == 0
    qcond = {f: reduced(quantum[f], [n]+observed) for f in range(1 << fw)}
    qavg = reduced(purified, [n]+observed)
    qidentity = qavg == average([qcond[f] for f in range(1 << fw)])
    assert qidentity
    deco = decoupling(purified, n, observed)
    return dict(interior=interior, observed=observed, unobserved=unobserved,
                classical_conditioned=[dict(diary=d, formation=f, density=encmat(cs[d, f]))
                                       for d in range(2) for f in range(1 << fw)],
                classical_averaged=[dict(diary=d, density=encmat(averaged[d])) for d in range(2)],
                cross_diary_pairs=pairs, classical_descriptive_success=descriptive,
                classical_operational_success=operational,
                quantum_conditioned_ref_access=[dict(formation=f, density=encmat(qcond[f])) for f in range(1 << fw)],
                quantum_averaged_ref_access=encmat(qavg), quantum_formation_average_identity=qidentity,
                coherent_decoupling=deco, coherent_success=deco['first_defect'] is None)

def budget_rows(rows):
    names = {'descriptive': 'classical_descriptive_success', 'operational': 'classical_operational_success',
             'coherent': 'coherent_success'}
    result, minimal, excluded = {}, {}, {}
    for name, success in names.items():
        winners = [row['interior'] for row in rows if row[success]]
        assert winners, 'actual full physical access must be checked, never installed'
        bound = min(map(len, winners))
        result[name] = bound
        minimal[name] = [js for js in winners if len(js) == bound]
        excluded[name] = []
        for grade in range(bound):
            failures = [row['interior'] for row in rows if len(row['interior']) == grade]
            assert all(not row[success] for row in rows if len(row['interior']) == grade)
            excluded[name].append(dict(grade=grade, interiors=failures))
    return dict(**result, minimal_interiors=minimal, excluded_below=excluded)

def cut_row(fixture, clock):
    n, fw = fixture['n'], fixture['formation_width']
    prefix = [tuple(g) for g in fixture['first_word']] if clock else []
    radiation = fixture['emission'][:clock]
    hole = sorted(set(range(n))-set(radiation))
    classical = {(d, f): state(n, fw, prefix, diary=d, formation=f) for d in range(2) for f in range(1 << fw)}
    quantum = {f: state(n, fw, prefix, formation=f) for f in range(1 << fw)}
    purified = state(n, fw, prefix, purified=True)
    rows = [access_row(n, fw, radiation, js, classical, quantum, purified) for js in subsets(hole)]
    crad = {(d, f): reduced(classical[d, f], radiation) for d in range(2) for f in range(1 << fw)}
    spectra = dict(classical_conditioned=[dict(diary=d, formation=f, **spectrum(crad[d, f]))
                                        for d in range(2) for f in range(1 << fw)],
                   classical_formation_averaged=[dict(diary=d, **spectrum(average([crad[d, f] for f in range(1 << fw)])))
                                                for d in range(2)],
                   quantum_conditioned=[dict(formation=f, **spectrum(reduced(quantum[f], radiation))) for f in range(1 << fw)],
                   quantum_formation_averaged=spectrum(reduced(purified, radiation)))
    return dict(clock=clock, executed_word=[list(g) for g in prefix], radiation=radiation, hole=hole,
                classical_sources=[dict(diary=d, formation=f, ket=encket(classical[d, f]))
                                   for d in range(2) for f in range(1 << fw)],
                quantum_conditioned_sources=[dict(formation=f, ket=encket(quantum[f])) for f in range(1 << fw)],
                quantum_purified_source=encket(purified), access_rows=rows,
                radiation_entropies=spectra, budgets=budget_rows(rows))

def partitions(keys):
    groups = {}
    for index, key in enumerate(keys):
        groups.setdefault(key, []).append(index)
    return sorted(groups.values(), key=lambda group: group[0])

def factorable(groups, diary_labels):
    return all(len({diary_labels[i] for i in group}) == 1 for group in groups)

def prediction_family(fixture, cuts, classical):
    n, fw = fixture['n'], fixture['formation_width']
    labels = list(product(range(2), range(1 << fw))) if classical else list(range(1 << fw))
    paths = []
    for index, label in enumerate(labels):
        key = 'classical_conditioned' if classical else 'quantum_conditioned'
        values = [cut['radiation_entropies'][key][index]['entropy_bits'] for cut in cuts]
        paths.append(dict(diary=label[0], formation=label[1], entropy_bits=values) if classical else
                     dict(formation=label, entropy_bits=values))
    baseline = paths[0]['entropy_bits']
    assert all(row['entropy_bits'] == baseline for row in paths), 'earned original conditioned-catalog constancy'
    laws = {name: [] for name in ('true', 'hawking', 'swapped_true')}
    for c, s in product(range(n+1), repeat=2):
        if c == n:
            for name in laws:
                laws[name].append([c, s, c, s])
        else:
            laws['true'].append([c, s, c+1, baseline[c+1]])
            laws['hawking'].append([c, s, c+1, min(s+1, n)])
            laws['swapped_true'].append([c, s, c+1, (baseline[c+1]+1) % (n+1)])
    maps = {name: {(c, s): (d, t) for c, s, d, t in rows} for name, rows in laws.items()}
    scores = []
    for c in range(n+1):
        views = [[c, row['entropy_bits'][c]] for row in paths]
        next_views = [[min(c+1, n), row['entropy_bits'][min(c+1, n)]] for row in paths]
        losses, groups, factors = {}, {}, {}
        for name, law in maps.items():
            predicted = [law[tuple(v)] for v in views]
            losses[name] = '0' if all(tuple(v) == p for v, p in zip(next_views, predicted)) else 'inf'
            groups[name] = partitions([(tuple(v), p) for v, p in zip(views, predicted)])
            if classical:
                factors[name] = factorable(groups[name], [label[0] for label in labels])
        score = dict(clock=c, views=views, next_views=next_views, loss=losses, advice_partitions=groups)
        if classical:
            score['diary_fiber_constant'] = factors
        scores.append(score)
    return dict(source_variant=PROTOCOL['prediction_source_variant_strings']['classical' if classical else 'quantum'],
                paths=paths, laws=laws, cut_scores=scores)

def fixture_row(spec):
    cuts = [cut_row(spec, c) for c in range(spec['n']+1)]
    fw = spec['formation_width']
    return dict(**spec,
                catalog_prior=[dict(diary=d, formation=f, mass=str(F(1, 2*(1 << fw))))
                               for d in range(2) for f in range(1 << fw)],
                formation_prior=[dict(formation=f, mass=str(F(1, 1 << fw))) for f in range(1 << fw)],
                cuts=cuts, prediction=dict(classical=prediction_family(spec, cuts, True),
                                          quantum=prediction_family(spec, cuts, False)))

def controls(fixtures):
    out = {name: [] for name in PROTOCOL['shape']['controls']}
    for fixture in fixtures:
        labels = fixture['catalog_prior']
        masses = [F(row['mass']) for row in labels]
        diaries = [row['diary'] for row in labels]
        score = fixture['prediction']['classical']['cut_scores'][0]
        legal = score['advice_partitions']['true']
        injected = partitions([(tuple(view), label['diary']) for view, label in zip(score['views'], labels)])
        full_success = sum(mass for mass, diary in zip(masses, diaries) if diary == 0)
        injected_success = sum(masses)
        out['illegal_diary_advice'].append(dict(fixture=fixture['id'], clock=0,
            legal_advice_diary_factorable=factorable(legal, diaries),
            injected_advice_diary_factorable=factorable(injected, diaries),
            constant_guess_full_prior_success=str(full_success), diary_injected_success=str(injected_success)))
        initial_radiation = next(row for row in fixture['cuts'][0]['access_rows'] if row['interior'] == [])
        out['point_prior'].append(dict(fixture=fixture['id'], clock=0, point_label=[0, 0], constant_guess=0,
            on_point_success='1', on_full_prior_success=str(full_success),
            full_catalog_radiation_recovery=initial_radiation['classical_operational_success']))
        for cut, sc in zip(fixture['cuts'], fixture['prediction']['classical']['cut_scores']):
            if cut['budgets']['operational'] > 0 and sc['loss']['hawking'] == 'inf' and sc['loss']['true'] == '0':
                out['law_fix_without_recovery'].append(dict(fixture=fixture['id'], clock=cut['clock'],
                    hawking_loss=sc['loss']['hawking'], true_loss=sc['loss']['true'],
                    operational_budget=cut['budgets']['operational'], coherent_budget=cut['budgets']['coherent']))
        terminal = fixture['cuts'][-1]
        access = next(row for row in terminal['access_rows'] if row['interior'] == [])
        states = {(row['diary'], row['formation']): row['density'] for row in access['classical_conditioned']}
        out['terminal_physical_vs_spectral'].append(dict(fixture=fixture['id'], clock=terminal['clock'],
            radiation_classical_operational=access['classical_operational_success'],
            spectral_diary_factorable=fixture['prediction']['classical']['cut_scores'][-1]['diary_fiber_constant']['true'],
            physical_diary_pair_distinct=states[0, 0] != states[1, 0]))
        conditioned = fixture['prediction']['quantum']['paths'][0]['entropy_bits']
        averaged = [cut['radiation_entropies']['quantum_formation_averaged']['entropy_bits'] for cut in fixture['cuts']]
        out['formation_variant_separation'].append(dict(fixture=fixture['id'],
            conditioned_quantum_entropy_path=conditioned, formation_averaged_quantum_entropy_path=averaged,
            different=conditioned != averaged))
    return out

def run():
    fixtures = [fixture_row(spec) for spec in PROTOCOL['fixtures']]
    expected = PROTOCOL['derived_coverage_expected_from_fixture_sizes']
    rows = [row for fixture in fixtures for cut in fixture['cuts'] for row in cut['access_rows']]
    assert sum(len(f['cuts']) for f in fixtures) == expected['cut_rows']
    assert len(rows) == expected['legal_access_rows']
    assert sum(len(r['classical_conditioned']) for r in rows) == expected['conditional_classical_access_matrices']
    assert sum(len(r['quantum_conditioned_ref_access']) for r in rows) == expected['conditional_quantum_ref_access_matrices']
    return dict(schema=PROTOCOL['artifact_schema'], conventions=PROTOCOL['conventions'], fixtures=fixtures,
                controls=controls(fixtures), metadata=dict(producer_sha256=sha(__file__), protocol_sha256=sha(PROTOCOL_PATH),
                    kernel_bundle_sha256=sha(KERNEL_PATH), arithmetic_source=str(ARITHMETIC_PATH.relative_to(ROOT)),
                    arithmetic_source_sha256=sha(ARITHMETIC_PATH), arithmetic_reuse=PROTOCOL['producer_reuse_policy'],
                    independence_claim=PROTOCOL['metadata_independence_claim'], compiler_invocations=0, scope=PROTOCOL['scope']))


# P83 owned API alias; numerical run() and all other original bodies are unchanged.
produce = run
