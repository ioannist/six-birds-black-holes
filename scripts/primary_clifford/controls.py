"""Independent matrix-bearing controls for the exact P92 tiny ensemble.

Only the P93/P106 independent Gaussian/source engine is reused. No P92
producer arithmetic, tableau or numerical result is an expected-value source.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from . import sources as e
from . import dynamics

g = dynamics.g


def native_word(n, word):
    a = dynamics.identity_matrix(n)
    for gate in word:
        a = g.left_gate(a, gate)
    return a


def evolved_vector(ket, n, word):
    """Literal state evolution with unscaled H; return norm multiplier."""
    vector, scale = tuple(ket), 1
    for name, q, *tail in word:
        if name == 'h':
            vector = tuple(g.add(vector[i & ~(1 << q)],
                g.neg(vector[i | (1 << q)]) if (i >> q) & 1 else vector[i | (1 << q)])
                for i in range(len(vector)))
            scale *= 2
        elif name == 's':
            vector = tuple(g.mul((0, 1), v) if (i >> q) & 1 else v for i, v in enumerate(vector))
        else:
            assert name == 'cx' and len(tail) == 1
            t, = tail
            vector = tuple(vector[i ^ (1 << t)] if (i >> q) & 1 else vector[i]
                           for i in range(len(vector)))
    return vector, scale


def phase_control(native_by_h, groups):
    # Keep actual unscaled products, rather than quotienting phase away.
    word = [('h', 0), ('s', 0)]*3
    initial = (g.ONE, g.ZERO)
    vector, multiplier = evolved_vector(initial, 1, word)
    assert vector[1] == g.ZERO and vector[0] == (2, 2) and multiplier == 8
    # (2+2i)/sqrt(8) = exp(i*pi/4), with its sign and chronology derived.
    columns = []
    for j in range(2):
        column, scale = evolved_vector(tuple(g.ONE if i == j else g.ZERO for i in range(2)), 1, word)
        assert scale == multiplier; columns.append(column)
    assert columns == [(g.mul((2, 2), g.ONE), g.ZERO), (g.ZERO, (2, 2))]
    native = [r[1] for r in native_by_h[1]]
    identity = native.index(dynamics.identity_matrix(1))
    alphabet = g.generators(1)
    assert native_word(1, word) == native[identity]
    return dict(hole_size=1, word=[alphabet.index(gate) for gate in word], identity_class=identity,
                central_phase_power8=1, omitted_from_uniform_class_multiplicity=True)


def short_words(native_by_h):
    native = [r[1] for r in native_by_h[1]]
    counts = defaultdict(int)
    for gate in g.generators(1):
        counts[native.index(native_word(1, [gate]))] += 1
    assert set(counts.values()) != {Fraction(len(g.generators(1)), len(native))} or len(counts) != len(native)
    return dict(hole_size=1, word_length=1, word_count=len(g.generators(1)),
        class_counts=dynamics.count_cells(counts), uniform_class_weight=str(Fraction(1, len(native))),
        uniform_on_complete_group=False)


def orbit_fibers(native_by_h, pools):
    controls = []
    for n in [1, 2]:
        by_density = defaultdict(list)
        for index, (_, native, norm) in enumerate(native_by_h[n]):
            ket, scale = e.source(n, 0, native, norm)
            density = e.reduced(ket, scale, tuple(range(n)))
            by_density[pools.put(density)].append(index)
        assert sorted(i for group in by_density.values() for i in group) == list(range(len(native_by_h[n])))
        assert len({len(group) for group in by_density.values()}) == 1
        controls.append(dict(hole_size=n,
            state_fibers=[dict(density=key, classes=by_density[key]) for key in sorted(by_density)],
            uniform_group_not_replaced_by_state_weights=True))
    return controls


def same_state_control(native_by_h, source, pools):
    rows = native_by_h[2]; lookup = {a: i for i, (_, a, _) in enumerate(rows)}
    left = lookup[dynamics.identity_matrix(2)]
    right = lookup[native_word(2, [('cx', 0, 1)])]
    a, b = rows[left], rows[right]
    ket_a, norm_a = e.source(2, 0, a[1], a[2])
    ket_b, norm_b = e.source(2, 0, b[1], b[2])
    rho_a, rho_b = [e.reduced(ket, norm, (0, 1)) for ket, norm in [(ket_a, norm_a), (ket_b, norm_b)]]
    assert rho_a == rho_b
    profiles = source['n2_m1_k0']['source_profiles']
    accesses = source['access_pool']
    left_success, right_success = [accesses[profiles[index]['access_ids'][1]]['coherent']['success']
                                   for index in [left, right]]
    assert left_success and not right_success
    return dict(fixture_name='n2_m1_k0', emission_order=[0, 1], access_mask=1,
        left_class=left, right_class=right, shared_zero_state_density=pools.put(rho_a),
        left_coherent_success=left_success, right_coherent_success=right_success)


def mean_matrices(terms):
    # Uniform Clifford class counts are not powers of two. Cancel their odd
    # factors before invoking the independent engine's dyadic-matrix constructor.
    matrices = [a for coefficient, a in terms]
    assert terms and all(coefficient == 1 for coefficient, _ in terms)
    common = lcm(*(a.denominator for a in matrices))
    denominator = common*len(matrices)
    entries = [g.total(((common//a.denominator)*a.entries[i][0],
                        (common//a.denominator)*a.entries[i][1]) for a in matrices)
               for i in range(len(matrices[0].entries))]
    divisor = denominator
    for real, imag in entries:
        divisor = gcd(divisor, gcd(abs(real), abs(imag)))
    return e.matrix(matrices[0].qubits, denominator//divisor,
                    ((real//divisor, imag//divisor) for real, imag in entries))


def twirl_controls(native_by_h, fixtures, pools):
    result = []
    for fixture in fixtures:
        n, k = fixture['n'], fixture['k']
        rows = native_by_h[n]
        classical_terms, quantum_terms, ref_terms, physical_terms = [[], []], [], [], []
        for _, native, norm in rows:
            for d in range(2):
                ket, scale = e.source(n, k, native, norm, purified=True, diary=d)
                classical_terms[d].append((1, e.reduced(ket, scale, tuple(range(n)))))
            ket, scale = e.source(n, k, native, norm, quantum=True, purified=True)
            # Ref occupies the low selected bit in the exported matrix.
            quantum_terms.append((1, e.reduced(ket, scale, (n,)+tuple(range(n)))))
            ref_terms.append((1, e.reduced(ket, scale, (n,))))
            physical_terms.append((1, e.reduced(ket, scale, tuple(range(n)))))
        averages = [mean_matrices(terms) for terms in classical_terms]
        quantum = mean_matrices(quantum_terms)
        ref = mean_matrices(ref_terms); physical = mean_matrices(physical_terms)
        target = e.little_tensor(ref, physical)
        assert averages[0] == averages[1] and quantum == target
        # Every terminal access has the original known-instance criterion.
        full_mask = (1 << n)-1
        assert all(fixture['access_pool'][profile['access_ids'][full_mask]][c]['success']
                   for profile in fixture['source_profiles'] for c in dynamics.CRITERIA)
        result.append(dict(fixture_name=f'n{n}_m1_k{k}',
            averaged_classical=[dict(diary=d, density=pools.put(a)) for d, a in enumerate(averages)],
            averaged_quantum_ref_physical=pools.put(quantum), ref_product_physical=pools.put(target),
            classical_diaries_equal=True, quantum_ref_decoupled=True,
            all_known_instance_terminal_budgets_zero=True))
    return result


def formation_control(native_by_h, pools):
    n, k = 2, 1
    word = [('h', 1), ('cx', 0, 1), ('h', 1)]
    alphabet = g.generators(n); native = native_word(n, word)
    rows = native_by_h[n]; index = [r[1] for r in rows].index(native)
    norm = g.normalization(native)
    ket, scale = e.source(n, k, native, norm, quantum=True, purified=True)
    r = e.reduced(ket, scale, (n,)); hole = e.reduced(ket, scale, (1,))
    hole_ef = e.reduced(ket, scale, (1, n+1))
    rh = e.reduced(ket, scale, (n, 1)); rhef = e.reduced(ket, scale, (n, 1, n+1))
    product_hole, product_hole_ef = e.little_tensor(r, hole), e.little_tensor(r, hole_ef)
    assert rh == product_hole and rhef != product_hole_ef
    baseline, baseline_scale = e.source(n, k, dynamics.identity_matrix(n), 1, quantum=True)
    bell = e.reduced(baseline, baseline_scale, (n, 0))
    corrections = []
    for formation in range(1 << k):
        conditioned, scale = e.source(n, k, native, norm, quantum=True, formation=formation)
        correction = [('s', 0)]*(2*formation)
        corrected, multiplier = evolved_vector(conditioned, n+1, correction)
        density = e.reduced(corrected, scale*multiplier, (n, 0))
        assert density == bell
        corrections.append(dict(formation=formation, word=[alphabet.index(gate) for gate in correction],
            corrected_ref_access=pools.put(density)))
    return dict(fixture_name='n2_m1_k1', class_index=index,
        word=[alphabet.index(gate) for gate in word], access_mask=1,
        ref_hole_density=pools.put(rh), ref_product_hole_density=pools.put(product_hole),
        ref_hole_ef_density=pools.put(rhef), ref_product_hole_ef_density=pools.put(product_hole_ef),
        conditioned_corrections=corrections, bell_target=pools.put(bell),
        hole_only_decoupled=True, full_complement_decoupled=False)


def hidden_host_controls(cases_by_fixture):
    result = []
    for name in ['n2_m1_k0', 'n2_m1_k1']:
        for case in cases_by_fixture[name]:
            for branch in dynamics.BRANCHES:
                law = case['laws'][f'primary_{branch}']
                first = law['integer_process']['marginals'][1]['cells']
                loss = next(row['loss_nats'] for row in law['hidden_schedule_cd_nats'] if row['time'] == 0)
                assert loss['prime_coefficients'], 'actual hidden-schedule conditional loss is positive'
                result.append(dict(fixture_name=name, emission_order=case['emission_order'], branch=branch, time=0,
                    next_counts=first, true_row_loss_nats=loss,
                    known_instance_loss_nats=dynamics.logexpr({})))
    return result


def expected_controls(native_by_h, source, cases_by_fixture, groups):
    pools = e.Pools()
    fixtures = [dict(f, access_pool=source['access_pool']) for f in source['fixtures']]
    mapped = {f'n{f["n"]}_m1_k{f["k"]}': f for f in source['fixtures']}
    mapped['access_pool'] = source['access_pool']
    result = dict(projective_phase=phase_control(native_by_h, groups),
        short_uniform_words=short_words(native_by_h),
        state_orbit_fibers=orbit_fibers(native_by_h, pools),
        same_state_different_recovery=same_state_control(native_by_h, mapped, pools),
        unknown_schedule_twirl=twirl_controls(native_by_h, fixtures, pools),
        formation_ef=formation_control(native_by_h, pools),
        hidden_schedule_positive_cd=hidden_host_controls(cases_by_fixture))
    return result, pools.matrices
