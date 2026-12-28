"""Exact joint logical-support optimization and compact minimum certificates.

Physical wires are LOW-first; input labels pack X then Z. Only blank Z
corrections are permitted. The kernel basis is used for explicit exclusions,
not as a replacement for the independent coset-support optimization.
"""
from collections import Counter

from .stabilizer import Pauli


def frame(n, word):
    columns = [Pauli(1 << q, 0) for q in range(n)] + [Pauli(0, 1 << q) for q in range(n)]
    for name, *wires in word:
        columns = [p.conjugate(name, wires) for p in columns]
    return dict(packed_columns=[p.x | (p.z << n) for p in columns],
                phase_columns=[p.phase for p in columns])


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            q = v.bit_length() - 1
            if q not in pivots:
                pivots[q] = v
                break
            v ^= pivots[q]
    return len(pivots)


def restrict_kernel(basis, coordinate):
    """Intersect a paired (input, actual output) basis with one output zero."""
    bit = 1 << coordinate
    pivot = next((v for v in basis if v[1] & bit), None)
    if pivot is None:
        return basis
    return tuple((a ^ pivot[0], b ^ pivot[1]) if b & bit else (a, b)
                 for a, b in basis if (a, b) != pivot)


def restrict_wire(basis, wire, n):
    return restrict_kernel(restrict_kernel(basis, wire), n + wire)


def coset_options(n, m, k, columns, active):
    common = [0]
    for q in range(m + k, n):
        common += [v ^ columns[n + q] for v in common]
    result = []
    for column in list(range(n, n + m)) + list(range(m)):
        options = [-1] * (1 << len(active))
        for correction, delta in enumerate(common):
            v = columns[column] ^ delta
            support = (v | (v >> n)) & ((1 << n) - 1)
            local = sum(1 << j for j, q in enumerate(active) if support & (1 << q))
            if options[local] < 0:
                options[local] = correction
        # Complete upward closure, with an attaining blank correction retained.
        for q in range(len(active)):
            bit = 1 << q
            for mask in range(len(options)):
                if mask & bit and options[mask] < 0:
                    options[mask] = options[mask ^ bit]
        result.append(options)
    return result


def slice_profile(n, m, k, columns, radiation):
    active = [q for q in range(n) if q not in radiation]
    h = len(active)
    basis = tuple((1 << j, columns[j]) for j in range(m + k)) + tuple(
        (1 << (n + j), columns[n + j]) for j in range(n))
    for q in radiation:
        basis = restrict_wire(basis, q, n)
    kernels = [basis] + [()] * ((1 << h) - 1)
    options = coset_options(n, m, k, columns, active)
    classical_bits = coherent_bits = 0
    beta = [None] * (h + 1)
    beta_witness = [None] * (h + 1)
    diary_mask, label_mask = (1 << m) - 1, (1 << (m + k)) - 1
    for mask in range(1 << h):
        if mask:
            bit = mask & -mask
            q = active[bit.bit_length() - 1]
            kernels[mask] = restrict_wire(kernels[mask ^ bit], q, n)
        ker = kernels[mask]
        c = all(not (v & diary_mask) for v, _ in ker)
        q = c and all(not ((v >> n) & diary_mask) for v, _ in ker)
        if c != all(options[d][mask] >= 0 for d in range(m)):
            raise AssertionError('classical coset/kernel duality failed')
        if q != all(option[mask] >= 0 for option in options):
            raise AssertionError('coherent coset/kernel duality failed')
        if c:
            classical_bits |= 1 << mask
        if q:
            coherent_bits |= 1 << mask
        e = rank(v & label_mask for v, _ in ker)
        r = rank(v & diary_mask for v, _ in ker)
        collision_count = (1 << (m + k)) * ((1 << e) - (1 << (e - r))) // 2
        grade = mask.bit_count()
        if beta[grade] is None or collision_count < beta[grade]:
            beta[grade], beta_witness[grade] = collision_count, mask
    def minimum(bits):
        return min((mask for mask in range(1 << h) if bits & (1 << mask)),
                   key=lambda mask: (mask.bit_count(), mask))
    cw, qw = minimum(classical_bits), minimum(coherent_bits)
    bc, bq = cw.bit_count(), qw.bit_count()
    if not bc <= bq:
        raise AssertionError('classical/coherent source order failed')
    width = (2 * n + 3) // 4
    negatives = []
    for mask, ker in enumerate(kernels):
        grade = mask.bit_count()
        if grade < bq:
            if grade < bc:
                bad = next(v for v, _ in ker if v & diary_mask)
            else:
                bad = next(v for v, _ in ker if (v | (v >> n)) & diary_mask)
            negatives.append(f'{bad:0{width}x}')
    return dict(radiation=list(radiation), active=active,
                successful_subset_bitsets=dict(classical=format(classical_bits, 'x'),
                                               coherent=format(coherent_bits, 'x')),
                minima=dict(descriptive=bc, operational_classical=bc, operational_coherent=bq),
                witnesses=dict(classical=dict(interior_mask=cw,
                                              corrections_z=[options[d][cw] for d in range(m)]),
                               coherent=dict(interior_mask=qw,
                                             corrections_z=[options[d][qw] for d in range(m)],
                                             corrections_x=[options[m + d][qw] for d in range(m)])),
                lower_bound=dict(classical_grade=bc, coherent_grade=bq,
                                 vector_hex_width=width, subset_count=len(negatives),
                                 bad_input_vectors_hex=''.join(negatives),
                                 order='increasing local subset mask with cardinality below coherent grade'),
                beta_by_grade=beta, beta_witness_masks=beta_witness)


def profile(n, m, k, signed_frame, schedule_index):
    identity = [1 << q for q in range(2 * n)]
    clocks = []
    for t in range(n + 1):
        row = slice_profile(n, m, k,
                            identity if t == 0 else signed_frame['packed_columns'], list(range(t)))
        row['time'] = t
        clocks.append(row)
    names = ['descriptive', 'operational_classical', 'operational_coherent']
    collapse = {name: next(t for t, row in enumerate(clocks) if row['minima'][name] == 0)
                for name in names}
    if any(clocks[0]['minima'][name] != m for name in names):
        raise AssertionError('clock zero is before scrambling')
    return dict(schedule_index=schedule_index, next_schedule_index=schedule_index,
                clocks=clocks, collapse_times=collapse)


def cohort(n, m, k, regime, frames):
    profiles = [profile(n, m, k, f, i) for i, f in enumerate(frames)]
    names = ['descriptive', 'operational_classical', 'operational_coherent']
    histograms = [dict(time=t, **{name: [sum(p['clocks'][t]['minima'][name] == b for p in profiles)
                                         for b in range(n - t + 1)] for name in names})
                  for t in range(n + 1)]
    joint = Counter(tuple(p['collapse_times'][name] for name in names) for p in profiles)
    return dict(n=n, m=m, k=k, regime=regime, sample_size=len(frames),
                formation='uniform unknown formation; coherent criterion retains inaccessible E_F',
                profiles=profiles, budget_histograms=histograms,
                joint_collapse_counts=[dict(times=list(times), count=count)
                                       for times, count in sorted(joint.items())],
                empirical_denominator=len(frames))


def experiment(source):
    n = source['n']
    words = [[source['gate_alphabet'][i] for i in w] for w in source['words']]
    frames = [frame(n, word) for word in words]
    cohorts = [cohort(n, m, k, regime, frames) for m in (1, 2)
               for regime, k in [('low', 1), ('extensive', n // 2)]]
    return dict(n=n, frames=frames, cohorts=cohorts)
