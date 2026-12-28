"""Exact relative-boundary-frame and two-copy scrambling controls.

The continuous MM-to-Haar law is a mathematical derivation, not a sampled
claim. This control checks its actual Gram observable on a finite exact
unitary two-design, and independently exposes the Ref/E_F moment readout.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product

import sympy as sp

from . import native_source as ns
from .circuits import Gate


def clean(m):
    return sp.ImmutableMatrix(m.applyfunc(sp.simplify))


def phase_key(m):
    first = next(x for x in m if x != 0)
    phase = sp.conjugate(first) / sp.sqrt(sp.simplify(first * sp.conjugate(first)))
    return tuple(clean(phase * m))


def cliffords():
    """Actual shortest H/S words, with only global phase quotiented in BFS."""
    seen = set()
    queue = deque([((), sp.eye(2))])
    result = []
    gates = [(name, ns.word_matrix(1, (Gate(name, (0,)),))) for name in ('h', 's')]
    while queue:
        word, u = queue.popleft()
        key = phase_key(u)
        if key in seen:
            continue
        seen.add(key)
        result.append((word, clean(u)))
        for name, g in gates:
            queue.append((word + (name,), clean(g * u)))
    if len(result) != 24:
        raise ValueError('single-qubit Clifford coverage')
    return result


def pauli_signature(u):
    paulis = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
              sp.diag(1, -1))
    sig = []
    for p in paulis:
        image = clean(u * p * u.conjugate().T)
        sig.append(next(sign * (j + 1) for j, q in enumerate(paulis)
                        for sign in (1, -1) if image == sign * q))
    return tuple(sig)


def relative_signature(left, right):
    inverse = {abs(v): (j + 1) * (1 if v > 0 else -1) for j, v in enumerate(left)}
    return tuple((1 if v > 0 else -1) * inverse[abs(v)] for v in right)


def two_copy_twirl(unitaries):
    out = sp.zeros(16)
    for u in unitaries:
        v = sp.kronecker_product(u, u)
        for p, q, i, j in product(range(4), repeat=4):
            out[4 * i + j, 4 * p + q] += v[i, p] * sp.conjugate(v[j, q]) / len(unitaries)
    return clean(out)


def source_means(r, f, z, a, b):
    n = r * f * z
    if n != a * b or n <= 1:
        raise ValueError('nontrivial physical dimension factorization')
    alpha = F(b * (a * a - 1), n * n - 1)
    beta = F(a * (b * b - 1), n * n - 1)
    eta = 1 - F(1, r * r)
    joint = beta + alpha / (r * f)
    complement = alpha / f + beta / r
    energy = beta * eta
    return dict(r=r, f=f, z=z, a=a, b=b, N=n,
                mean_joint_purity=str(joint), mean_complement_purity=str(complement),
                mean_decoupling_energy=str(energy), contracted_input_trace_norm=str(eta),
                trace_tail_numerator=str(r * b * f * energy),
                formation_omitted_numerator=str(r * b * energy))


def state_column_control():
    identity = ns.word_matrix(2, ())
    copied = ns.word_matrix(2, (Gate('cx', (0, 1)),))
    # Original coherent diary on physical D,Z, with Ref retained; access D.
    def complement(u):
        v = sp.zeros(8, 1)  # Ref,D,Z
        for r, a, b in product(range(2), repeat=3):
            v[4 * r + 2 * a + b] = u[2 * a + b, 2 * r] / sp.sqrt(2)
        rho = v * v.conjugate().T
        rc = sp.zeros(4)
        for r, s, b, c, a in product(range(2), repeat=5):
            rc[2 * r + b, 2 * s + c] += rho[4 * r + 2 * a + b, 4 * s + 2 * a + c]
        hole = sp.zeros(2)
        for b, c, r in product(range(2), repeat=3):
            hole[b, c] += rc[2 * r + b, 2 * r + c]
        defect = clean(rc - sp.kronecker_product(sp.eye(2) / 2, hole))
        return dict(complement=ns.encode_matrix(clean(rc)),
                    defect=ns.encode_matrix(defect), energy=str(sp.simplify(sp.trace(defect * defect))))
    return dict(first_column=ns.encode_matrix(identity[:, 0]),
                identity=complement(identity), cnot=complement(copied),
                source='same zero-input state, different coherent diary channel')


def build():
    words = cliffords()
    # Noncommuting positive frame lengths; inverses are exact rational matrices.
    p = sp.Matrix([[2, 1], [1, 2]])
    q = sp.Matrix([[3, sp.I], [-sp.I, 3]])
    gauge = ns.word_matrix(1, (Gate('h', (0,)), Gate('s', (0,))))
    reference = clean(gauge * p)
    records = []
    signatures = []
    full_recovery = []
    for word, u in words:
        sig = pauli_signature(u)
        signatures.append(sig)
        output = clean(gauge * u * q)
        raw = reference.row_join(output)
        gram = clean(raw.conjugate().T * raw)
        cross = gram[:2, 2:]
        relative = clean(p.inv() * cross * q.inv())
        records.append(dict(word=list(word), matrix=ns.encode_matrix(u), signature=list(sig),
                            reference=ns.encode_matrix(reference), output=ns.encode_matrix(output),
                            full_gram=ns.encode_matrix(gram), relative=ns.encode_matrix(relative)))
        inverse = ns.native_inverse(tuple(Gate(g, (0,)) for g in word))
        decoded = clean(ns.word_matrix(1, inverse) * u)
        bell = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
        returned = clean(sp.kronecker_product(decoded, sp.eye(2)) * bell)
        fidelity = sp.simplify((bell.conjugate().T * returned)[0] * (returned.conjugate().T * bell)[0])
        full_recovery.append(dict(inverse_word=[g.name for g in inverse],
                                  returned=ns.encode_matrix(returned), bell_fidelity=str(fidelity)))
    counts = Counter(relative_signature(x, y) for x, y in product(signatures, repeat=2))
    dimensions = ((2, 1, 1, 1, 2), (2, 1, 1, 2, 1), (1, 2, 2, 2, 2),
                  (2, 1, 2, 2, 2), (2, 2, 1, 2, 2), (2, 2, 2, 4, 2),
                  (2, 1, 4, 4, 2), (2, 2, 4, 4, 4))
    return dict(schema='relative-frame-scrambling-source-v1',
                scope=dict(continuous_MM_Haar_law_computed=False,
                           exact_finite_control_order=2, balanced_unitary_channel=True,
                           finite_Haar_unitaries_have_exact_native_codes=False,
                           physical_evaporation_claim=False, hardness_or_smoothness_claim=False,
                           full_formation_reference_retained=True, old_models_run=False),
                positive_frames=dict(P=ns.encode_matrix(p), Q=ns.encode_matrix(q),
                                     Pinv=ns.encode_matrix(p.inv()), Qinv=ns.encode_matrix(q.inv())),
                cliffords=records, full_radiation_recovery=full_recovery,
                independent_pair_counts=[dict(signature=list(k), count=counts[k]) for k in sorted(counts)],
                locked_pair_counts=[dict(signature=[1, 2, 3], count=24)],
                two_copy_twirl=ns.encode_matrix(two_copy_twirl([u for _, u in words])),
                coherent_source_moments=[source_means(*dims) for dims in dimensions],
                state_column_control=state_column_control())
