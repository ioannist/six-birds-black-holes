"""Exact small density trajectories of the declared nonunitary twin.

Each original hole-local word is followed by trace-and-prepare on the newly
emitted wire. External reference/formation wires remain in the full density.
"""
import sympy as sp

from .circuits import DenseState, initial_state


def gate_matrix(total, name, wires):
    columns = []
    for b in range(1 << total):
        state = DenseState(total)
        state.vector = [sp.Integer(i == b) for i in range(1 << total)]
        state.gate(name, *wires)
        columns.append(sp.Matrix(state.vector))
    return sp.Matrix.hstack(*columns)


def marginal(rho, keep):
    total = rho.rows.bit_length() - 1
    keep = tuple(keep)
    other = tuple(q for q in range(total) if q not in keep)

    def index(a, b):
        return sum(((a >> j) & 1) << q for j, q in enumerate(keep)) + sum(
            ((b >> j) & 1) << q for j, q in enumerate(other))

    return sp.Matrix(1 << len(keep), 1 << len(keep),
                     lambda i, j: sum(rho[index(i, b), index(j, b)]
                                      for b in range(1 << len(other))))


def replace_emitted(rho, q):
    mask = 1 << q
    return sp.Matrix(rho.rows, rho.cols, lambda i, j:
                     sum(rho[(i & ~mask) | (b << q), (j & ~mask) | (b << q)]
                         for b in range(2)) / 2
                     if (i & mask) == (j & mask) else 0)


def encode_matrix(rho):
    entries = []
    for x in rho:
        a, b = map(sp.simplify, (sp.re(x), sp.im(x)))
        if not (a.is_Rational and b.is_Rational):
            raise ValueError('fixture density is not Gaussian rational')
        entries.append([str(a), str(b)])
    return dict(rows=rho.rows, cols=rho.cols, gaussian_rational_entries=entries)


def fixture(name, parameters, words):
    n = parameters['n']
    state = initial_state(DenseState, **parameters)
    total = state.n
    vector = sp.Matrix(state.vector)
    rho = vector * vector.conjugate().T
    initial = encode_matrix(rho)
    steps = []
    radiation = [encode_matrix(marginal(rho, ()))]
    for t, word in enumerate(words):
        old_and_external = list(range(t)) + list(range(n, total))
        before = marginal(rho, old_and_external)
        for gate in word:
            gate_name, *wires = gate
            if any(q < t or q >= n for q in wires):
                raise ValueError('word touches an emitted or external wire')
            u = gate_matrix(total, gate_name, wires)
            rho = (u * rho * u.conjugate().T).applyfunc(sp.simplify)
        evolved = encode_matrix(rho)
        rho = replace_emitted(rho, t)
        rad = marginal(rho, range(t + 1))
        # New wire first in this LOW-first coordinate list means old factor
        # first in the ordinary matrix Kronecker product old tensor I/2.
        returned = marginal(rho, [t] + old_and_external)
        if returned != sp.kronecker_product(before, sp.eye(2) / 2):
            raise AssertionError('actual old-radiation/reference return failed')
        if rad != sp.eye(1 << (t + 1)) / (1 << (t + 1)):
            raise AssertionError('actual radiation is not maximally mixed')
        steps.append(dict(time=t, hole_word=word, after_hole_word=evolved,
                          after_replacement=encode_matrix(rho),
                          old_and_external_wires=old_and_external,
                          old_reference_before=encode_matrix(before),
                          old_reference_plus_new=encode_matrix(returned),
                          radiation=encode_matrix(rad), entropy_bits=t + 1))
        radiation.append(encode_matrix(rad))
    if len(words) != n:
        raise ValueError('all emissions must be supplied')
    return dict(name=name, parameters=parameters, total_wires=total,
                initial_density=initial, steps=steps, radiation_by_clock=radiation,
                entropy_bits=list(range(n + 1)),
                discarded_emitted_qubits=n, prepared_mixed_qubits=n)


def fixtures():
    return [
        fixture('basis_zero', dict(n=1, m=1, k=0), [[]]),
        fixture('basis_one', dict(n=1, m=1, k=0, diary=1), [[]]),
        fixture('classical_formation', dict(n=2, m=1, k=1, diary=1, formation=1),
                [[['h', 0], ['cx', 0, 1]], [['s', 1]]]),
        fixture('quantum_reference', dict(n=2, m=1, k=0, quantum_diary=True),
                [[['h', 1], ['cx', 1, 0]], [['h', 1]]]),
        fixture('purified_classical_formation', dict(n=3, m=1, k=1, diary=1, purify_formation=True),
                [[['h', 2], ['cx', 2, 0]], [['h', 1], ['cx', 1, 2]], [['s', 2]]]),
        fixture('quantum_reference_and_EF', dict(n=3, m=1, k=1, quantum_diary=True,
                                                purify_formation=True),
                [[['s', 0], ['cx', 0, 2]], [['h', 1], ['cx', 1, 2]], [['h', 2]]]),
    ]
