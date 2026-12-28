"""Exact microscopic emitter, returning retained native sources at every cut.

Qutrit cells distinguish vacuum from both occupied polarizations. Sparse
physical kets avoid allocating the exponentially larger ambient qutrit space.
This is an accessible-port Hamiltonian model, not gravitational port creation.
"""
from itertools import product

import sympy as sp

from .circuits import Gate
from .native_source import NativeHistory, NativeSourceSpec, prepare_state
from .statuses import matrix, scalar, simple


def local_laws():
    n = sp.diag(0, 1, 1)
    p1 = sp.diag(0, 0, 1)
    x = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    h = sp.Matrix([[0, 0, 0], [0, 1, 1], [0, 1, -1]]) / sp.sqrt(2)
    # Each A/pi is an actual one/two-cell Hermitian generator. Its spectral
    # projection gives the displayed exp(-i A); no logical state is consulted.
    laws = {
        'h': ((n-h)/2, sp.eye(3)-(n-h)),
        's': (-p1/2, sp.eye(3)+(sp.I-1)*p1),
        't': (-p1/4, sp.eye(3)+((1+sp.I)/sp.sqrt(2)-1)*p1),
    }
    pcx = sp.kronecker_product(p1, (n-x)/2)
    laws['cx'] = (pcx, sp.eye(9)-2*pcx)
    q = sp.zeros(9)
    for s in (1, 2):
        q[3*s, s] = q[s, 3*s] = 1
    pulse = sp.eye(9)-q*q-sp.I*q
    return laws, q, pulse


def sparse_ket(ket):
    return [dict(config=list(k), amplitude=scalar(v)) for k, v in sorted(ket.items()) if v != 0]


def act(ket, op, slots):
    """Place an ACTUAL qutrit matrix on memory/output cells, preserving refs."""
    out = {}
    for key, value in ket.items():
        col = 0
        for slot in slots:
            col = 3*col+key[slot]
        for row in range(op.rows):
            if op[row, col] == 0:
                continue
            target = list(key)
            digits = row
            for slot in reversed(slots):
                target[slot] = digits % 3
                digits //= 3
            target = tuple(target)
            out[target] = out.get(target, 0)+op[row, col]*value
    return {k: sp.simplify(v) for k, v in out.items() if sp.simplify(v) != 0}


def radiation(ket, n, emitted):
    d = 2**len(emitted)
    out = sp.zeros(d)
    kept = tuple(n+w for w in emitted)
    lost = tuple(j for j in range(2*n+(2 if n else 0)) if j not in kept)
    for key, a in ket.items():
        i = 0
        for slot in kept:
            assert key[slot] in (1, 2)
            i = 2*i+key[slot]-1
        for other, b in ket.items():
            if any(key[j] != other[j] for j in lost):
                continue
            j = 0
            for slot in kept:
                j = 2*j+other[slot]-1
            out[i, j] += a*sp.conjugate(b)
    return simple(out)


def specifications():
    return [
        ('original_CDBA_order', 4, (2, 3, 1, 0),
         ((('h', 0), ('cx', 0, 1), ('t', 1), ('s', 3)),
          (('cx', 1, 3), ('h', 0), ('t', 3)),
          (('h', 1), ('cx', 1, 0)), (('t', 0),))),
        ('reverse_two_wire', 2, (1, 0),
         ((('h', 0), ('cx', 0, 1)), (('t', 0),))),
        ('empty_boundary', 0, (), ()),
    ]


def build_case(spec, laws, pulse):
    name, n, order, words = spec
    history = NativeHistory(NativeSourceSpec(n, tuple(range(n+1)), order),
        tuple(tuple(Gate(g[0], tuple(g[1:])) for g in word) for word in words))
    if n:
        initial = prepare_state(history, 0, m=1, k=1,
                                quantum_diary=True, purify_formation=True).ket
        ket = {}
        for j, value in enumerate(initial):
            if value:
                b = tuple((j >> (n+1-q)) & 1 for q in range(n+2))
                ket[tuple(x+1 for x in b[:n])+(0,)*n+b[n:]] = value
    else:
        ket = {(): sp.Integer(1)}
    cuts = []
    native_count = t_count = 0
    for t in range(n+1):
        cuts.append(dict(clock=t, physical_ket=sparse_ket(ket),
            radiation=matrix(radiation(ket, n, order[:t])),
            memory_particles=n-t, outgoing_particles=t,
            logical_native_gates=native_count, logical_T_gates=t_count,
            additional_exchange_pulses=t))
        if t < n:
            for token in words[t]:
                ket = act(ket, laws[token[0]][1], token[1:])
                native_count += 1
                t_count += int(token[0] == 't')
            w = order[t]
            ket = act(ket, pulse, (w, n+w))
    return dict(name=name, n=n, emission_order=list(order),
                words=[[list(g) for g in word] for word in words], cuts=cuts,
                references=['Ref', 'E_F'] if n else [])


def build_certificate():
    laws, q, pulse = local_laws()
    return dict(schema='bh-dual-rail-endpoint-v1',
        cell_order=['vacuum', 'occupied_0', 'occupied_1'],
        local_native={name: dict(generator_div_pi=matrix(a), propagator=matrix(u))
                      for name, (a, u) in laws.items()},
        exchange_generator=matrix(q), exchange_pulse=matrix(pulse),
        cases=[build_case(s, laws, pulse) for s in specifications()],
        controls=dict(occupied_output=matrix(pulse[:, 5]),
                      both_vacuum=matrix(pulse[:, 0]),
                      zero_area_pulse=matrix(sp.eye(9)[:, 3])),
        scope='Exact finite accessible-port Hamiltonian algebra and retained native '
              'source examples, with actual Ref/E_F and empty memory cells. '
              'No gravitational port, continuum field encoder, physical energy '
              'calibration, evaporation/Page clock or apparatus budget is supplied.',
        gravity_port_earned=False, field_energy_calibrated=False, old_model_runs=0)
