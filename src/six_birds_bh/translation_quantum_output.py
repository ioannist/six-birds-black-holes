"""Exact selected-output witness for the P9 translation quantum interface.

Source at the actual identity-emission cut t=1: Bell(Ref,P0) x Bell(E_F,P1).
P0 is radiation, P1 is Hole. The producer composes rectangular Kraus maps;
the checker uses independent analytic density entries for this fixed source.
"""
from itertools import product

import sympy as sp

from .layer_join import bits, index, placed, sparse


def contexts():
    gate = lambda name, *w: dict(kind='gate', name=name, wires=list(w))
    measure = lambda w: dict(kind='measure', name='z', wires=[w])
    swap = [gate('cx', 0, 2), gate('cx', 2, 0), gate('cx', 0, 2)]
    return [
        dict(name='zero_ancilla_identity', ancillas=0, output=0, word=[]),
        dict(name='fresh_output_swap', ancillas=1, output=2, word=swap),
        dict(name='native_phase_cancel_swap', ancillas=1, output=2,
             word=[gate('t', 0), gate('tdg', 0)]+swap),
        dict(name='measured_radiation_swap', ancillas=1, output=2,
             word=[measure(0)]+swap),
        dict(name='measured_old_wire_after_swap', ancillas=1, output=2,
             word=swap+[measure(0)]),
        dict(name='old_output_after_swap', ancillas=1, output=0, word=swap),
    ]


def source():
    ket = sp.zeros(16, 1)  # Ref, E_F, P0, P1
    for r, e in product(range(2), repeat=2):
        ket[index([r, e, r, e])] = sp.Rational(1, 2)
    return ket*ket.T


def phase_gate(width, name, wire):
    phase = (1+sp.I)/sp.sqrt(2) if name == 't' else (1-sp.I)/sp.sqrt(2)
    return sp.diag(*[phase if bits(j, width)[wire] else 1 for j in range(2**width)])


def family(context):
    a = context['ancillas']
    width = 2+a
    prep = sp.kronecker_product(sp.eye(4), sp.Matrix([1, 0])) if a else sp.eye(4)
    rows = {(): prep}
    for op in context['word']:
        if op['kind'] == 'gate':
            U = (phase_gate(width, op['name'], op['wires'][0])
                 if op['name'] in ('t', 'tdg') else placed(width, op['name'], op['wires']))
            rows = {h: (U*A).applyfunc(sp.simplify) for h, A in rows.items()}
        else:
            rows = {h+(b,): placed(width, 'z'+str(b), op['wires'])*A
                    for h, A in rows.items() for b in range(2)}
    return rows


def selector(width, keep):
    """Actual rectangular output Kraus maps, with complement traced once."""
    complement = [w for w in range(width) if w not in keep]
    maps = []
    for lost in product(range(2), repeat=len(complement)):
        D = sp.zeros(2**len(keep), 2**width)
        for col in range(2**width):
            b = bits(col, width)
            if tuple(b[w] for w in complement) == lost:
                D[index([b[w] for w in keep]), col] = 1
        maps.append(D)
    return maps


def discard(M, keep):
    return sum((D*M*D.T for D in selector((M.rows-1).bit_length(), keep)),
               sp.zeros(2**len(keep)))


def bell_fidelity(M):
    return sp.simplify((M[0, 0]+M[0, 3]+M[3, 0]+M[3, 3])/2)


def bill(context):
    gates = [op for op in context['word'] if op['kind'] == 'gate']
    t = sum(op['name'] in ('t', 'tdg') for op in gates)
    return dict(ancillas=context['ancillas'], instructions=len(context['word']),
                depth=len(context['word']), gates=len(gates), gate_layers=len(gates),
                measurement_rounds=len(context['word'])-len(gates), t_count=t, t_depth=t)


def build_certificate():
    rho = source()
    rows = []
    for context in contexts():
        operators = family(context)
        complete = sum((A.conjugate().T*A for A in operators.values()), sp.zeros(4))
        assert complete.applyfunc(sp.simplify) == sp.eye(4)
        width = 4+context['ancillas']
        branches = []
        for history, A in operators.items():
            Aref = sp.kronecker_product(sp.eye(4), A)
            full = (Aref*rho*Aref.conjugate().T).applyfunc(sp.simplify)
            # Keep arbitrary Ref/E_F, the actual Hole and the selected output.
            output = discard(full, [0, 1, 3, 2+context['output']])
            diary = discard(output, [0, 3])
            branches.append(dict(history=list(history), probability=str(sp.trace(full)),
                                 retained=sparse(output), diary_output=sparse(diary),
                                 formation_hole=sparse(discard(output, [1, 2])),
                                 classical_end=sparse(discard(full, [0, 1, 2, 3])),
                                 weighted_fidelity=str(bell_fidelity(diary))))
        total = sum((discard(sp.kronecker_product(sp.eye(4), A)*rho*
                             sp.kronecker_product(sp.eye(4), A).conjugate().T,
                             [0, 2+context['output']]) for A in operators.values()), sp.zeros(4))
        rows.append(dict(**context, bill=bill(context), branches=branches,
                         fidelity=str(bell_fidelity(total))))
    return dict(schema='bh-translation-quantum-output-v1', physical_wires=2,
                reference_wires=['Ref', 'E_F'], emission_order=[0, 1], clock=1,
                source=sparse(rho), contexts=rows,
                scope='Actual selected-output finite quantum source and native bills; '
                      'not unrestricted-channel optimality, physical infaller smoothness, '
                      'or a new interpreter-equivalence theorem.')
