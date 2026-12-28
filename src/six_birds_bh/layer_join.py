"""Exact common-source temporal layer witness; no old model runs.

Producer uses whole Kraus-operator composition, fresh ancilla preparation,
and final trace.  The checker independently evolves density entries through
the chronology.  Source is Bell(+/-) on physical 0,1 times Bell on Ref,2.
"""
from itertools import product
import sympy as sp


LIMITS = dict(length=8, native_instructions=5, native_gate_layers=4,
              native_gates=4, native_measurements=2, native_t_gates=0,
              infaller_primitives=1)


def contexts():
    tick = lambda t: dict(kind='tick', clock=t)
    gate = lambda t, name, *w: dict(kind='gate', clock=t, name=name, wires=list(w))
    z = lambda t: dict(kind='measure', clock=t, name='z', wires=[0])
    end = [gate(2, 'cx', 0, 1), gate(2, 'h', 0), z(2)]
    return [
        dict(name='idle', ancillas=0, word=[]),
        dict(name='current_z', ancillas=0, word=[tick(0), z(1)]),
        dict(name='decode', ancillas=0, word=[tick(0), tick(1)] + end),
        dict(name='inserted_z', ancillas=0, word=[tick(0), z(1), tick(1)] + end),
        dict(name='private_dephase', ancillas=0,
             word=[tick(0), dict(kind='infaller', clock=1, name='dephase', wires=[0]), tick(1)] + end),
        dict(name='retained_ancilla', ancillas=1,
             word=[tick(0), gate(1, 'cx', 0, 3), tick(1), gate(2, 'cx', 0, 3)] + end),
    ]


def bits(x, width):
    return [(x >> (width - 1 - j)) & 1 for j in range(width)]


def index(xs):
    return sum(v << (len(xs) - 1 - j) for j, v in enumerate(xs))


def placed(width, name, wires):
    if name == 'h':
        local = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
    elif name == 'cx':
        local = sp.Matrix(4, 4, lambda i, j: int(i == (j ^ (j >> 1))))
    elif name in ('z0', 'z1'):
        local = sp.diag(1, 0) if name == 'z0' else sp.diag(0, 1)
    else:
        raise ValueError(name)
    out = sp.zeros(2**width)
    for col in range(2**width):
        b = bits(col, width)
        k = index([b[w] for w in wires])
        for j in range(2**len(wires)):
            if local[j, k] == 0:
                continue
            target = b.copy()
            for w, v in zip(wires, bits(j, len(wires)), strict=True):
                target[w] = v
            out[index(target), col] = local[j, k]
    return out


def source(diary):
    v = sp.zeros(16, 1)
    for r, a in product(range(2), repeat=2):
        v[index([r, a, a, r])] = sp.Rational((-1)**(diary*a), 2)
    return v * v.T


def operator_rows(width, op):
    if op['kind'] == 'tick':
        return [(None, [sp.eye(2**width)])]
    if op['kind'] == 'gate':
        return [(None, [placed(width, op['name'], op['wires'])])]
    z = [placed(width, 'z'+str(b), op['wires']) for b in range(2)]
    return [(None, z)] if op['kind'] == 'infaller' else [(b, [z[b]]) for b in range(2)]


def whole_family(context):
    a = context['ancillas']
    width = 3+a
    rows = {(): [sp.eye(2**width)]}
    for op in context['word']:
        rows = {h+(outcome,): [B*A for A in row for B in current]
                for h, row in rows.items() for outcome, current in operator_rows(width, op)}
    prep = sp.kronecker_product(sp.eye(8), sp.Matrix([1, 0])) if a else sp.eye(8)
    traces = [sp.kronecker_product(sp.eye(8), sp.Matrix([[int(b == j) for j in range(2)]]))
              for b in range(2)] if a else [sp.eye(8)]
    return {h: [D*A*prep for A in row for D in traces] for h, row in rows.items()}


def sparse(M):
    entries = []
    for i in range(M.rows):
        for j in range(M.cols):
            v = sp.simplify(M[i, j])
            if v != 0:
                if not v.is_Rational:
                    raise AssertionError('fixture output must be exact rational')
                entries.append([i, j, str(v)])
    return dict(size=M.rows, entries=entries)


def prefix_laws(histories, probabilities, length):
    levels = []
    for t in range(length+1):
        values = {}
        for h, p in zip(histories, probabilities, strict=True):
            values[h[:t]] = values.get(h[:t], sp.Integer(0)) + p
        levels.append(values)
    return levels


def run_case(context, operators, diary):
    rho = source(diary)
    histories = list(operators)
    branches = []
    for row in operators.values():
        ops = [sp.kronecker_product(sp.eye(2), A) for A in row]
        branches.append(sum((A*rho*A.conjugate().T for A in ops), sp.zeros(16)))
    probabilities = [sp.simplify(sp.trace(B)) for B in branches]
    assert sum(probabilities) == 1
    levels = prefix_laws(histories, probabilities, len(context['word']))
    chains = []
    for h in histories:
        value = sp.Integer(1)
        for t in range(len(context['word'])):
            den = levels[t][h[:t]]
            # Null row is the ORIGINAL-prior next-prefix law, never a target.
            row = levels[t+1][h[:t+1]] / den if den else levels[t+1][h[:t+1]]
            value *= row
        chains.append(str(value))
    return dict(diary=diary, branches=[sparse(B) for B in branches],
                probabilities=list(map(str, probabilities)), chain_weights=chains,
                prefixes=[[[list(h), str(p)] for h, p in level.items()] for level in levels],
                handlers=[str(sum(p for j, p in enumerate(probabilities) if mask >> j & 1))
                          for mask in range(2**len(histories))],
                tagged_branches=[sparse(B/6) for B in branches],
                joint_masses=[str(p/12) for p in probabilities])


def build_certificate():
    rows = []
    for c in contexts():
        ops = whole_family(c)
        complete = sum((A.conjugate().T*A for row in ops.values() for A in row), sp.zeros(8))
        assert complete.applyfunc(sp.simplify) == sp.eye(8)
        rows.append(dict(**c, histories=[list(h) for h in ops],
                         hidden_per_history=[len(row) for row in ops.values()],
                         runs=[run_case(c, ops, d) for d in range(2)]))
    return dict(schema='bh-formed-layer-join-v1', physical_wires=3, reference_wires=1,
                ancilla_cap=1, limits=LIMITS, local_body_bound=1, precision=4,
                context_mass='1/6', source_mass='1/2',
                source=[sparse(source(d)) for d in range(2)], contexts=rows,
                scope='One independently selected completed chronology on the SAME correlated '
                      'quantum source; exact finite checks, not a continuum observer or finite-shot law oracle.')
