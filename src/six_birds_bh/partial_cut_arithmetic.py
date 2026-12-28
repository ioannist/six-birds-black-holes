"""Exploration only: native signed Clifford elimination and exact source returns.

No producer/model imports. Gaussian integer arithmetic checks literal gate words
independently of signed-tableau updates; H is represented unnormalized and its
common sqrt(2) denominator is tracked. This is finite computation, not Lean.
"""
from dataclasses import dataclass
from itertools import product
import json


@dataclass(frozen=True)
class P:
    r: int
    x: int
    z: int


def pmul(a, b):
    return P((a.r + b.r + 2 * (a.z & b.x).bit_count()) % 4,
             a.x ^ b.x, a.z ^ b.z)


def upd(p, g):
    name, q, *tail = g
    x, z, r = p.x, p.z, p.r
    xb, zb = (x >> q) & 1, (z >> q) & 1
    if name == 'h':
        r += 2 * xb * zb
        x ^= (xb ^ zb) << q
        z ^= (xb ^ zb) << q
    elif name in ('s', 'sdg'):
        r += (1 if name == 's' else 3) * xb
        z ^= xb << q
    elif name == 'x':
        r += 2 * zb
    elif name == 'z':
        r += 2 * xb
    elif name == 'cx':
        t = tail[0]
        assert q != t
        x ^= xb << t
        z ^= ((z >> t) & 1) << q
    else:
        raise ValueError(g)
    return P(r % 4, x, z)


def after(p, word):
    for g in word:
        p = upd(p, g)
    return p


def symp(p, q):
    return ((p.x & q.z).bit_count() + (p.z & q.x).bit_count()) % 2


def hermitian(p):
    return (p.r + (p.x & p.z).bit_count()) % 2 == 0


def diagonalize(rows, n):
    """All commuting rows, including zero/dependent/signed rows; no ancillas."""
    rows = list(rows)
    assert all(hermitian(p) for p in rows)
    assert all(symp(p, q) == 0 for p in rows for q in rows)
    active, word, pivots = list(range(n)), [], []

    def emit(g):
        nonlocal rows
        word.append(g)
        rows = [upd(p, g) for p in rows]

    while True:
        mask = sum(1 << q for q in active)
        chosen = next((i for i, p in enumerate(rows) if (p.x | p.z) & mask), None)
        if chosen is None:
            break
        pivot = next(q for q in active if (rows[chosen].x | rows[chosen].z) >> q & 1)
        for q in active:
            p = rows[chosen]
            if p.x >> q & 1:
                if p.z >> q & 1:
                    emit(('sdg', q))
                emit(('h', q))
        for q in active:
            if q != pivot and rows[chosen].z >> q & 1:
                emit(('cx', q, pivot))
        assert rows[chosen].x == 0
        assert rows[chosen].z & mask == 1 << pivot
        assert all(p.x >> pivot & 1 == 0 for p in rows)
        pivots.append(pivot)
        active.remove(pivot)
    assert all(p.x == 0 and p.r % 2 == 0 for p in rows)
    assert len(word) <= 3 * n * (n + 1) // 2
    return word, rows, pivots


def compile_frames(xs, zs, n):
    """Canonical paired frames -> exact +X/+Z on selected named outputs."""
    xs, zs = list(xs), list(zs)
    k = len(xs)
    assert len(zs) == k
    assert all(hermitian(p) for p in xs + zs)
    assert all(symp(xs[i], xs[j]) == symp(zs[i], zs[j]) == 0
               and symp(xs[i], zs[j]) == (i == j)
               for i in range(k) for j in range(k))
    active, word, outputs = list(range(n)), [], []

    def emit(g):
        nonlocal xs, zs
        assert all(q in active for q in g[1:])
        word.append(g)
        xs = [upd(p, g) for p in xs]
        zs = [upd(p, g) for p in zs]

    for i in range(k):
        mask = sum(1 << q for q in active)
        pivot = next(q for q in active if (zs[i].x | zs[i].z) >> q & 1)
        before = len(word)
        for q in active:
            if zs[i].x >> q & 1:
                if zs[i].z >> q & 1:
                    emit(('sdg', q))
                emit(('h', q))
        for q in active:
            if q != pivot and zs[i].z >> q & 1:
                emit(('cx', q, pivot))
        if zs[i].r == 2:
            emit(('x', pivot))
        assert zs[i] == P(0, 0, 1 << pivot)
        assert xs[i].x >> pivot & 1
        for q in active:
            if q == pivot:
                continue
            if xs[i].z >> q & 1:
                emit(('sdg' if xs[i].x >> q & 1 else 'h', q))
            if xs[i].x >> q & 1:
                emit(('cx', pivot, q))
        if xs[i].z >> pivot & 1:
            emit(('sdg', pivot))
        if xs[i].r == 2:
            emit(('z', pivot))
        assert xs[i] == P(0, 1 << pivot, 0)
        assert zs[i] == P(0, 0, 1 << pivot)
        assert len(word) - before <= 5 * len(active)
        assert all((p.x | p.z) & (1 << pivot) == 0 for p in xs[i+1:] + zs[i+1:])
        outputs.append(pivot)
        active.remove(pivot)
    assert len(word) <= 5 * sum(n-j for j in range(k))
    return word, outputs


def solve_span(columns, target):
    """GF(2) column solve retaining original-column provenance."""
    basis = {}
    for j, c in enumerate(columns):
        trace = 1 << j
        while c:
            pivot = c.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = c, trace
                break
            c0, t0 = basis[pivot]
            c, trace = c ^ c0, trace ^ t0
    trace = 0
    while target:
        pivot = target.bit_length() - 1
        if pivot not in basis:
            return None
        c, t = basis[pivot]
        target, trace = target ^ c, trace ^ t
    return trace


def restrict(p, wires):
    def pack(bits):
        return sum(((bits >> q) & 1) << j for j, q in enumerate(wires))
    return P(p.r, pack(p.x), pack(p.z))


def clean(p, stabilizers, observed, n):
    complement = [q for q in range(n) if q not in observed]
    def tail_bits(a):
        t = restrict(a, complement)
        return t.x | (t.z << len(complement))
    coeffs = solve_span([tail_bits(s) for s in stabilizers], tail_bits(p))
    if coeffs is None:
        return None
    for j, s in enumerate(stabilizers):
        if coeffs >> j & 1:
            p = pmul(p, s)
    assert tail_bits(p) == 0
    return restrict(p, observed)


# Independent exact Gaussian-integer native circuit semantics.
ZERO, ONE = (0, 0), (1, 0)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0], -a[1]


def iphase(a, r):
    return (a, (-a[1], a[0]), neg(a), (a[1], -a[0]))[r % 4]


def apply_word(v, word):
    v, hs = list(v), 0
    for name, q, *tail in word:
        if name == 'cx':
            t = tail[0]
            v = [v[j ^ ((1 << t) if j >> q & 1 else 0)] for j in range(len(v))]
        else:
            old = v[:]
            for j in range(len(v)):
                bit = j >> q & 1
                if name == 'h':
                    a, b = old[j & ~(1 << q)], old[j | (1 << q)]
                    v[j] = add(a, neg(b) if bit else b)
                elif name == 'x':
                    v[j] = old[j ^ (1 << q)]
                elif bit:
                    v[j] = iphase(old[j], {'s': 1, 'sdg': 3, 'z': 2}[name])
            hs += name == 'h'
    return v, hs


def native_intertwines(n, word, p, result):
    columns = []
    for b in range(1 << n):
        v = [ZERO] * (1 << n)
        v[b] = ONE
        columns.append(apply_word(v, word)[0])
    for a in range(1 << n):
        for b in range(1 << n):
            left = iphase(columns[b ^ p.x][a], p.r + 2 * (p.z & b).bit_count())
            aa = a ^ result.x
            right = iphase(columns[b][aa], result.r + 2 * (result.z & aa).bit_count())
            assert left == right


def reduced(v, observed, n):
    complement = [q for q in range(n) if q not in observed]
    def merge(a, b):
        return sum(((a >> j) & 1) << q for j, q in enumerate(observed)) | \
               sum(((b >> j) & 1) << q for j, q in enumerate(complement))
    return [[sum_gauss(mul(v[merge(a,c)], conj(v[merge(b,c)]))
                       for c in range(1 << len(complement)))
             for b in range(1 << len(observed))]
            for a in range(1 << len(observed))]


def sum_gauss(values):
    acc = ZERO
    for a in values:
        acc = add(acc, a)
    return acc


def source_word_on(word, mapping):
    return [tuple([g[0]] + [mapping[q] for q in g[1:]]) for g in word]


def exact_classical_success(word, observed, n, k, f):
    rhos = []
    for d in range(1 << k):
        catalog = []
        for formation in range(1 << f):
            v = [ZERO] * (1 << n)
            v[d | (formation << k)] = ONE
            v, _ = apply_word(v, word)
            catalog.append(reduced(v, observed, n))
        rhos.append([[sum_gauss(r[a][b] for r in catalog)
                      for b in range(1 << len(observed))]
                     for a in range(1 << len(observed))])
    return all(sum_gauss(mul(rhos[d][a][b], rhos[e][b][a])
                        for a in range(1 << len(observed))
                        for b in range(1 << len(observed))) == ZERO
               for d in range(1 << k) for e in range(d))


def coherent_ket(word, n, k, f):
    # Physical wires 0..n-1; untouched diary refs then formation purifiers.
    prep = []
    for j in range(k + f):
        prep.extend([('h', n+j), ('cx', n+j, j)])
    v = [ZERO] * (1 << (n+k+f))
    v[0] = ONE
    return apply_word(v, prep + list(word))


def exact_decoupled(v, n, k, f, observed):
    c = [q for q in range(n) if q not in observed] + list(range(n+k, n+k+f))
    rho = reduced(v, list(range(n, n+k)) + c, n+k+f)
    dimr, dimc = 1 << k, 1 << len(c)
    for r, s, a, b in product(range(dimr), range(dimr), range(dimc), range(dimc)):
        actual = rho[r | (a << k)][s | (b << k)]
        marginal = sum_gauss(rho[t | (a << k)][t | (b << k)] for t in range(dimr))
        expected = marginal if r == s else ZERO
        if (dimr*actual[0], dimr*actual[1]) != expected:
            return False
    return True


def verify_source(word, n, k, f, observed):
    blanks = [after(P(0, 0, 1 << j), word) for j in range(k+f, n)]
    zs = [clean(after(P(0, 0, 1 << j), word), blanks, observed, n) for j in range(k)]
    xs = [clean(after(P(0, 1 << j, 0), word), blanks, observed, n) for j in range(k)]
    classical = all(p is not None for p in zs)
    assert classical == exact_classical_success(word, observed, n, k, f)
    if classical:
        decoder, diagonal, _ = diagonalize(zs, len(observed))
        for before, result in zip(zs, diagonal):
            native_intertwines(len(observed), decoder, before, result)
        for d, formation in product(range(1 << k), range(1 << f)):
            v = [ZERO] * (1 << n)
            v[d | (formation << k)] = ONE
            v, hs = apply_word(v, list(word) + source_word_on(decoder, observed))
            assert sum(a*a+b*b for a,b in v) == 1 << hs
            for basis, amp in enumerate(v):
                if amp == ZERO:
                    continue
                outcome = sum(((basis >> q) & 1) << j for j,q in enumerate(observed))
                decoded = sum(((p.r//2 + (p.z & outcome).bit_count()) % 2) << j
                              for j,p in enumerate(diagonal))
                assert decoded == d
    coherent = classical and all(p is not None for p in xs)
    v, hs = coherent_ket(word, n, k, f)
    assert coherent == exact_decoupled(v, n, k, f, observed)
    if coherent:
        decoder, outputs = compile_frames(xs, zs, len(observed))
        for j, (x,z) in enumerate(zip(xs,zs)):
            native_intertwines(len(observed), decoder, x, P(0, 1 << outputs[j], 0))
            native_intertwines(len(observed), decoder, z, P(0, 0, 1 << outputs[j]))
        v, hd = apply_word(v, source_word_on(decoder, observed))
        hs += hd
        rho = reduced(v, list(range(n,n+k)) + [observed[q] for q in outputs], n+k+f)
        for a,b in product(range(1 << (2*k)), repeat=2):
            bell_a, bell_b = a % (1 << k) == a >> k, b % (1 << k) == b >> k
            expected = (1 << (hs-k), 0) if bell_a and bell_b else ZERO
            assert rho[a][b] == expected
    return classical, coherent


def run():
    totals = {'source_cut_cases': 0, 'classical_successes': 0, 'coherent_successes': 0,
              'signed_pauli_pair_cases': 0}
    # All 1-, 2-, 3-wire Hermitian Paulis, pairwise commuting pairs including
    # dependent/identity/signed rows; and every anticommuting ordered pair.
    for n in range(1, 4):
        ps = [P(((x & z).bit_count() % 2 + sign) % 4, x, z)
              for x,z in product(range(1 << n), repeat=2) for sign in (0,2)]
        for p,q in product(ps, repeat=2):
            totals['signed_pauli_pair_cases'] += 1
            if symp(p,q) == 0:
                w, ds, _ = diagonalize([p,q,pmul(p,q),P(2,0,0)], n)
                for a,b in zip([p,q,pmul(p,q),P(2,0,0)],ds):
                    native_intertwines(n,w,a,b)
            else:
                w, out = compile_frames([p],[q],n)
                native_intertwines(n,w,p,P(0,1 << out[0],0))
                native_intertwines(n,w,q,P(0,0,1 << out[0]))
    n = 3
    alphabet = [(g,q) for g in ('h','s','sdg','x','z') for q in range(n)] + \
               [('cx',c,t) for c,t in product(range(n),repeat=2) if c != t]
    words = [()] + [(g,) for g in alphabet] + list(product(alphabet,repeat=2))
    # Every cut of all 463 literal words, both unknown-formation one-bit and
    # two-bit diary profiles. Includes inaccessible, empty and full cuts.
    for k,f in [(1,1),(2,0)]:
        for word in words:
            for mask in range(1 << n):
                observed = [q for q in range(n) if mask >> q & 1]
                cl,co = verify_source(word,n,k,f,observed)
                totals['source_cut_cases'] += 1
                totals['classical_successes'] += cl
                totals['coherent_successes'] += co
    # Multi-pair coherent family with nontrivial Y phases and hidden formation.
    word = [('h',0),('s',0),('cx',0,2),('h',1),('cx',1,2),('sdg',2),('cx',2,0)]
    verify_source(word,4,2,1,[0,1,2])
    # Bell-basis classical readout: XX and ZZ commute globally but their
    # nontrivial local factors anticommute. One local measurement round alone
    # cannot jointly read both; the returned circuit includes a CX.
    w,ds,_ = diagonalize([P(0,3,0),P(0,0,3)],2)
    assert any(g[0] == 'cx' for g in w)
    assert all(p.x == 0 for p in ds)
    print(json.dumps(totals,sort_keys=True,indent=2))


if __name__ == '__main__':
    run()
