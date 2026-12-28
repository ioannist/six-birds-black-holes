"""Independent exact dense source/access reconstruction for P92.

Uses only the root's independent Gaussian matrix engine and standard library.
No producer, six_birds_bh, tableau, recovery or binary-rank helper is imported.
All density flatness returns are earned from actual Schmidt coefficient blocks.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm
import hashlib
import json
from . import gaussian as g


@dataclass(frozen=True)
class Matrix:
    qubits: int
    denominator: int
    entries: tuple

    @property
    def size(self):
        return 1 << self.qubits

    def at(self, i, j):
        return self.entries[i*self.size+j]


def matrix(bits, denominator, entries):
    assert type(bits) is int and bits >= 0 and type(denominator) is int and denominator > 0
    assert denominator & (denominator-1) == 0, 'dyadic operator coefficient field'
    entries = tuple(entries)
    assert len(entries) == 1 << (2*bits)
    divisor = denominator
    for a, b in entries:
        assert type(a) is type(b) is int
        divisor = gcd(divisor, gcd(abs(a), abs(b)))
    return Matrix(bits, denominator//divisor, tuple((a//divisor, b//divisor) for a, b in entries))


def scaled(a, factor):
    assert type(factor) is int
    return matrix(a.qubits, a.denominator, ((factor*x, factor*y) for x, y in a.entries))


def linear(terms, divisor=1):
    terms = list(terms)
    assert terms and all(a.qubits == terms[0][1].qubits for _, a in terms)
    den = lcm(*(a.denominator for _, a in terms))
    return matrix(terms[0][1].qubits, den*divisor,
        (g.total((c*(den//a.denominator)*a.entries[i][0], c*(den//a.denominator)*a.entries[i][1])
                 for c, a in terms) for i in range(len(terms[0][1].entries))))


def identity(bits):
    size = 1 << bits
    return matrix(bits, 1, (g.ONE if i == j else g.ZERO for i, j in product(range(size), repeat=2)))


def multiply(a, b):
    assert a.qubits == b.qubits
    return matrix(a.qubits, a.denominator*b.denominator,
        (g.total(g.mul(a.at(i, k), b.at(k, j)) for k in range(a.size))
         for i, j in product(range(a.size), repeat=2)))


def little_tensor(a, b):
    # First selected factor occupies the LOW bits, unlike row-major Kronecker.
    size = a.size*b.size
    return matrix(a.qubits+b.qubits, a.denominator*b.denominator,
        (g.mul(a.at(i % a.size, j % a.size), b.at(i//a.size, j//a.size))
         for i, j in product(range(size), repeat=2)))


@lru_cache(maxsize=None)
def purity(a):
    assert all(a.at(i, j) == g.conj(a.at(j, i)) for i, j in product(range(a.size), repeat=2))
    assert g.total(a.at(i, i) for i in range(a.size)) == (a.denominator, 0)
    p = Fraction(sum(x*x+y*y for x, y in a.entries), a.denominator**2)
    assert p > 0 and p.numerator == 1
    rank = p.denominator
    assert rank & (rank-1) == 0 and rank <= a.size
    return rank.bit_length()-1, rank


def pack(index, wires):
    return sum(((index >> wire) & 1) << position for position, wire in enumerate(wires))


@lru_cache(maxsize=None)
def reduced(ket, norm, wires):
    total_qubits = len(ket).bit_length()-1
    assert len(ket) == 1 << total_qubits and len(set(wires)) == len(wires)
    assert all(type(w) is int and 0 <= w < total_qubits for w in wires)
    rest = tuple(q for q in range(total_qubits) if q not in wires)
    rows, cols = 1 << len(wires), 1 << len(rest)
    coeff = [[g.ZERO for _ in range(cols)] for _ in range(rows)]
    for basis, value in enumerate(ket):
        coeff[pack(basis, wires)][pack(basis, rest)] = value
    assert sum(x*x+y*y for x, y in ket) == norm
    raw = [[g.total(g.mul(coeff[i][k], g.conj(coeff[j][k])) for k in range(cols))
            for j in range(rows)] for i in range(rows)]
    out = matrix(len(wires), norm, (x for row in raw for x in row))
    _, rank = purity(out)
    # Exact rectangular factor certificate: rank*B*C=norm*C or rank*C*G=norm*C.
    # Multiplying by C* on the right earns rho^2=rho/rank without assuming a
    # stabilizer entropy or doing cubic work on the larger Gram matrix.
    if rows <= cols:
        for i, j in product(range(rows), range(cols)):
            lhs = g.total(g.mul(raw[i][k], coeff[k][j]) for k in range(rows))
            assert (rank*lhs[0], rank*lhs[1]) == (norm*coeff[i][j][0], norm*coeff[i][j][1])
    else:
        small = [[g.total(g.mul(g.conj(coeff[k][i]), coeff[k][j]) for k in range(rows))
                  for j in range(cols)] for i in range(cols)]
        for i, j in product(range(rows), range(cols)):
            lhs = g.total(g.mul(coeff[i][k], small[k][j]) for k in range(cols))
            assert (rank*lhs[0], rank*lhs[1]) == (norm*coeff[i][j][0], norm*coeff[i][j][1])
    return out


def source(n, k, native, q, quantum=False, purified=False, diary=0, formation=0):
    extra = int(quantum)+(k if purified else 0)
    vector = [g.ZERO]*(1 << (n+extra))
    diaries = range(2) if quantum else [diary]
    formations = range(1 << k) if purified else [formation]
    for d, f in product(diaries, formations):
        for physical in range(1 << n):
            position = physical+((d << n) if quantum else 0)
            if purified:
                position += f << (n+int(quantum))
            vector[position] = native[physical][d+2*f]
    return tuple(vector), q*len(diaries)*len(formations)


def trace_overlap(a, b):
    value = g.total(g.mul(a.at(i, j), b.at(j, i)) for i, j in product(range(a.size), repeat=2))
    assert value[1] == 0 and value[0] >= 0
    return Fraction(value[0], a.denominator*b.denominator)


def response_rank(choi):
    size = choi.size//2
    images = [[], [], []]
    for i, j in product(range(size), repeat=2):
        a, b = choi.at(2*i, 1+2*j), choi.at(1+2*i, 2*j)
        images[0].extend(g.add(a, b))
        images[1].extend(g.add(g.mul((0, -1), a), g.mul((0, 1), b)))
        images[2].extend(g.add(choi.at(2*i, 2*j), g.neg(choi.at(1+2*i, 1+2*j))))
    gram = [[Fraction(sum(a*b for a, b in zip(x, y))) for y in images] for x in images]
    rank = 0
    for column in range(3):
        pivot = next((i for i in range(rank, 3) if gram[i][column]), None)
        if pivot is None:
            continue
        gram[rank], gram[pivot] = gram[pivot], gram[rank]
        divisor = gram[rank][column]
        gram[rank] = [v/divisor for v in gram[rank]]
        for i in range(3):
            if i != rank:
                factor = gram[i][column]
                gram[i] = [a-factor*b for a, b in zip(gram[i], gram[rank])]
        rank += 1
    return rank


class Pools:
    def __init__(self):
        self.matrices = {}
        self.accesses = {}
        self.ids = {}

    @staticmethod
    def content_hash(record):
        return hashlib.sha256(json.dumps(record, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

    def put(self, a):
        if a not in self.ids:
            record = dict(qubits=a.qubits, denominator=a.denominator, entries=[list(x) for x in a.entries])
            key = self.content_hash(record)
            assert key not in self.matrices
            self.ids[a] = key
            self.matrices[key] = record
        return self.ids[a]

    def density(self, a):
        bits, rank = purity(a)
        return dict(density=self.put(a), s2_bits=bits, flat_rank=rank)

    def access(self, n, k, native, q, mask):
        assert (n, k) in {(1, 0), (2, 0), (2, 1)} and 0 <= mask < 1 << n
        wires = tuple(i for i in range(n) if (mask >> i) & 1)
        conditioned = {}
        classical = []
        for d, f in product(range(2), range(1 << k)):
            ket, norm = source(n, k, native, q, diary=d, formation=f)
            a = reduced(ket, norm, wires)
            conditioned[d, f] = a
            classical.append(dict(diary=d, formation=f, **self.density(a)))
        averages = [linear([(1, conditioned[d, f]) for f in range(1 << k)], 1 << k) for d in range(2)]
        # Averaging is genuine partial trace of the corresponding purification;
        # this supplies its actual flatness factor, not an assumed entropy label.
        for d in range(2):
            ket, norm = source(n, k, native, q, purified=True, diary=d)
            assert averages[d] == reduced(ket, norm, wires)
        cq = []
        for f in range(1 << k):
            ket, norm = source(n, k, native, q, quantum=True, formation=f)
            cq.append(dict(formation=f, **self.density(reduced(ket, norm, wires))))
        ket, norm = source(n, k, native, q, quantum=True, purified=True)
        reference = (n,)
        complement = tuple(i for i in range(n+1+k) if i not in wires and i != n)
        a, r, c, ra, rc = [reduced(ket, norm, selected) for selected in
            [wires, reference, complement, reference+wires, reference+complement]]
        target = little_tensor(r, c)
        ap = self.density(a)
        purified = dict(access_density=ap['density'], access_s2_bits=ap['s2_bits'], access_flat_rank=ap['flat_rank'],
            reference_wires=list(reference), access_wires=list(wires), complement_wires=list(complement),
            ref_access_wires=list(reference+wires), ref_complement_wires=list(reference+complement),
            ref_density=self.put(r), complement_density=self.put(c), ref_access_density=self.put(ra),
            ref_complement_density=self.put(rc), ref_product_complement_density=self.put(target))
        pairs = [[dict(diary=0, formation=f), dict(diary=1, formation=ff)]
                 for f, ff in product(range(1 << k), repeat=2) if conditioned[0, f] == conditioned[1, ff]]
        overlap = trace_overlap(*averages)
        measurement = None
        if overlap == 0:
            supports = [scaled(a, purity(a)[1]) for a in averages]
            failure = linear([(1, identity(len(wires))), (-1, supports[0]), (-1, supports[1])])
            for effect in supports+[failure]:
                assert multiply(effect, effect) == effect
                assert all(effect.at(i, j) == g.conj(effect.at(j, i)) for i, j in product(range(effect.size), repeat=2))
            measurement = dict(effects=[self.put(e) for e in supports], failure=self.put(failure))
        result = dict(n=n, m=1, k=k, mask=mask, physical_wires=list(wires),
            rank_state0=len(wires)-classical[0]['s2_bits'], logical_response_rank=response_rank(ra),
            conditioned_classical=classical,
            averaged_classical=[dict(diary=d, **self.density(a)) for d, a in enumerate(averages)],
            conditioned_quantum=cq, quantum_purified=purified,
            descriptive=dict(success=not pairs, split_pairs=pairs),
            classical=dict(success=overlap == 0, cross_class_trace_overlap=str(overlap), measurement=measurement),
            coherent=dict(success=rc == target))
        key = self.content_hash(result)
        if key in self.accesses:
            assert self.accesses[key] == result
        self.accesses[key] = result
        return key
