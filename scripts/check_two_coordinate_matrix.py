"""Independent exact matrix engine for the original two-coordinate fixtures.

No producer, Gaussian arithmetic, tableau or prior model engine is imported.
Full native matrices act on normalized kets; reduced states use explicit
complement sums. This is finite corroboration, not an all-width proof.
"""
from functools import lru_cache
from itertools import combinations
import sympy as s

I = s.I
SQ = s.sqrt(2)


def clean(z):
    return s.simplify(s.expand(z))


def equal(a, b):
    return a.shape == b.shape and all(clean(x-y) == 0 for x, y in zip(a, b))


@lru_cache(maxsize=None)
def gate_matrix(n, gate):
    name, *wires = gate
    assert name in {'h', 'x', 'z', 's', 'sdg', 'cx'}
    assert len(wires) == (2 if name == 'cx' else 1)
    assert all(type(q) is int and 0 <= q < n for q in wires)
    assert len(set(wires)) == len(wires)
    q = wires[0]
    result = s.zeros(1 << n)
    for col in range(1 << n):
        bit = (col >> q) & 1
        if name == 'cx':
            result[col ^ ((1 << wires[1]) if bit else 0), col] = 1
        elif name == 'h':
            result[col & ~(1 << q), col] = 1/SQ
            result[col | (1 << q), col] = (-1 if bit else 1)/SQ
        elif name == 'x':
            result[col ^ (1 << q), col] = 1
        else:
            result[col, col] = {'z': -1, 's': I, 'sdg': -I}[name] if bit else 1
    assert equal(result.H*result, s.eye(1 << n))
    return s.ImmutableMatrix(result)


@lru_cache(maxsize=None)
def unitary(n, word):
    result = s.eye(1 << n)
    for gate in word:
        result = gate_matrix(n, tuple(gate))*result
    result = result.applyfunc(clean)
    assert equal(result.H*result, s.eye(1 << n))
    return s.ImmutableMatrix(result)


def basis(n, index):
    assert 0 <= index < 1 << n
    return s.eye(1 << n)[:, index]


def normed(ket):
    assert clean((ket.H*ket)[0]) == 1
    return ket.applyfunc(clean)


def classical_ket(n, formation_width, diary, formation, word):
    assert formation_width in {0, 1} and diary in {0, 1}
    assert 0 <= formation < 1 << formation_width
    return normed(unitary(n, tuple(tuple(g) for g in word))*basis(n, diary+(formation << 1)))


def quantum_ket(n, formation_width, word, formation=None):
    """None means actual uniform formation purified into inaccessible E_F."""
    assert formation_width in {0, 1}
    total = n+1+(formation_width if formation is None else 0)
    index = 0 if formation is None else formation << 1
    preparation = [('h', 0), ('cx', 0, n)]
    if formation is None and formation_width:
        preparation.extend([('h', 1), ('cx', 1, n+1)])
    ket = unitary(total, tuple(preparation)+tuple(tuple(g) for g in word))*basis(total, index)
    return normed(ket), total


def pack(index, wires):
    return sum(((index >> wire) & 1) << j for j, wire in enumerate(wires))


def reduced(ket, total, wires):
    assert len(set(wires)) == len(wires) and all(0 <= q < total for q in wires)
    complement = [q for q in range(total) if q not in wires]
    # Unlike the Gaussian producer, use ordinary exact matrix coefficient
    # columns and library matrix multiplication over the complementary basis.
    coefficients = s.zeros(1 << len(wires), 1 << len(complement))
    for index in range(1 << total):
        coefficients[pack(index, wires), pack(index, complement)] = ket[index]
    result = (coefficients*coefficients.H).applyfunc(clean)
    assert clean(s.trace(result)) == 1 and equal(result.H, result)
    return result


def flat_entropy(matrix):
    """Earn flatness before interpreting exact purity as integer entropy."""
    purity = clean(s.trace(matrix*matrix))
    assert purity.is_Rational is True and purity > 0
    assert equal(matrix*matrix, purity*matrix)
    exponent = next(k for k in range(matrix.rows.bit_length()) if purity == s.Rational(1, 1 << k))
    return exponent, purity


def quantum_decoupling(ket, total, n, observed):
    complement = [q for q in range(n) if q not in observed]
    complement.extend(range(n+1, total))
    actual = reduced(ket, total, [n]+complement)
    ref = reduced(ket, total, [n])
    assert equal(ref, s.eye(2)/2)
    # Ref is the first little-endian coordinate, hence right Kronecker factor.
    target = s.kronecker_product(reduced(ket, total, complement), ref)
    witness = next(((i, j) for i in range(actual.rows) for j in range(actual.cols)
                    if clean(actual[i, j]-target[i, j]) != 0), None)
    return witness is None, actual, target, complement, witness


def subsets(wires):
    return [list(c) for size in range(len(wires)+1) for c in combinations(wires, size)]


def rational(z):
    z = clean(z)
    assert z.is_Rational is True
    return str(z)


def complex_json(z):
    real, imag = clean(z).as_real_imag()
    return [rational(real), rational(imag)]


def matrix_json(matrix):
    return [[complex_json(matrix[i, j]) for j in range(matrix.cols)] for i in range(matrix.rows)]


def ket_json(ket, hadamards):
    out = []
    for index, value in enumerate(ket):
        if value == 0:
            continue
        real, imag = clean(value*SQ**hadamards).as_real_imag()
        assert real.is_Integer is True and imag.is_Integer is True
        out.append([index, int(real), int(imag)])
    return dict(qubits=(len(ket)-1).bit_length(),
                hadamard_denominator_power=hadamards, numerator=out)
