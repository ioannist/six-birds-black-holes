#!/usr/bin/env python3
"""The actual inverse-closed alphabet in the BHH two-qubit comparison.

Compute over Q[z]/(z^8+1), z=exp(i*pi/8). Let K be the norm closure of
words on these normalized letters; K is a closed submonoid of SU(4).
Each native letter is a power of z times a word of K. Multiplication and
z^16=1 therefore place every native word in the finite union of z^k K.
This union is closed (each phase is a homeomorphism), so it contains the
unphased native closure. By specialUnitary_mem_exactNativeClosure on the
two physical wires, it contains all of SU(4). If U=z^k V with V in K
and det U=1, then z^(4k)=1. The certificate produces every possible
such phase in K using the actual H and corrected T. Thus U is in K.
"""
import sympy as sp

z = sp.symbols("z")
modulus = sp.Poly(z**8+1, z, domain=sp.QQ)


def reduce_entry(x):
    return sp.Poly(x, z, domain=sp.QQ).rem(modulus).as_expr()


def reduce_matrix(x):
    return x.applyfunc(reduce_entry)


def adjoint(x):
    return reduce_matrix(x.T.applyfunc(lambda entry: entry.subs(z,z**15)))


def run():
    assert sp.cyclotomic_poly(16,z) == modulus.as_expr()
    eye = sp.eye(4)
    h = (z**2+z**14)/2 * sp.Matrix([[1,1],[1,-1]])
    t = sp.diag(1,z**2)
    s = t**2
    pairs = [(0,1),(1,0)]
    normalized = [eye]
    native = []
    for wire, _ in pairs:
        place = ((lambda u: sp.kronecker_product(u,sp.eye(2))) if wire == 0 else
                 (lambda u: sp.kronecker_product(sp.eye(2),u)))
        H, T = reduce_matrix(place(h)), reduce_matrix(z**15*place(t))
        normalized.extend([H,T,adjoint(T)])
        native.extend([(H,0,H), (place(t),1,T), (place(s),2,reduce_matrix(T*T))])
        hs = reduce_matrix(H*T*T)
        assert reduce_matrix(hs**3) == reduce_matrix(z**12*eye)
        cx = sp.zeros(4)
        for column in range(4):
            bits = [column//2,column%2]
            bits[1-wire] ^= bits[wire]
            cx[2*bits[0]+bits[1],column] = 1
        C = reduce_matrix(z**2*cx)
        normalized.extend([C,adjoint(C)])
        block = normalized[-5:]
        assert [adjoint(g) for g in block] == [block[i] for i in [0,2,1,4,3]]
        native.append((cx,14,C))
    assert adjoint(eye) == eye
    assert reduce_entry(((z**2+z**14)/2)**2) == sp.Rational(1,2)
    assert len(set(map(sp.ImmutableMatrix,normalized))) == len(normalized) == 11
    for gate in normalized:
        assert reduce_entry(gate.det()) == 1
        assert reduce_matrix(gate*adjoint(gate)) == eye
        assert adjoint(gate) in normalized
    for gate, k, word in native:
        assert reduce_matrix(gate) == reduce_matrix(z**k*word)
    central = {k for k in range(16) if reduce_entry(z**(4*k)) == 1}
    assert central == {(12*m)%16 for m in range(4)}
    print("11 algebraic SU(4) gates, inverses, both placements and every central phase certified.")


if __name__ == "__main__":
    run()
