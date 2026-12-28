"""Check the Bell/Bell/independent marginal obstruction in exact arithmetic.

The rational audit comes from the original P42 positivity control.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

from check_synthesis_oracle_core import read_json

ROOT = Path(__file__).resolve().parents[1]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def mat(a):
    return [[F(x) for x in row] for row in a]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def add(a, b):
    return [[x+y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in zip(*b)] for row in a]


def kron(a, b):
    return [[x*y for x in ra for y in rb] for ra in a for rb in b]


def rank(a):
    a = [row[:] for row in a]
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        z = a[i][j]
        a[i] = [x/z for x in a[i]]
        for k in range(len(a)):
            if k != i:
                z = a[k][j]
                a[k] = [x-z*y for x, y in zip(a[k], a[i], strict=True)]
        i += 1
        if i == len(a):
            break
    return i


def partial_trace_three(a, keep):
    k = len(keep)
    out = [[F(0) for _ in range(2**k)] for _ in range(2**k)]
    drop = [i for i in range(3) if i not in keep]
    for i, j in product(range(8), repeat=2):
        bi = [(i >> (2-z)) & 1 for z in range(3)]
        bj = [(j >> (2-z)) & 1 for z in range(3)]
        if any(bi[z] != bj[z] for z in drop):
            continue
        u = sum(bi[z] << (k-1-v) for v, z in enumerate(keep))
        v = sum(bj[z] << (k-1-v) for v, z in enumerate(keep))
        out[u][v] += a[i][j]
    return out


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def audit(d):
    phi = [[F(int(i in [0, 3] and j in [0, 3]), 2) for j in range(4)] for i in range(4)]
    m = add(kron(phi, identity(2)), kron(identity(2), phi))
    rho = add(scale(F(1, 2), m), scale(-F(1, 8), identity(8)))
    dual = add(scale(F(3, 2), identity(8)), scale(-1, m))
    need(rho == mat(d['linear_extension']), 'independent full linear extension matrix')
    need(dual == mat(d['positive_global_exclusion']['positive_dual']), 'independent full dual matrix')
    need(partial_trace_three(rho, [0, 1]) == phi, 'actual AB marginal')
    need(partial_trace_three(rho, [1, 2]) == phi, 'actual BR marginal')
    need(partial_trace_three(rho, [0, 2]) == scale(F(1, 4), identity(4)), 'actual AR marginal')
    need(rho == list(map(list, zip(*rho))) and trace(rho) == 1, 'Hermitian trace one')
    need(trace(mul(dual, rho)) == -F(1, 2), 'negative universal-dual witness pairing')
    zero = [[F(0) for _ in range(8)] for _ in range(8)]
    need(mul(mul(m, add(m, scale(-F(1, 2), identity(8)))),
             add(m, scale(-F(3, 2), identity(8)))) == zero, 'exact spectral annihilating polynomial')
    need([8-rank(add(m, scale(-x, identity(8)))) for x in [0, F(1, 2), F(3, 2)]] == [4, 2, 2],
         'all M eigenspace multiplicities')
    need([8-rank(add(rho, scale(-x, identity(8)))) for x in [F(5, 8), F(1, 8), -F(1, 8)]] == [2, 2, 4],
         'all extension eigenspace multiplicities')
    differential = [[F(0) for _ in range(48)] for _ in range(12)]
    for edge, (left, right, sl, sr) in enumerate([(0, 1, 1, 0), (1, 2, 1, 1), (0, 2, 0, 0)]):
        for ctx, side, sign in [(left, sl, 1), (right, sr, -1)]:
            for a, b in product(range(4), repeat=2):
                pair = [a, b]
                if pair[1-side] == 0:
                    differential[4*edge+pair[side]][16*ctx+4*a+b] += 2*sign
    need(differential == mat(d['complete_linear_presheaf']['d0']), 'independent full 12x48 differential')
    need(rank(differential) == 11, 'full differential rank')
    tangent = [[differential[i][j] for j in range(48) if j % 16] for i in range(12) if i % 4]
    need(tangent == mat(d['normalized_tangent_presheaf']['d0']) and rank(tangent) == 9,
         'independent trace-zero tangent differential and rank')
    coords = []
    for ctx in range(3):
        for a, b in product(range(4), repeat=2):
            coords.append(F(1, 4) if (a, b) == (0, 0) or (ctx < 2 and (a, b) in [(1, 1), (3, 3)])
                          else -F(1, 4) if ctx < 2 and (a, b) == (2, 2) else F(0))
    need(coords == list(map(F, d['complete_linear_presheaf']['local_family_pauli_coordinates'])),
         'independent Bell/Bell/independent Pauli coefficient table')
    need(all(sum(a*b for a, b in zip(row, coords, strict=True)) == 0 for row in differential),
         'actual overlap discrepancy zero')
    need(all(rank([row for j, row in enumerate(differential) if j//4 != edge]) == 8 for edge in range(3)),
         'each two-edge forest differential onto')
    return dict(status='PASS', arithmetic='Fraction; no producer import; no SymPy',
                full_d0_rank=11, full_H1_dimension=1, tangent_d0_rank=9, tangent_H1_dimension=0,
                forest_ranks=[8, 8, 8], actual_overlap_datum_zero=True,
                M_eigenmultiplicities=[4, 2, 2], extension_eigenmultiplicities=[2, 2, 4],
                negative_dual_pairing='-1/2', new_Lean_claim=False)


if __name__ == '__main__':
    model = ROOT / 'certificates' / 'cech_positivity_v1.json'
    print(json.dumps(audit(read_json(model)), sort_keys=True))
