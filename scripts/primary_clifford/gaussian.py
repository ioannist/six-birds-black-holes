#!/usr/bin/env python3
"""Independent exact matrix scouting, not a frozen P92 certificate/audit.

No producer, tableau updater or budget helper is imported. Matrix entries are
Gaussian INTEGER pairs; first-entry division fixes projective gauge exactly.
The source census uses full matrix conjugation and retains Ref/EF in quantum
decoupling. Counts are computed, never installed as expected answers.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import hashlib
import json
import time

ZERO = (0, 0)
ONE = (1, 0)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0], -a[1]


def total(xs):
    out = ZERO
    for x in xs:
        out = add(out, x)
    return out


def gauge(matrix):
    c, d = next(x for row in matrix for x in row if x != ZERO)
    q = c*c+d*d
    def divide(x):
        a, b = x
        real, imag = a*c+b*d, b*c-a*d
        assert real % q == imag % q == 0
        return real//q, imag//q
    out = tuple(tuple(divide(x) for x in row) for row in matrix)
    assert all(a*a+b*b in (0, 1) for row in out for a, b in row)
    return out


def generators(n):
    return [('h', q) for q in range(n)]+[('s', q) for q in range(n)]+[
        ('cx', c, t) for c in range(n) for t in range(n) if c != t]


def left_gate(matrix, gate):
    op, q, *tail = gate
    size = len(matrix)
    if op == 'h':
        out = [[add(matrix[r & ~(1 << q)][j],
                    neg(matrix[r | (1 << q)][j]) if (r >> q) & 1 else matrix[r | (1 << q)][j])
                for j in range(size)] for r in range(size)]
    elif op == 's':
        out = [[mul((0, 1), x) if (r >> q) & 1 else x for x in matrix[r]] for r in range(size)]
    else:
        assert op == 'cx'
        t, = tail
        out = [matrix[r ^ (1 << t) if (r >> q) & 1 else r] for r in range(size)]
    return gauge(out)


def enumerate_matrices(n):
    size = 1 << n
    identity = tuple(tuple(ONE if i == j else ZERO for j in range(size)) for i in range(size))
    matrices, indices, parents, edges = [identity], {identity: 0}, [None], []
    for number, matrix in enumerate(matrices):
        row = []
        for gate in generators(n):
            new = left_gate(matrix, gate)
            if new not in indices:
                indices[new] = len(matrices)
                matrices.append(new)
                parents.append((number, gate))
            row.append(indices[new])
        edges.append(row)
    return matrices, parents, edges


def normalization(matrix):
    size = len(matrix)
    q = sum(a*a+b*b for row in matrix for a, b in [row[0]])
    assert q > 0
    for i, j in product(range(size), repeat=2):
        gram = total(mul(conj(matrix[k][i]), matrix[k][j]) for k in range(size))
        assert gram == ((q, 0) if i == j else ZERO)
    return q


def pauli(n, x, z, phase):
    units = [ONE, (0, 1), (-1, 0), (0, -1)]
    return tuple(tuple(mul(units[phase], (-1, 0) if (z & j).bit_count() % 2 else ONE)
        if i == (j ^ x) else ZERO for j in range(1 << n)) for i in range(1 << n))


def image(matrix, x, z, q):
    size = len(matrix)
    out = []
    for a in range(size):
        row = []
        for b in range(size):
            value = total(mul(neg(matrix[a][j ^ x]) if (z & j).bit_count() % 2 else matrix[a][j ^ x],
                              conj(matrix[b][j])) for j in range(size))
            assert value[0] % q == value[1] % q == 0
            row.append((value[0]//q, value[1]//q))
        out.append(tuple(row))
    return tuple(out)


def pairing(n, a, b):
    mask = (1 << n)-1
    return (((a & mask)*(0)) + ((a & mask) & (b >> n)).bit_count()
        + ((a >> n) & (b & mask)).bit_count()) % 2


def candidate_frames(n):
    # Independently enumerate the algebraic frame, with interleaved X,Z axes.
    choices = range(1, 1 << (2*n))
    frames = [()]
    for axis in range(2*n):
        frames = [old+(v,) for old in frames for v in choices if all(
            pairing(n, old[j], v) == (1 if axis % 2 and j == axis-1 else 0)
            for j in range(axis))]
    mask = (1 << n)-1
    return {tuple((v & mask, v >> n, ((v & mask) & (v >> n)).bit_count() % 2+2*s)
                  for v, s in zip(frame, signs))
            for frame in frames for signs in product(range(2), repeat=2*n)}


def classical_density(matrix, diary, formation_count):
    # First emitted wire is physical0; physical1 is blank or unknown formation.
    columns = [diary+2*f for f in range(formation_count)]
    return tuple(tuple(total(mul(matrix[r+2*h][column], conj(matrix[s+2*h][column]))
        for h in range(2) for column in columns) for s in range(2)) for r in range(2))


def overlap(a, b):
    return total(mul(a[i][j], b[j][i]) for i, j in product(range(len(a)), repeat=2))


def coherent_success(matrix, formation_count):
    # The full source has Ref and, when formation_count=2, a separate EF.
    complement = list(product(range(2), range(formation_count)))
    def joint(ref, ref2, c, d):
        h, ef = c
        hh, eff = d
        return total(mul(matrix[r+2*h][ref+2*ef], conj(matrix[r+2*hh][ref2+2*eff])) for r in range(2))
    return all(joint(0, 1, c, d) == ZERO and joint(1, 0, c, d) == ZERO
               and joint(0, 0, c, d) == joint(1, 1, c, d) for c, d in product(complement, repeat=2))


def run(n):
    matrices, parents, edges = enumerate_matrices(n)
    paulis = {pauli(n, x, z, phase): (x, z, phase)
        for x, z in product(range(1 << n), repeat=2) for phase in range(4)}
    frames, histogram, profiles = set(), Counter(), {1: Counter(), 2: Counter()}
    for matrix in matrices:
        q = normalization(matrix)
        histogram[q] += 1
        frame = tuple(paulis[image(matrix, x, z, q)] for wire in range(n)
            for x, z in [(1 << wire, 0), (0, 1 << wire)])
        assert frame not in frames
        frames.add(frame)
        if n == 2:
            for count in (1, 2):
                a, b = [classical_density(matrix, d, count) for d in (0, 1)]
                classical = overlap(a, b) == ZERO
                assert (a != b) == classical
                coherent = coherent_success(matrix, count)
                assert not coherent or classical
                profiles[count][(int(not classical), int(not coherent))] += 1
    candidates = candidate_frames(n)
    assert frames == candidates
    return dict(wires=n, matrix_count=len(matrices), signed_frame_count=len(frames),
        candidate_frame_count=len(candidates), candidate_frame_coverage=True,
        generator_count=len(generators(n)), transition_count=sum(map(len, edges)),
        representative_tree_edges=len(parents)-1, normalization_histogram=dict(histogram),
        cut1_budget_profiles={str(k): {str(key): value for key, value in sorted(v.items())}
            for k, v in profiles.items()} if n == 2 else {},
        scope='Independent exact matrix scout, not a frozen source certificate or Lean normalizer census.')


