"""Exact support compression of a known finite emission instrument.

The basis is built from every Hole input/output pair, before any unknown input
is supplied. Each stage is a coherent isometry factorization; it does not
measure or select an outcome. Small exact matrices are intended here. Gate
synthesis, coefficient computation and physical work are separate costs.
"""

from dataclasses import dataclass

import sympy as sp


def _clean(matrix):
    return sp.Matrix(matrix).applyfunc(sp.simplify)


def _orthonormal_columns(matrix, *, prefix=()):
    vectors = [sp.Matrix(v) for v in prefix]
    for column in sp.Matrix(matrix).columnspace():
        vector = column
        for old in vectors:
            vector = _clean(vector - old * (old.H * vector)[0])
        norm = sp.simplify((vector.H * vector)[0])
        if norm == 0:
            continue
        if norm.is_positive is not True:
            raise ValueError('could not certify a positive exact support norm')
        vectors.append(_clean(vector / sp.sqrt(norm)))
    return sp.Matrix.hstack(*vectors) if vectors else sp.zeros(matrix.rows, 0)


@dataclass(frozen=True)
class RadiationCompressionStage:
    previous_memory_dimension: int
    packet_dimension: int
    embedding: sp.ImmutableMatrix
    coefficients: sp.ImmutableMatrix

    @property
    def memory_dimension(self):
        return self.embedding.cols

    @property
    def interaction_dimension(self):
        return self.previous_memory_dimension * self.packet_dimension

    def decompression_unitary(self):
        """Extend the support embedding; its adjoint compresses coherently.

        The first memory_dimension coordinate vectors are the encoded new
        memory. An actual qubit circuit also pays padding and gate synthesis.
        """
        return sp.ImmutableMatrix(_orthonormal_columns(
            sp.eye(self.interaction_dimension),
            prefix=[self.embedding[:, j] for j in range(self.memory_dimension)]))


@dataclass(frozen=True)
class StreamingRadiationCompression:
    hole_dimension: int
    packet_dimension: int
    stages: tuple
    coefficients: sp.ImmutableMatrix

    @property
    def memory_dimension(self):
        return self.coefficients.rows

    @property
    def radiation_dimension(self):
        return self.packet_dimension ** len(self.stages)

    def radiation_embedding(self):
        """Materialize the full history for small diagnostic comparisons only.

        Rows use the original instrument's newest-to-oldest packet order.
        The streaming recurrence itself never builds this exponential matrix.
        """
        embedding = sp.ones(1, 1)
        for stage in self.stages:
            embedding = _clean(sp.kronecker_product(
                sp.eye(self.packet_dimension), embedding) * stage.embedding)
        return sp.ImmutableMatrix(embedding)

    def output_matrix_unit(self, i, j):
        """Compressed outgoing channel applied to |i><j|, with Hole traced."""
        d = self.hole_dimension
        if not (0 <= i < d and 0 <= j < d):
            raise ValueError('matrix-unit indices are outside the Hole space')
        c = sp.Matrix(self.coefficients)
        return _clean(sum((c[:, h*d+i] * c[:, h*d+j].H for h in range(d)),
                          sp.zeros(self.memory_dimension)))


def compress_radiation(instrument, ticks):
    """Factor all emitted histories with memory dimension at most D squared.

    Column (h*D+i) represents final Hole h and initial Hole i. The known
    instrument, rather than the unknown diary or Ref, determines every basis.
    Variable support sizes in this exact diagnostic must be padded to fixed
    qubit registers in a circuit implementation.
    """
    if not isinstance(ticks, int) or ticks < 0:
        raise ValueError('ticks must be a nonnegative integer')
    d = instrument.dimension
    m = len(instrument.kraus)
    coefficients = sp.Matrix(1, d*d, lambda _, j: int(j // d == j % d))
    stages = []
    for _ in range(ticks):
        previous = coefficients.rows
        expanded = sp.zeros(m * previous, d*d)
        for a, kraus in enumerate(instrument.kraus):
            for h in range(d):
                for i in range(d):
                    expanded[a*previous:(a+1)*previous, h*d+i] = sum(
                        (kraus[h, j] * coefficients[:, j*d+i] for j in range(d)),
                        sp.zeros(previous, 1))
        expanded = _clean(expanded)
        basis = _orthonormal_columns(expanded)
        coefficients = _clean(basis.H * expanded)
        if basis.cols > d*d:
            raise AssertionError('support exceeds the number of Hole pairs')
        if _clean(basis * coefficients - expanded) != sp.zeros(*expanded.shape):
            raise AssertionError('support compression changed an emission amplitude')
        stages.append(RadiationCompressionStage(
            previous, m, sp.ImmutableMatrix(basis), sp.ImmutableMatrix(coefficients)))
    return StreamingRadiationCompression(
        d, m, tuple(stages), sp.ImmutableMatrix(coefficients))
