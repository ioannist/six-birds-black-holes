"""Exact finite quantum emissions from a fixed Hamiltonian and native primary.

The bath law is J(omega)=omega/(frequency_scale+omega) for omega>0.
Frequency channels are collective: equal gaps share one radiation label.
The implementation uses exact SymPy matrices and is intended for small
reproducible models. It does not sample or identify a gravitational source.
"""

from dataclasses import dataclass

import sympy as sp


def _clean(matrix):
    return sp.Matrix(matrix).applyfunc(sp.simplify)


def _positive_number(value, name, *, allow_zero=False):
    value = sp.sympify(value)
    if value.is_real is not True or value.is_finite is not True:
        raise ValueError(f'{name} must be a finite real number')
    valid = value.is_nonnegative if allow_zero else value.is_positive
    if valid is not True:
        raise ValueError(f'{name} has an uncertified sign')
    return value


@dataclass(frozen=True)
class EmissionInstrument:
    energies: tuple
    primary: sp.ImmutableMatrix
    frequencies: tuple
    jumps: tuple
    rate: sp.ImmutableMatrix
    kraus: tuple
    tick: sp.Expr

    @property
    def dimension(self):
        return len(self.energies)

    @property
    def radiation_energies(self):
        return (sp.S.Zero,) + self.frequencies

    @property
    def hamiltonian(self):
        return sp.diag(*self.energies)

    @property
    def isometry(self):
        # Radiation first, then Hole. This ordering is used throughout.
        return sp.Matrix.vstack(*[sp.Matrix(k) for k in self.kraus])

    def apply_density(self, density):
        density = sp.Matrix(density)
        if density.shape != (self.dimension, self.dimension):
            raise ValueError('density has the wrong Hole dimension')
        return _clean(sum((k * density * k.H for k in self.kraus), sp.zeros(self.dimension)))

    def conserving_unitary(self):
        """Complete the vacuum isometry inside exact total-energy shells."""
        d = self.dimension
        size = d * len(self.kraus)
        shells = {}
        for a, omega in enumerate(self.radiation_energies):
            for i, energy in enumerate(self.energies):
                shells.setdefault(sp.simplify(energy + omega), []).append(a * d + i)

        def complete(prefix, indices):
            vectors = [sp.Matrix(v) for v in prefix]
            for i in indices:
                v = sp.eye(size)[:, i]
                for u in vectors:
                    v = _clean(v - u * (u.H * v)[0])
                norm = sp.simplify((v.H * v)[0])
                if norm == 0:
                    continue
                if norm.is_positive is not True:
                    raise ValueError('could not certify an exact completion norm')
                vectors.append(_clean(v / sp.sqrt(norm)))
                if len(vectors) == len(indices):
                    break
            if len(vectors) != len(indices):
                raise ValueError('energy-shell completion failed')
            return vectors

        v = self.isometry
        unitary = sp.zeros(size)
        for indices in shells.values():
            vacuum = [i for i in indices if i < d]
            inputs = complete([sp.eye(size)[:, i] for i in vacuum], indices)
            outputs = complete([v[:, i] for i in vacuum], indices)
            for output, initial in zip(outputs, inputs):
                unitary += output * initial.H
        return sp.ImmutableMatrix(_clean(unitary))

    def retain(self, initial_ket, ticks, *, reference_dimension=1):
        """Keep a pure Hole/Ref input and every new radiation register.

        Registers in the resulting ket are Hole, newest-to-oldest radiation,
        then Ref. No outcome is selected and no old register is traced out.
        """
        if not isinstance(ticks, int) or ticks < 0:
            raise ValueError('ticks must be a nonnegative integer')
        if not isinstance(reference_dimension, int) or reference_dimension < 1:
            raise ValueError('reference_dimension must be a positive integer')
        ket = sp.Matrix(initial_ket)
        d = self.dimension
        if ket.shape != (d * reference_dimension, 1):
            raise ValueError('initial ket has the wrong Hole/Ref dimension')
        if sp.simplify((ket.H * ket)[0] - 1) != 0:
            raise ValueError('initial ket must have exact norm one')
        state = ket.reshape(d, reference_dimension)
        for _ in range(ticks):
            rest = state.cols
            branches = [k * state for k in self.kraus]
            state = sp.Matrix(d, len(branches) * rest,
                              lambda i, j: branches[j // rest][i, j % rest])
        return RetainedEmissionState(
            sp.ImmutableMatrix(_clean(state.reshape(state.rows * state.cols, 1))),
            self.energies, self.radiation_energies, ticks, reference_dimension)


@dataclass(frozen=True)
class RetainedEmissionState:
    ket: sp.ImmutableMatrix
    hole_energies: tuple
    radiation_energies: tuple
    ticks: int
    reference_dimension: int

    @property
    def radiation_dimension(self):
        return len(self.radiation_energies) ** self.ticks

    @property
    def hole_density(self):
        wave = sp.Matrix(self.ket).reshape(len(self.hole_energies),
                                          self.radiation_dimension * self.reference_dimension)
        return _clean(wave * wave.H)

    @property
    def reference_density(self):
        wave = sp.Matrix(self.ket).reshape(len(self.hole_energies) * self.radiation_dimension,
                                          self.reference_dimension)
        return _clean(wave.T * wave.conjugate())

    @property
    def hole_energy(self):
        return sp.simplify(sp.trace(sp.diag(*self.hole_energies) * self.hole_density))

    @property
    def radiation_energy(self):
        dimension = len(self.radiation_energies)
        wave = sp.Matrix(self.ket).reshape(len(self.hole_energies),
                                          self.radiation_dimension * self.reference_dimension)
        value = 0
        for label in range(self.radiation_dimension):
            energy = sum(self.radiation_energies[(label // dimension ** j) % dimension]
                         for j in range(self.ticks))
            probability = sum(wave[i, label * self.reference_dimension + r]
                              * sp.conjugate(wave[i, label * self.reference_dimension + r])
                              for i in range(wave.rows) for r in range(self.reference_dimension))
            value += energy * probability
        return sp.simplify(value)


def build_emission_instrument(energies, native_b, *, primary_scale, coupling,
                              tick, frequency_scale=1):
    """Construct the actual collective Kraus operators from concrete matrices."""
    energies = tuple(_positive_number(x, 'energy', allow_zero=True) for x in energies)
    if not energies:
        raise ValueError('the Hole space must be nonempty')
    a = _positive_number(primary_scale, 'primary_scale')
    g = _positive_number(coupling, 'coupling', allow_zero=True)
    delta = _positive_number(tick, 'tick')
    omega_scale = _positive_number(frequency_scale, 'frequency_scale')
    b = sp.Matrix(native_b)
    d = len(energies)
    if b.shape != (d, d) or _clean(b - b.H) != sp.zeros(d):
        raise ValueError('native_b must be a Hermitian matrix of the Hole dimension')
    primary = a * b
    blocks = {}
    for i, energy in enumerate(energies):
        for j, final_energy in enumerate(energies):
            omega = sp.simplify(energy - final_energy)
            if omega.is_positive:
                blocks.setdefault(omega, sp.zeros(d))[j, i] = primary[j, i]
            elif omega.is_nonpositive is not True:
                raise ValueError('could not certify the ordering of exact energies')
    frequencies = tuple(sorted(blocks, key=sp.default_sort_key))
    jumps = tuple(_clean(g * sp.sqrt(w / (omega_scale + w)) * blocks[w])
                  for w in frequencies)
    rate = _clean(sum((jump.H * jump for jump in jumps), sp.zeros(d)))
    eigenvectors, diagonal = rate.diagonalize()
    inverse = eigenvectors.inv()
    survival_values, f_values = [], []
    for i in range(d):
        value = sp.simplify(diagonal[i, i])
        if value.is_nonnegative is not True:
            raise ValueError('could not certify the exact nonnegative rate spectrum')
        survival_values.append(sp.exp(-delta * value / 2))
        f_values.append(sp.sqrt(delta) if value == 0 else
                        sp.sqrt((1 - sp.exp(-delta * value)) / value))
    survival = _clean(eigenvectors * sp.diag(*survival_values) * inverse)
    f_rate = _clean(eigenvectors * sp.diag(*f_values) * inverse)
    free = sp.diag(*[sp.exp(-sp.I * delta * x) for x in energies])
    kraus = (sp.ImmutableMatrix(_clean(free * survival)),) + tuple(
        sp.ImmutableMatrix(_clean(free * jump * f_rate)) for jump in jumps)
    return EmissionInstrument(energies, sp.ImmutableMatrix(primary), frequencies,
                              tuple(sp.ImmutableMatrix(jump) for jump in jumps),
                              sp.ImmutableMatrix(rate), kraus, delta)
