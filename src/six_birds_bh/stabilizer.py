"""Signed binary Pauli arithmetic, independent of the dense state simulator.

Convention: a Pauli is i**phase X**x Z**z. Bit q denotes physical wire q.
Every tableau here represents a pure stabilizer state on all its wires.
"""

from dataclasses import dataclass


@dataclass(frozen=True, order=True)
class Pauli:
    x: int
    z: int
    phase: int = 0

    def multiply(self, other):
        return Pauli(self.x ^ other.x, self.z ^ other.z,
                     (self.phase + other.phase + 2 * (self.z & other.x).bit_count()) % 4)

    def conjugate(self, name, wires):
        x, z, phase = self.x, self.z, self.phase
        a = wires[0]
        xa, za = (x >> a) & 1, (z >> a) & 1
        if name == "h":
            phase += 2 * xa * za
            if xa != za:
                x ^= 1 << a
                z ^= 1 << a
        elif name in ("s", "sdg"):
            phase += xa if name == "s" else -xa
            z ^= xa << a
        elif name == "x":
            phase += 2 * za
        elif name == "z":
            phase += 2 * xa
        elif name == "cx":
            b = wires[1]
            x ^= xa << b
            z ^= ((z >> b) & 1) << a
        else:
            raise ValueError(f"not a Clifford gate: {name}")
        return Pauli(x, z, phase % 4)


def binary_rank(rows, *, width=None):
    """Exact GF(2) rank by the column elimination proved in PackedRank.lean.

    Bit q is column q. Clearing a pivot from every row retains its zero row;
    zero and duplicate rows are harmless. An explicit width rejects high bits.
    """
    rows = list(rows)
    if any(row < 0 for row in rows):
        raise ValueError("packed rows must be nonnegative")
    required = max((row.bit_length() for row in rows), default=0)
    if width is None:
        width = required
    if width < required or width < 0:
        raise ValueError("packed row outside declared width")
    rank = 0
    for column in reversed(range(width)):
        pivot = next((row for row in rows if (row >> column) & 1), None)
        if pivot is not None:
            rows = [row ^ pivot if (row >> column) & 1 else row for row in rows]
            rank += 1
    return rank


class StabilizerState:
    def __init__(self, n, generators=None):
        if n < 1:
            raise ValueError("at least one wire required")
        self.n = n
        self.generators = tuple(generators) if generators is not None else tuple(
            Pauli(0, 1 << q) for q in range(n))
        if len(self.generators) != n:
            raise ValueError("pure-state tableau needs n independent generators")
        mask = (1 << n) - 1
        for g in self.generators:
            if g.x < 0 or g.z < 0 or (g.x | g.z) & ~mask:
                raise ValueError("Pauli outside wire set")
            if g.phase not in range(4) or g.phase % 2 != (g.x & g.z).bit_count() % 2:
                raise ValueError("non-Hermitian Pauli generator")
        for g in self.generators:
            for h in self.generators:
                if ((g.x & h.z).bit_count() + (g.z & h.x).bit_count()) % 2:
                    raise ValueError("noncommuting generators")
        if binary_rank((g.x | (g.z << n) for g in self.generators), width=2*n) != n:
            raise ValueError("dependent generators")

    def gate(self, name, *wires):
        expected = 2 if name == "cx" else 1
        if len(wires) != expected or len(set(wires)) != len(wires) or any(
                q not in range(self.n) for q in wires):
            raise ValueError("invalid gate wires")
        self.generators = tuple(g.conjugate(name, wires) for g in self.generators)

    def entropy_bits(self, wires):
        wires = tuple(wires)
        if len(set(wires)) != len(wires) or any(q not in range(self.n) for q in wires):
            raise ValueError("invalid subsystem")
        mask = sum(1 << q for q in wires)
        complement = ((1 << self.n) - 1) ^ mask
        rank_restriction = binary_rank(
            ((g.x & complement) | ((g.z & complement) << self.n) for g in self.generators),
            width=2*self.n)
        supported_rank = self.n - rank_restriction
        return len(wires) - supported_rank

    def group(self):
        """Explicit signed group; use only for tiny exhaustive fixtures."""
        elements = [Pauli(0, 0)]
        for g in self.generators:
            elements += [p.multiply(g) for p in elements]
        return tuple(sorted(elements))

    def key(self):
        return tuple((p.x, p.z, p.phase) for p in self.group())
