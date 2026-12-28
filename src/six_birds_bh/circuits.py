"""Exact dense reference and emission schedule, without numerical entropy fits.

Emission relabels an active physical wire as radiation. This is the active-register
presentation of swapping it into a fresh slot and dropping its reset slot.
"""

from dataclasses import dataclass
import sympy as sp

from .stabilizer import StabilizerState


@dataclass(frozen=True)
class Gate:
    name: str
    wires: tuple[int, ...]


@dataclass(frozen=True)
class Step:
    gates: tuple[Gate, ...]
    emitted: int


class DenseState:
    def __init__(self, n):
        self.n = n
        self.vector = [sp.Integer(i == 0) for i in range(1 << n)]

    def gate(self, name, *wires):
        arity = 2 if name == "cx" else 1
        if len(wires) != arity or len(set(wires)) != len(wires) or any(
                q not in range(self.n) for q in wires):
            raise ValueError("invalid gate wires")
        a = wires[0]
        if name == "cx":
            b = wires[1]
            result = [sp.Integer(0)] * len(self.vector)
            for i, v in enumerate(self.vector):
                result[i ^ ((((i >> a) & 1) << b))] = v
            self.vector = result
            return
        if name == "h":
            matrix = ((1 / sp.sqrt(2), 1 / sp.sqrt(2)),
                      (1 / sp.sqrt(2), -1 / sp.sqrt(2)))
        elif name == "x":
            matrix = ((0, 1), (1, 0))
        elif name == "z":
            matrix = ((1, 0), (0, -1))
        elif name in ("s", "sdg", "t", "tdg"):
            phase = {"s": sp.I, "sdg": -sp.I,
                     "t": (1 + sp.I) / sp.sqrt(2), "tdg": (1 - sp.I) / sp.sqrt(2)}[name]
            matrix = ((1, 0), (0, phase))
        else:
            raise ValueError(f"unknown gate: {name}")
        result = self.vector.copy()
        for i in range(len(self.vector)):
            if not (i >> a) & 1:
                j = i | (1 << a)
                result[i] = sp.expand(matrix[0][0] * self.vector[i] + matrix[0][1] * self.vector[j])
                result[j] = sp.expand(matrix[1][0] * self.vector[i] + matrix[1][1] * self.vector[j])
        self.vector = result

    def density(self, wires):
        wires = tuple(wires)
        if len(set(wires)) != len(wires) or any(q not in range(self.n) for q in wires):
            raise ValueError("invalid subsystem")
        other = tuple(q for q in range(self.n) if q not in wires)
        def packed(i, selected):
            return sum(((i >> q) & 1) << j for j, q in enumerate(selected))
        matrix = sp.zeros(1 << len(wires), 1 << len(other))
        for i, v in enumerate(self.vector):
            matrix[packed(i, wires), packed(i, other)] = v
        return (matrix * matrix.conjugate().T).applyfunc(sp.simplify)

    def purity(self, wires):
        rho = self.density(wires)
        return sp.simplify(sp.trace(rho * rho))

    def stabilizer_entropy_bits(self, wires):
        wires = tuple(wires)
        purity = self.purity(wires)
        for s in range(len(wires) + 1):
            if purity == sp.Rational(1, 1 << s):
                return s
        raise ValueError(f"purity {purity} is not an integral-bit stabilizer entropy")


def preparation_word(n, m=0, k=0, diary=0, formation=0,
                     quantum_diary=False, purify_formation=False):
    """The actual constructor's zero-input word, with Ref/E_F indices retained."""
    if n < 1 or min(m, k, diary, formation) < 0 or m + k > n:
        raise ValueError("invalid register sizes")
    if diary >= 1 << m or formation >= 1 << k:
        raise ValueError("catalog label outside register")
    if quantum_diary and diary != 0:
        raise ValueError("Bell diary has no classical diary label")
    if purify_formation and formation != 0:
        raise ValueError("purified formation has no conditioned formation label")
    ref_count = m if quantum_diary else 0
    total = n + ref_count + (k if purify_formation else 0)
    gates = []
    for q in range(m):
        if quantum_diary:
            gates += [Gate("h", (q,)), Gate("cx", (q, n + q))]
        elif (diary >> q) & 1:
            gates.append(Gate("x", (q,)))
    for j in range(k):
        q = m + j
        if purify_formation:
            gates += [Gate("h", (q,)), Gate("cx", (q, n + ref_count + j))]
        elif (formation >> j) & 1:
            gates.append(Gate("x", (q,)))
    return total, tuple(gates)


def initial_state(backend, n, m=0, k=0, diary=0, formation=0,
                  quantum_diary=False, purify_formation=False):
    total, gates = preparation_word(n, m, k, diary, formation, quantum_diary, purify_formation)
    state = backend(total)
    for gate in gates:
        state.gate(gate.name, *gate.wires)
    return state


def trajectory(state, n, steps):
    if n < 1 or n > state.n or len(steps) != n:
        raise ValueError("schedule must emit exactly n physical wires")
    active = set(range(n))
    radiation = []
    entropy = [0]
    for step in steps:
        if step.emitted not in active:
            raise ValueError("emitted wire is not in the hole")
        for gate in step.gates:
            if not set(gate.wires) <= active:
                raise ValueError("evaporation gate touches radiation or environment")
            state.gate(gate.name, *gate.wires)
        active.remove(step.emitted)
        radiation.append(step.emitted)
        entropy.append(state.entropy_bits(radiation) if isinstance(state, StabilizerState)
                       else state.stabilizer_entropy_bits(radiation))
    return entropy


def mismatch_sets(entropy, n, m=0):
    if len(entropy) != n + 1:
        raise ValueError("trajectory length does not match n")
    hawking = [t for t in range(n) if entropy[t + 1] != min(entropy[t] + 1, n)]
    island = [t for t in range(n) if entropy[t + 1] != min(t + 1, n - t - 1 + m)]
    saturation = next(t for t in range(n + 1) if entropy[t] >= n - t + m - 1)
    return {"hawking": hawking, "island": island, "saturation": saturation}
