"""Literal iid H/S/T/CX words on one retained shrinking-hole history.

The finite probability law is uniform on gate *syntax*, with multiplicities of
matrix images retained. Sampling uses a caller-owned ``randrange`` generator;
a seeded finite batch is a reproducible realization, not a proof of ideal iid
randomness or of an asymptotic law. Exact matrices reuse the P51 Q(sqrt(2), i)
engine; emission only changes named-wire access, never the physical basis.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from typing import Iterable, Protocol

import sympy as sp

from .circuits import Gate, Step, preparation_word
from . import statuses as exact

NATIVE_SINGLE_GATES = ("h", "s", "t")
NATIVE_GATES = NATIVE_SINGLE_GATES + ("cx",)
BASIS_ORDER = "big endian, physical wires 0..n-1, then Ref, then E_F"


class RandRange(Protocol):
    def randrange(self, stop: int) -> int: ...


def _natural(value: int, name: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a natural number")
    return value


def _wire_tuple(wires: Iterable[int]) -> tuple[int, ...]:
    result = tuple(wires)
    if any(type(q) is not int or q < 0 for q in result) or len(set(result)) != len(result):
        raise ValueError("wire labels must be distinct natural numbers")
    return result


def native_alphabet(wires: int | Iterable[int]) -> tuple[Gate, ...]:
    """Each H_i,S_i,T_i and each ordered distinct CX_ij appears exactly once."""
    if type(wires) is int:
        active = tuple(range(_natural(wires, "wire count")))
    else:
        active = _wire_tuple(wires)
    return tuple(Gate(name, (q,)) for name in NATIVE_SINGLE_GATES for q in active) + tuple(
        Gate("cx", (a, b)) for a in active for b in active if a != b)


def alphabet_cardinality(n: int) -> int:
    n = _natural(n, "wire count")
    return n * (n + 2)


def validate_word(word: Iterable[Gate], active: Iterable[int]) -> tuple[Gate, ...]:
    active_set = set(_wire_tuple(active))
    result = tuple(word)
    for gate in result:
        if not isinstance(gate, Gate) or gate.name not in NATIVE_GATES:
            raise ValueError("word contains a non-native gate")
        arity = 2 if gate.name == "cx" else 1
        if (type(gate.wires) is not tuple or len(gate.wires) != arity
                or len(set(gate.wires)) != arity
                or any(type(q) is not int or q not in active_set for q in gate.wires)):
            raise ValueError("native gate has illegal placement")
    return result


def enumerate_words(wires: int | Iterable[int], length: int):
    """Enumerate actual words without matrix-image deduplication."""
    length = _natural(length, "word length")
    yield from product(native_alphabet(wires), repeat=length)


def word_cardinality(n: int, length: int) -> int:
    return alphabet_cardinality(n) ** _natural(length, "word length")


def word_mass(n: int, length: int) -> Fraction:
    cardinality = word_cardinality(n, length)
    if cardinality == 0:
        raise ValueError("positive length on an empty alphabet has no probability law")
    return Fraction(1, cardinality)


def native_inverse(word: Iterable[Gate]) -> tuple[Gate, ...]:
    """Actual adjoint native word: H/CX once, S three times, T seven times.

    This is a full-access inverse construction, not a radiation-only decoder.
    """
    word = tuple(word)
    wires = tuple(sorted({q for gate in word for q in gate.wires}))
    validate_word(word, wires)
    copies = {"h": 1, "s": 3, "t": 7, "cx": 1}
    return tuple(gate for gate in reversed(word) for _ in range(copies[gate.name]))


def swap_word(a: int, b: int) -> tuple[Gate, ...]:
    _natural(a, "first wire")
    _natural(b, "second wire")
    if a == b:
        return ()
    return (Gate("cx", (a, b)), Gate("cx", (b, a)), Gate("cx", (a, b)))


def gate_tokens(word: Iterable[Gate]) -> tuple[tuple, ...]:
    return tuple((g.name, *g.wires) for g in word)


@lru_cache(maxsize=512)
def _word_matrix(n: int, word: tuple[Gate, ...]) -> sp.ImmutableMatrix:
    return sp.ImmutableMatrix(exact.word_matrix(n, gate_tokens(word)))


def word_matrix(n: int, word: Iterable[Gate]) -> sp.ImmutableMatrix:
    """Complete phase-fixed matrix, exactly in Q(sqrt(2),i)."""
    n = _natural(n, "physical wire count")
    word = validate_word(word, range(n))
    return _word_matrix(n, word)


@dataclass(frozen=True)
class NativeSourceSpec:
    """Declared finite lengths indexed by active hole size, including length(0)=0."""
    n: int
    lengths_by_hole: tuple[int, ...]
    emission_order: tuple[int, ...] | None = None

    def __post_init__(self):
        _natural(self.n, "physical wire count")
        lengths = tuple(self.lengths_by_hole)
        if len(lengths) != self.n + 1 or any(type(v) is not int or v < 0 for v in lengths):
            raise ValueError("one natural word length is required for each hole size")
        if lengths[0] != 0:
            raise ValueError("the terminal empty hole executes no gates")
        order = tuple(range(self.n)) if self.emission_order is None else _wire_tuple(self.emission_order)
        if len(order) != self.n or set(order) != set(range(self.n)):
            raise ValueError("emission order must be a physical-wire permutation")
        object.__setattr__(self, "lengths_by_hole", lengths)
        object.__setattr__(self, "emission_order", order)

    def active(self, step: int) -> tuple[int, ...]:
        if type(step) is not int or not 0 <= step <= self.n:
            raise ValueError("step outside evaporation history")
        return self.emission_order[step:]

    @property
    def cardinality(self) -> int:
        result = 1
        for h in range(1, self.n + 1):
            result *= word_cardinality(h, self.lengths_by_hole[h])
        return result

    @property
    def atom_mass(self) -> Fraction:
        return Fraction(1, self.cardinality)


@dataclass(frozen=True)
class NativeHistory:
    """Immutable words sampled once, with one legal word before each emission."""
    spec: NativeSourceSpec
    words: tuple[tuple[Gate, ...], ...]

    def __post_init__(self):
        if not isinstance(self.spec, NativeSourceSpec) or len(self.words) != self.spec.n:
            raise ValueError("history must contain exactly one word per emission")
        words = tuple(validate_word(word, self.spec.active(t)) for t, word in enumerate(self.words))
        if any(len(word) != self.spec.lengths_by_hole[self.spec.n - t]
               for t, word in enumerate(words)):
            raise ValueError("history does not have its declared finite word lengths")
        object.__setattr__(self, "words", words)

    @property
    def steps(self) -> tuple[Step, ...]:
        return tuple(Step(word, emitted) for word, emitted in zip(
            self.words, self.spec.emission_order, strict=True))

    def _clock(self, clock: int) -> int:
        if type(clock) is not int or not 0 <= clock <= self.spec.n:
            raise ValueError("clock outside evaporation history")
        return clock

    def prefix_word(self, clock: int) -> tuple[Gate, ...]:
        return tuple(g for word in self.words[:self._clock(clock)] for g in word)

    def tail_prefix_word(self, clock: int) -> tuple[Gate, ...]:
        """At positive clocks, this suffix excludes the same initial word U_0."""
        return tuple(g for word in self.words[1:self._clock(clock)] for g in word)

    def prefix_matrix(self, clock: int) -> sp.ImmutableMatrix:
        return word_matrix(self.spec.n, self.prefix_word(clock))

    def tail_prefix_matrix(self, clock: int) -> sp.ImmutableMatrix:
        return word_matrix(self.spec.n, self.tail_prefix_word(clock))

    def radiation(self, clock: int) -> tuple[int, ...]:
        return self.spec.emission_order[:self._clock(clock)]


def sample_history(spec: NativeSourceSpec, rng: RandRange) -> NativeHistory:
    """Draw independent equally weighted syntax letters once for the whole history.

    The caller supplies the randomness. No gates are drawn by any clock/readout
    method, and no images, states, or selected successful words are resampled.
    """
    words = []
    for t in range(spec.n):
        alphabet = native_alphabet(spec.active(t))
        selected = []
        for _ in range(spec.lengths_by_hole[spec.n - t]):
            index = rng.randrange(len(alphabet))
            if type(index) is not int or not 0 <= index < len(alphabet):
                raise ValueError("randrange generator returned an invalid letter index")
            selected.append(alphabet[index])
        words.append(tuple(selected))
    return NativeHistory(spec, tuple(words))


@dataclass(frozen=True)
class PreparedNativeState:
    history: NativeHistory
    clock: int
    diary_width: int
    formation_width: int
    quantum_diary: bool
    purify_formation: bool
    ket: sp.ImmutableMatrix

    @property
    def physical(self) -> tuple[int, ...]:
        return tuple(range(self.history.spec.n))

    @property
    def reference(self) -> tuple[int, ...]:
        n = self.history.spec.n
        return tuple(range(n, n + (self.diary_width if self.quantum_diary else 0)))

    @property
    def formation_environment(self) -> tuple[int, ...]:
        first = self.history.spec.n + len(self.reference)
        return tuple(range(first, first + (self.formation_width if self.purify_formation else 0)))

    @property
    def total(self) -> int:
        return self.history.spec.n + len(self.reference) + len(self.formation_environment)

    def density(self, wires: Iterable[int]) -> sp.ImmutableMatrix:
        wires = _wire_tuple(wires)
        if any(q >= self.total for q in wires):
            raise ValueError("selected density wire outside the prepared source")
        return sp.ImmutableMatrix(exact.reduce_to(exact.pure(self.ket), self.total, wires))

    def physical_density(self) -> sp.ImmutableMatrix:
        return self.density(self.physical)

    def coherent_environment(self, access: Iterable[int]) -> tuple[int, ...]:
        access = _wire_tuple(access)
        if not set(access) <= set(self.physical):
            raise ValueError("decoder access is restricted to physical wires")
        return tuple(q for q in self.physical if q not in access) + self.formation_environment

    def coherent_defect(self, access: Iterable[int]) -> sp.ImmutableMatrix:
        """Ref versus (unobserved physical wires, E_F); E_F is retained."""
        environment = self.coherent_environment(access)
        joint = self.density(self.reference + environment)
        return sp.ImmutableMatrix(exact.simple(joint - sp.kronecker_product(
            self.density(self.reference), self.density(environment))))


def prepare_state(history: NativeHistory, clock: int, *, m: int = 0, k: int = 0,
                  diary: int = 0, formation: int = 0, quantum_diary: bool = False,
                  purify_formation: bool = False) -> PreparedNativeState:
    """Existing original constructor, followed by the SAME retained physical prefix.

    Pure conditioned formation members and the E_F-purified operational source
    are different calls. Both use the existing preparation_word convention.
    """
    history._clock(clock)
    for value, name in ((m, "diary width"), (k, "formation width"),
                        (diary, "diary label"), (formation, "formation label")):
        _natural(value, name)
    if type(quantum_diary) is not bool or type(purify_formation) is not bool:
        raise ValueError("preparation flags must be booleans")
    total, preparation = preparation_word(history.spec.n, m, k, diary, formation,
                                           quantum_diary, purify_formation)
    ket = sp.zeros(1 << total, 1)
    ket[0] = 1
    # Preparation X gates are outside the sampled native scrambling alphabet.
    for gate in preparation + history.prefix_word(clock):
        ket = exact.simple(exact.gate_matrix(total, (gate.name, *gate.wires)) * ket)
    return PreparedNativeState(history, clock, m, k, quantum_diary, purify_formation,
                               sp.ImmutableMatrix(ket))


def encode_matrix(matrix) -> list:
    """Canonical rational coefficient slots [a,b,c,d] for a+b√2+i(c+d√2)."""
    return exact.matrix(matrix)
