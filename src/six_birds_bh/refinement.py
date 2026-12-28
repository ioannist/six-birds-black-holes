"""Exact tiny spectator refinements with the original physical readout retained.

Padding is a declared embedding of a fixed circuit, not a sampler for a larger
random-circuit ensemble. References move past the new physical blanks; they
remain distinct from the inaccessible formation purifier.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json

import sympy as sp

from .circuits import DenseState, initial_state


def fixtures():
    return [
        dict(id="identity2", n=2, m=1, k=1, padding=1,
             steps=[dict(gates=[], emitted=0), dict(gates=[], emitted=1)]),
        dict(id="swap2", n=2, m=1, k=1, padding=1,
             steps=[dict(gates=[["cx", 0, 1], ["cx", 1, 0], ["cx", 0, 1]], emitted=0),
                    dict(gates=[], emitted=1)]),
        dict(id="scrambled3", n=3, m=1, k=1, padding=1,
             steps=[dict(gates=[["h", 0], ["cx", 0, 1], ["s", 1], ["cx", 1, 2]], emitted=2),
                    dict(gates=[["h", 1], ["cx", 1, 0]], emitted=0),
                    dict(gates=[["s", 1]], emitted=1)]),
    ]


def source_options(m, k):
    return [dict(id=f"classical/{d}/{f}", diary=d, formation=f)
            for d in range(1 << m) for f in range(1 << k)] + [
        dict(id=f"conditioned_quantum/{f}", quantum_diary=True, formation=f)
        for f in range(1 << k)] + [
        dict(id="coherent_formation_purified", quantum_diary=True, purify_formation=True)]


def wire_map(q, n, padding):
    return q if q < n else q + padding


def basis_map(index, total, n, padding):
    return sum(((index >> q) & 1) << wire_map(q, n, padding) for q in range(total))


def matrix_digest(matrix):
    values = [[str(v) for v in matrix.row(i)] for i in range(matrix.rows)]
    return sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()


def run_fixture(spec):
    n, m, k, padding = (spec[x] for x in ("n", "m", "k", "padding"))
    assert n > 0 and padding > 0 and len(spec["steps"]) == n
    options = source_options(m, k)
    old = {}; padded = {}
    for option in options:
        arguments = {key: value for key, value in option.items() if key != "id"}
        old[option["id"]] = initial_state(DenseState, n=n, m=m, k=k, **arguments)
        padded[option["id"]] = initial_state(DenseState, n=n + padding, m=m, k=k, **arguments)
    active = set(range(n)); radiation = []; clocks = []
    for t in range(n + 1):
        snapshots = []
        for option in options:
            a = old[option["id"]]; b = padded[option["id"]]
            expected = [sp.Integer(0)] * (1 << b.n)
            for index, amplitude in enumerate(a.vector):
                expected[basis_map(index, a.n, n, padding)] = amplitude
            assert b.vector == expected, "actual source/purifier embedding changed"
            cuts = []
            reference = list(range(n, n + m)) if option.get("quantum_diary") else []
            for size in range(len(active) + 1):
                for interior in combinations(sorted(active), size):
                    access = sorted(set(radiation) | set(interior)) + reference
                    rho = a.density(access)
                    transported = b.density([wire_map(q, n, padding) for q in access])
                    assert rho == transported, "full original access matrix did not return"
                    purity = sp.simplify(sp.trace(rho * rho))
                    cuts.append(dict(interior=list(interior), kept_original_wires=access,
                                     density_sha256=matrix_digest(rho), purity=str(purity)))
            original_clock = Fraction(t, n); padded_clock = Fraction(t, n + padding)
            bound = Fraction(padding, n + padding)
            assert abs(original_clock - padded_clock) <= bound
            assert Fraction(n + padding, n) * padded_clock == original_clock
            snapshots.append(dict(source=option, original_total_wires=a.n,
                                  original_vector=[str(x) for x in a.vector],
                                  padded_vector=[str(x) for x in b.vector], cuts=cuts,
                                  normalized_clock=str(original_clock),
                                  padded_normalized_clock=str(padded_clock),
                                  normalization_error_bound=str(bound)))
        clocks.append(dict(time=t, radiation=list(radiation), active=sorted(active), snapshots=snapshots))
        if t < n:
            step = spec["steps"][t]
            assert step["emitted"] in active
            for gate in step["gates"]:
                assert set(gate[1:]) <= active, "gate acts on emitted wire or environment"
                for state in list(old.values()) + list(padded.values()):
                    state.gate(gate[0], *gate[1:])
            active.remove(step["emitted"]); radiation.append(step["emitted"])
    return dict(spec=spec, clocks=clocks,
                extra_emissions=[n + j for j in range(padding)],
                extra_words_empty=True,
                new_random_ensemble_identification=False,
                actual_larger_saturation_or_collapse_clock_identified=False)


def produce():
    # A non-inert extension destroys the original marginal even though its
    # dimensions and projection map look exactly like the allowed extension.
    original = DenseState(1); original.gate("h", 0)
    incompatible = DenseState(2); incompatible.gate("h", 0); incompatible.gate("cx", 0, 1)
    before = original.density([0]); after = incompatible.density([0])
    assert before != after
    return dict(schema="bh-exact-refinement-models-v1", fixtures=[run_fixture(s) for s in fixtures()],
                controls=dict(non_inert_extension=dict(original_density=[str(x) for x in before],
                              changed_projected_density=[str(x) for x in after],
                              original_purity=str(sp.trace(before * before)),
                              changed_purity=str(sp.trace(after * after))),
                              doubled_normalization=dict(original_endpoint="1", mapped_endpoint="1/2")),
                scope="Three exact tiny actual circuits; all original sources and access cuts, with Ref/EF chart transport. No larger random-ensemble or limit theorem.",
                full_goal_complete=False)
