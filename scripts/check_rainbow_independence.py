#!/usr/bin/env python3
"""Exact original-source controls for the selected design independence route.

Actual H/CX density evolution is compared with separately written source
entries and tropical readouts. The small dimensions do not prove the growing
family, all native programs or a physical MM-to-evaporation adapter.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/rainbow_independence_v1.json"


def zero(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def bits(k, width):
    return tuple((k >> (width-1-j)) & 1 for j in range(width))


def hadamard(M, wire):
    dim = len(M)
    mask = 1 << ((dim.bit_length()-1)-1-wire)
    out = zero(dim)
    for i in range(dim):
        for j in range(dim):
            for a in range(2):
                for b in range(2):
                    phase = (-1) ** (((i & mask) != 0)*a + ((j & mask) != 0)*b)
                    out[i][j] += Q(phase, 2) * M[(i & ~mask) | (a*mask)][(j & ~mask) | (b*mask)]
    return out


def cx(M, control, target):
    width = len(M).bit_length()-1
    cm, tm = 1 << (width-1-control), 1 << (width-1-target)
    p = lambda i: i ^ (tm if i & cm else 0)
    return [[M[p(i)][p(j)] for j in range(len(M))] for i in range(len(M))]


def source_word(M, h, offset=0, bell=True):
    for i in range(h):
        if bell:
            M = hadamard(M, offset+i)
        M = cx(M, offset+i, offset+h+1+i)
    return hadamard(M, offset+h)


def partial(M, keep):
    width = len(M).bit_length()-1
    keep = tuple(keep)
    discard = tuple(j for j in range(width) if j not in keep)
    out = zero(2**len(keep))
    for i, row in enumerate(M):
        bi = bits(i, width)
        ii = sum(bi[k] << (len(keep)-1-p) for p, k in enumerate(keep))
        for j, value in enumerate(row):
            if not value:
                continue
            bj = bits(j, width)
            if all(bi[k] == bj[k] for k in discard):
                jj = sum(bj[k] << (len(keep)-1-p) for p, k in enumerate(keep))
                out[ii][jj] += value
    return out


def trace(M):
    return sum((M[i][i] for i in range(len(M))), Q(0))


def purity(M):
    return sum((M[i][j]*M[j][i] for i in range(len(M)) for j in range(len(M))), Q(0))


def bell_overlap(M):
    return sum((M[i][j] for i in [0, 3] for j in [0, 3]), Q(0)) / 2


def classical_initial(h, d):
    n = 2*h+1
    M = zero(2**n)
    M[d << h][d << h] = 1
    return M


def quantum_initial(h, dephased=False):
    n = 2*h+1
    M = zero(2**(n+1))
    for r in range(2):
        for s in range(2):
            if not dephased or r == s:
                M[(r << n) | (r << h)][(s << n) | (s << h)] = Q(1, 2)
    return M


def analytic_source(h, quantum, d=0):
    n = 2*h+1
    dim = 2**(n+int(quantum))
    M = zero(dim)
    for i in range(dim):
        a = bits(i, n+int(quantum))
        r, x = (a[0], a[1:]) if quantum else (None, a)
        if any(x[k] != x[h+1+k] for k in range(h)):
            continue
        for j in range(dim):
            b = bits(j, n+int(quantum))
            s, y = (b[0], b[1:]) if quantum else (None, b)
            if any(y[k] != y[h+1+k] for k in range(h)):
                continue
            sign = r*x[h]+s*y[h] if quantum else d*(x[h]+y[h])
            M[i][j] = Q((-1)**sign, 2**(h+1+int(quantum)))
    return M


def entropy_from_purity(p, n):
    matches = [k for k in range(n+1) if p == Q(1, 2**k)]
    assert len(matches) == 1
    return matches[0]


def encode(M):
    return [[i, j, str(x)] for i, row in enumerate(M) for j, x in enumerate(row) if x]


def check():
    rows = []
    full_entries = all_units = 0
    for h in [1, 2]:
        n, N = 2*h+1, 2**(2*h+1)
        classical = []
        first_radiation = []
        for d in range(2):
            actual = source_word(classical_initial(h, d), h)
            assert actual == analytic_source(h, False, d)
            full_entries += N*N
            path = [0] + [entropy_from_purity(purity(partial(actual, range(t))), n)
                          for t in range(1, n+1)]
            assert path == [min(t, n-t) for t in range(n+1)]
            classical.append(path)
            first_radiation.append(partial(actual, [0]))
            # A real X read of the SAME emitted D: no source-label oracle.
            diary = partial(actual, [h])
            for b in range(2):
                prob = (diary[0][0]+diary[1][1]+(-1)**b*(diary[0][1]+diary[1][0]))/2
                assert prob == int(b == d)
        assert first_radiation[0] == first_radiation[1]

        q = source_word(quantum_initial(h), h, offset=1)
        assert q == analytic_source(h, True)
        full_entries += 4*N*N
        quantum_path = [0] + [entropy_from_purity(purity(partial(q, range(1, t+1))), n)
                              for t in range(1, n+1)]
        assert quantum_path == [min(t, n-t+1) for t in range(n+1)]
        assert bell_overlap(partial(q, [1, h+2])) == 1
        # Ref is independent of EVERY early radiation register before D.
        early = partial(q, [0]+list(range(1, h+1)))
        assert early == [[Q(int(i == j), 2**(h+1)) for j in range(2**(h+1))]
                         for i in range(2**(h+1))]
        decoded = hadamard(q, h+1)
        assert bell_overlap(partial(decoded, [0, h+1])) == 1
        # All zero-gate original output choices, and any fresh zero output.
        zero_fidelities = [bell_overlap(partial(q, [0, j+1])) for j in range(n)]
        assert zero_fidelities[h] == 0
        assert all(x == Q(1, 4) for j, x in enumerate(zero_fidelities) if j != h)
        fresh_fidelity = Q(1, 4)

        # Four unknown-input matrix units pass the actual channel, not just
        # the two classical words or a scalar entropy. Complex linearity
        # then retains arbitrary Ref/off-diagonal blocks.
        for a in range(2):
            for b in range(2):
                unit = zero(N)
                unit[a << h][b << h] = 1
                result = partial(hadamard(source_word(unit, h), h), [h])
                expected = zero(2)
                expected[a][b] = 1
                assert result == expected
                all_units += 1

        # Coherence control leaves ALL basis-catalog/quantum entropy curves
        # unchanged, but fails the entanglement recovery target.
        dephased = source_word(quantum_initial(h, dephased=True), h, offset=1)
        assert all(partial(dephased, range(1, t+1)) == partial(q, range(1, t+1))
                   for t in range(n+1))
        assert bell_overlap(partial(hadamard(dephased, h+1), [0, h+1])) == Q(1, 2)
        nonscrambling = source_word(classical_initial(h, 0), h, bell=False)
        assert purity(partial(nonscrambling, [0])) == 1
        assert bell_overlap(partial(nonscrambling, [0, h+1])) == Q(1, 2)

        discrepancies = []
        for mref, path in [(0, classical[0]), (1, quantum_path)]:
            mismatch = 0
            for t, value in enumerate(path):
                next_t = min(t+1, n)
                island = value if t == n else min(value+1, n-next_t+mref)
                assert island == path[next_t]
                hawking = value if t == n else value+1
                mismatch += hawking != path[next_t]
            discrepancies.append(str(Q(mismatch, n+1)))
        assert discrepancies == [str(Q(1, 2)), str(Q(h, 2*h+2))]

        # Literal independent moment-null test, evaluated without allocating
        # a dense N² by N² array. Kronecker trace factorization is exact.
        pop = zero(N)
        pop[0][0], pop[1][1] = 1, -1
        changed_pop = source_word(pop, h)
        assert trace(changed_pop) == 0 and purity(changed_pop) == 2
        norm_sq = N*purity(changed_pop)
        gamma, e2 = Q(1, 4), Q(1, 4*N)
        assert norm_sq == 2*N and norm_sq > gamma**2*norm_sq
        assert N*e2 == gamma
        # A fixed inverse-verification projector for THIS fixed source word
        # has full-design probability1 vs1/N. It is not retuned to a drawn
        # Haar alpha; that would be a different, adaptive experiment.
        verification_gap = 1-Q(1, N)
        assert verification_gap > e2
        rows.append(dict(h=h, n=n, physical_dimension=N,
                         common_MM_exposure_domain=(n >= 4),
                         classical_paths=classical, quantum_path=quantum_path,
                         classical_first_Page=h, quantum_first_Page=h+1,
                         actual_Bell_overlap="1", one_H_recovery_fidelity="1",
                         zero_gate_original_output_fidelities=list(map(str, zero_fidelities)),
                         zero_gate_fresh_output_fidelity=str(fresh_fidelity),
                         Hawking_weighted_TV=discrepancies,
                         island_weighted_TV=["0", "0"],
                         same_current_different_future=True,
                         quantum_coherence_control_fidelity="1/2",
                         moment_test_squared_norm=str(norm_sq),
                         moment_HS_tolerance=str(gamma), full_diamond_tolerance=str(e2),
                         fixed_verification_probability_gap=str(verification_gap),
                         quantum_source_sha256=hashlib.sha256(json.dumps(encode(q)).encode()).hexdigest()))
    return dict(schema="bh-rainbow-independence-v1", milestone="P9.INDEPENDENCE",
                milestone_accepted=False, original_milestones_complete=78,
                exact_coverage=dict(physical_sizes=[3, 5], full_source_entries=full_entries,
                                    unknown_diary_matrix_unit_returns=all_units,
                                    deterministic_source_not_design=True,
                                    coherence_and_nonscrambling_controls=True),
                cases=rows, old_model_runs=0,
                scope="New exact bare-source/island/named-pair/recovery-output/moment controls. "
                      "Not a growing-family proof, exhaustive native-code lower bound, "
                      "physical MM/source recognition or all original A conjunction.",
                source_hashes={"scripts/check_rainbow_independence.py":
                               hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = check()
    data = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args.write:
        CERT.write_text(data)
    else:
        assert CERT.read_text() == data, "current source certificate differs"
    print(json.dumps({k: report[k] for k in ["exact_coverage", "scope"]}, sort_keys=True))


if __name__ == "__main__":
    main()
