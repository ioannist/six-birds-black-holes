#!/usr/bin/env python3
"""Exact original-history return for the declared bare binary infaller.

Reconstructs the physical source using the independent analytic P56 fixture.
The eight-history law is checked against actual uninserted and target-first
Kraus branches. Finite ancilla/selector checks are controls; Lean carries the
universal constructor/cap/processor quantifiers.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import runpy


ROOT = Path(__file__).resolve().parents[1]
helper = runpy.run_path(str(ROOT / 'review/exploration/P56_PARTNER_AUDIT.py'))
mul, branch, trace, scale, add, base, original = (
    helper[n] for n in
    ('mul', 'branch', 'trace', 'scale', 'add', 'rankone_base', 'original')
)


def adjoint(matrix):
    return {(j, i): v for (i, j), v in matrix.items()}


def pack(index, wires):
    return sum(((index >> wire) & 1) << k for k, wire in enumerate(wires))


def discard(matrix, wire_count, kept):
    removed = [i for i in range(wire_count) if i not in kept]
    result = defaultdict(F)
    for (i, j), value in matrix.items():
        if pack(i, removed) == pack(j, removed):
            result[pack(i, kept), pack(j, kept)] += value
    return {ij: v for ij, v in result.items() if v}


def z_branch(matrix, outcome):
    return {(i, j): v for (i, j), v in matrix.items()
            if i >> 2 == outcome and j >> 2 == outcome}


def main():
    identity = {(i, i): F(1) for i in range(16)}
    yes = add(*[base(0, z) for z in range(4)])
    bare = {True: yes, False: add(identity, scale(yes, -1))}
    xx = {(j ^ 12, j): F(1) for j in range(16)}
    target = {t: scale(add(identity, scale(xx, (-1)**t)), F(1, 2))
              for t in range(2)}
    sources = {d: original(d)[1] for d in range(2)}
    histories = list(product((False, True), range(2), range(2)))
    weights = {h: F(1, 16) if h[0] else F(3, 16) for h in histories}
    assert len(histories) == 8 and sum(weights.values()) == 1
    assert all(v > 0 for v in weights.values())
    assert add(*[mul(adjoint(k), k) for k in bare.values()]) == identity
    for b, k in bare.items():
        assert mul(k, k) == k and adjoint(k) == k
    raw_checks = target_checks = binary_checks = selected_checks = 0
    quantum_no_changes = set()
    target_masses = {}
    # Fresh-zero append embeds old indices unchanged. Full Z measures every
    # exterior bit, including the appended zeros. Quantum output selection is
    # implemented by partial trace after retaining this complete raw record.
    for ancillas in range(4):
        exterior_width = 2 + ancillas
        for d, b, z in product(range(2), (False, True), range(1 << exterior_width)):
            raw_state = z_branch(branch(bare[b], sources[d]), z)
            raw_mass = trace(raw_state)
            h_raw = sum(p for (bb, _, u), p in weights.items()
                        if bb == b and 3*u == z)
            assert raw_mass == h_raw
            raw_checks += 1
            conditioned = []
            for t in range(2):
                state = z_branch(branch(bare[b], branch(target[t], sources[d])), z)
                mass = trace(state)
                h_target = sum(p for (bb, tt, u), p in weights.items()
                               if bb == b and tt == t and 3*u == z)
                assert mass == h_target
                target_checks += 1
                conditioned.append(state)
                if ancillas == 0:
                    target_masses[d, t, b, z] = mass
            assert sum(trace(state) for state in conditioned) == raw_mass
            if not b and raw_mass and add(*conditioned) != raw_state:
                quantum_no_changes.add((d, z))
            for earlier in (False, True):
                tested = z_branch(branch(bare[b], branch(bare[earlier], sources[d])), z)
                assert tested == (raw_state if earlier == b else {})
                binary_checks += 1
            for mask in range(1 << exterior_width):
                kept = [0, 1] + [2+i for i in range(exterior_width) if (mask >> i) & 1]
                assert trace(discard(raw_state, 4+ancillas, kept)) == raw_mass
                for state in conditioned:
                    assert trace(discard(state, 4+ancillas, kept)) == trace(state)
                selected_checks += 1
    assert quantum_no_changes == set(product(range(2), (0, 3)))
    # Every Boolean function of the WHOLE measured record, including infaller
    # outcome, is allowed. Even arbitrary merges retain a fair partner.
    handler_checks = 0
    records = list(product((False, True), range(4)))
    for d, mask in product(range(2), range(1 << len(records))):
        for output in range(2):
            masses = [sum(target_masses[d, t, b, z]
                          for i, (b, z) in enumerate(records)
                          if ((mask >> i) & 1) == output) for t in range(2)]
            assert masses[0] == masses[1]
        # At the supported YES/old-00 record the opposite target always has
        # strictly positive mass, independent of what the handler prints.
        i = records.index((True, 0))
        wrong = 1 - ((mask >> i) & 1)
        assert target_masses[d, wrong, True, 0] == F(1, 16)
        handler_checks += 1
    # The independently costed G1 parallel-H/full-Z decoder is retained.
    hh = {(4*u+ab, 4*v+ab): F((-1)**((u & v).bit_count()), 2)
          for u, v, ab in product(range(4), repeat=3)}
    upper_checks = 0
    for d, t, b, z in product(range(2), range(2), (False, True), range(4)):
        mass = trace(z_branch(branch(hh, branch(bare[b], branch(target[t], sources[d]))), z))
        if t != ((z & 1) ^ (z >> 1)):
            assert mass == 0
        upper_checks += 1
    # A retained binary-preserving refinement does not inherit this passive
    # original-history return. This changes an operation, not a record label.
    xa = {(j ^ 2, j): F(1) for j in range(16)}
    xb = {(j ^ 1, j): F(1) for j in range(16)}
    xp = [scale(add(identity, scale(xa, (-1)**x)), F(1, 2)) for x in range(2)]
    yp = [scale(add(identity, scale(xb, (-1)**x)), F(1, 2)) for x in range(2)]
    refinement = {(b, x, y): mul(mul(xp[x], yp[y]), k)
                  for b, k in bare.items() for x, y in product(range(2), repeat=2)}
    for b in (False, True):
        assert add(*[mul(adjoint(k), k) for (bb, _, _), k in refinement.items()
                     if bb == b]) == bare[b]
    exceptional = refinement[False, 0, 1]
    before = [trace(z_branch(branch(exceptional, sources[d]), 0)) for d in range(2)]
    forgotten = sum(trace(z_branch(branch(exceptional, branch(p, sources[0])), 0))
                    for p in target.values())
    assert before == [F(0), F(1, 4)] and forgotten == F(1, 8)
    print(json.dumps({
        'status': 'PASS', 'arithmetic': 'stdlib Fraction',
        'declared_infaller': 'literal bare binary Bell Luders; no retained refinement',
        'original_sources': 2, 'positive_original_histories': len(histories),
        'actual_uninserted_raw_cells': raw_checks,
        'actual_target_first_cells': target_checks,
        'earlier_binary_full_branch_returns': binary_checks,
        'fresh_ancilla_counts_checked': list(range(4)),
        'quantum_output_selector_returns': selected_checks,
        'all_whole_record_Boolean_handlers_per_source': 256,
        'whole_handler_obstructions': handler_checks,
        'target_posterior_on_every_supported_record': ['1/2', '1/2'],
        'G1_native_HH_Z_control_cells': upper_checks,
        'NO_quantum_poststate_changed_cases': len(quantum_no_changes),
        'refinement_original_false_mass': str(before[0]),
        'refinement_original_true_mass': str(before[1]),
        'refinement_target_forgotten_false_mass': str(forgotten),
        'scope': 'exact original cut2 bare-infaller fixture; universal caps/codes/processors require Lean, no arbitrary refinement/all-time/coherent/gravity claim',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
