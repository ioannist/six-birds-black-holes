#!/usr/bin/env python3
"""New tiny native iid/source checks, using the existing P51 exact audit engine.

No old fixture producer/audit is called. Producer matrices use SymPy exact
Q(sqrt(2),i); independent checks reuse only the P51 Fraction-tuple arithmetic,
full-column propagation, and partial trace. No numerical tolerance or float is
used to certify equality, zero, inverse, overlap, collision, or decoupling.
"""
from collections import Counter
from dataclasses import FrozenInstanceError
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from six_birds_bh import native_source as native
from six_birds_bh.circuits import Gate
import check_status_core as exact

SCHEMA = "native-iid-retained-source-tiny-v1"
SOURCE_FILES = (
    "src/six_birds_bh/native_source.py", "scripts/check_native_source.py",
    "src/six_birds_bh/statuses.py", "scripts/check_status_core.py",
    "src/six_birds_bh/circuits.py",
)
LEAN_SOURCE_FILES = (
    "lean/SixBirdsBH/Limits/NativeWordSource.lean",
    "lean/SixBirdsBH/Limits/NativeCutSourceBridge.lean",
    "lean/SixBirdsBH/Limits/NativeDecouplingOverlap.lean",
    "lean/SixBirdsBH/Limits/NativeMomentNorms.lean",
)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def decode(matrix):
    return [[tuple(Fraction(v) for v in entry) for entry in row]
            for row in native.encode_matrix(matrix)]


def matrix_hash(matrix):
    return hashlib.sha256(json.dumps(exact.enc(matrix), separators=(",", ":")).encode()).hexdigest()


def tokens(word):
    return [[g.name, *g.wires] for g in word]


def kron(a, b):
    return [[exact.mul(a[i // len(b)][j // len(b[0])], b[i % len(b)][j % len(b[0])])
             for j in range(len(a[0]) * len(b[0]))] for i in range(len(a) * len(b))]


def subtract(a, b):
    return [[exact.sub(x, y) for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def purity(rho):
    return exact.tr(exact.mm(rho, rho))


def checked_matrix(n, word):
    """Compare ALL columns and phases against the reused independent engine."""
    u = exact.propagate(n, tokens(word))
    need(decode(native.word_matrix(n, word)) == u, "complete exact native matrix mismatch")
    need(exact.mm(exact.dag(u), u) == exact.eye(1 << n), "native matrix is not an isometry")
    need(exact.mm(u, exact.dag(u)) == exact.eye(1 << n), "native matrix reverse unitary identity")
    return u


def alphabet_and_word_checks():
    rows, images = [], []
    for n, lengths in ((1, (0, 1, 2)), (2, (0, 1)), (3, (0, 1))):
        alphabet = native.native_alphabet(n)
        need(len(alphabet) == len(set(alphabet)) == n * (n + 2), "literal alphabet cardinality")
        need(all(g.name in ("h", "s", "t", "cx") for g in alphabet), "alphabet changed")
        for length in lengths:
            count, distribution = 0, Counter()
            for word in native.enumerate_words(n, length):
                u = checked_matrix(n, word)
                inverse = native.native_inverse(word)
                need(len(inverse) <= 7 * len(word), "native inverse bill")
                adjoint = checked_matrix(n, inverse)
                need(adjoint == exact.dag(u), "native inverse is not the exact adjoint")
                need(exact.mm(adjoint, u) == exact.mm(u, adjoint) == exact.eye(1 << n),
                     "both native inverse identities")
                distribution[matrix_hash(u)] += 1
                count += 1
            cardinality = native.word_cardinality(n, length)
            need(count == cardinality and count * native.word_mass(n, length) == 1,
                 "normalized syntax word law")
            rows.append(dict(n=n, length=length, alphabet_cardinality=len(alphabet),
                             word_cardinality=cardinality, exhaustive_words_checked=count,
                             word_atom_mass=str(native.word_mass(n, length)),
                             all_columns_exact=True, native_adjoint_and_bill=True))
            if n == 1 and length == 2:
                need(len(set(distribution.values())) > 1, "word multiplicities must not be erased")
                images = [dict(matrix_sha256=k, word_multiplicity=v,
                               actual_image_mass=str(Fraction(v, cardinality)))
                          for k, v in sorted(distribution.items())]
        for wire in range(n):
            t = Gate("t", (wire,)); s = Gate("s", (wire,))
            need(checked_matrix(n, (t, t)) == checked_matrix(n, (s,)), "actual placed T squared=S")
            need(checked_matrix(n, (t,) * 7) == exact.dag(checked_matrix(n, (t,))),
                 "actual placed inverse T=T^7")
    return rows, images


class CountingRandom:
    def __init__(self, seed):
        self.seed, self.calls, self.rng = seed, [], Random(seed)

    def randrange(self, stop):
        self.calls.append(stop)
        return self.rng.randrange(stop)


def history_fixtures():
    histories, samplers = [], []
    for n in (1, 2, 3):
        order = (2, 0, 1) if n == 3 else tuple(range(n))
        spec = native.NativeSourceSpec(n, tuple(range(n + 1)), order)
        rng = CountingRandom(20261101 + n)
        history = native.sample_history(spec, rng)
        expected_stops = [native.alphabet_cardinality(n - t)
                          for t in range(n) for _ in range(spec.lengths_by_hole[n - t])]
        need(rng.calls == expected_stops, "literal iid randrange calls on each actual active hole")
        histories.append((f"sampled_n{n}", history))
        samplers.append((rng, tuple(rng.calls)))
    forced = [
        native.NativeHistory(native.NativeSourceSpec(1, (0, 3)),
                             ((Gate("h", (0,)), Gate("t", (0,)), Gate("s", (0,))),)),
        native.NativeHistory(native.NativeSourceSpec(2, (0, 1, 3)),
                             ((Gate("h", (0,)), Gate("t", (0,)), Gate("cx", (0, 1))),
                              (Gate("t", (1,)),))),
        native.NativeHistory(native.NativeSourceSpec(3, (0, 1, 2, 4)),
                             ((Gate("h", (0,)), Gate("t", (0,)), Gate("cx", (0, 2)), Gate("s", (1,))),
                              (Gate("h", (1,)), Gate("t", (1,))), (Gate("t", (2,)),))),
    ]
    histories += [(f"literal_n{h.spec.n}", h) for h in forced]
    return histories, samplers


def retained_prefix_checks(histories, samplers):
    rows, noncommuting = [], False
    for name, history in histories:
        n, spec = history.spec.n, history.spec
        need(len(history.steps) == n, "one retained legal block per emission")
        need(spec.atom_mass == Fraction(1, spec.cardinality), "exact history atom mass")
        product_mass = Fraction(1)
        for step, word in enumerate(history.words):
            product_mass *= native.word_mass(n - step, len(word))
        need(spec.atom_mass == product_mass, "actual independent hole-word mass factorization")
        initial = checked_matrix(n, history.words[0])
        prefixes = []
        for clock in range(n + 1):
            word = history.prefix_word(clock)
            u = checked_matrix(n, word)
            need(decode(history.prefix_matrix(clock)) == u, "retained prefix matrix accessor")
            need(history.radiation(clock) == spec.emission_order[:clock], "actual emission order")
            inv = native.native_inverse(word)
            inverse = checked_matrix(n, inv)
            need(len(inv) <= 7 * len(word) and inverse == exact.dag(u), "prefix native inverse")
            if clock:
                tail = checked_matrix(n, history.tail_prefix_word(clock))
                need(u == exact.mm(tail, initial), "actual positive prefix=T_tail*initial word")
                noncommuting |= exact.mm(initial, tail) != u
            else:
                need(u == exact.eye(1 << n), "clock zero is before the initial word")
            prefixes.append(dict(clock=clock, radiation=list(history.radiation(clock)),
                                 native_gates=len(word), inverse_native_gates=len(inv),
                                 full_matrix=exact.enc(u), matrix_sha256=matrix_hash(u)))
        rows.append(dict(id=name, n=n, lengths_by_hole=list(spec.lengths_by_hole),
                         emission_order=list(spec.emission_order), words=[tokens(w) for w in history.words],
                         history_cardinality=spec.cardinality, history_atom_mass=str(spec.atom_mass),
                         prefixes=prefixes))
    need(noncommuting, "fixed-tail factor order must be checked on noncommuting matrices")
    for rng, calls in samplers:
        need(tuple(rng.calls) == calls, "clock/readout access must not resample gates")
    return rows


def pair_observables(n, unitary, access):
    rho0 = exact.partial(exact.pure(exact.col(unitary, 0)), n, access)
    rho1 = exact.partial(exact.pure(exact.col(unitary, 1 << (n - 1))), n, access)
    delta = subtract(rho0, rho1)
    return exact.tr(exact.mm(rho0, rho1)), exact.tr(exact.mm(delta, delta))


def properness_checks(histories):
    rows, translated = [], []
    for n in (1, 2, 3):
        for size in range(n + 1):
            for access in combinations(range(n), size):
                row = dict(n=n, access=list(access))
                if size < n:
                    hidden = next(q for q in range(n) if q not in access)
                    witness = native.swap_word(0, hidden)
                    overlap, _ = pair_observables(n, checked_matrix(n, witness), access)
                    need(overlap == exact.O, "operational quartic has an actual positive native SWAP witness")
                    row["operational_witness"] = dict(word=tokens(witness), overlap=exact.es(overlap))
                if size:
                    visible = access[0]
                    witness = native.swap_word(0, visible)
                    _, collision = pair_observables(n, checked_matrix(n, witness), access)
                    need(collision == exact.q(2), "descriptive quartic has an actual positive native SWAP witness")
                    row["descriptive_witness"] = dict(word=tokens(witness), collision=exact.es(collision))
                rows.append(row)
    for name, history in histories:
        if not name.startswith("literal_") or history.spec.n == 1:
            continue
        n = history.spec.n
        for clock in range(1, n + 1):
            tail_word = history.tail_prefix_word(clock)
            tail = checked_matrix(n, tail_word)
            for role, target, access in (("operational", n - 1, (0,)),
                                         ("descriptive", 0, (0,))):
                witness = native.swap_word(0, target)
                # Chronology W ++ inverseTail realizes T_tail^dagger W.
                pullback = witness + native.native_inverse(tail_word)
                actual = exact.mm(tail, checked_matrix(n, pullback))
                need(actual == checked_matrix(n, witness), "native fixed-suffix witness pullback")
                overlap, collision = pair_observables(n, actual, access)
                need((overlap == exact.O) if role == "operational" else (collision == exact.q(2)),
                     "translated quartic properness at the SAME retained tail")
                translated.append(dict(history=name, clock=clock, role=role,
                                       access=list(access), initial_witness_word=tokens(pullback),
                                       overlap=exact.es(overlap), collision=exact.es(collision)))
    return rows, translated


def independent_preparation(history, clock, m, k, diary, formation, quantum, purified):
    n = history.spec.n
    ref_count = m if quantum else 0
    total = n + ref_count + (k if purified else 0)
    word = []
    for q in range(m):
        if quantum:
            word += [["h", q], ["cx", q, n + q]]
        elif (diary >> q) & 1:
            word.append(["x", q])
    for j in range(k):
        wire = m + j
        if purified:
            word += [["h", wire], ["cx", wire, n + ref_count + j]]
        elif (formation >> j) & 1:
            word.append(["x", wire])
    word += tokens(history.prefix_word(clock))
    return total, exact.col(exact.propagate(total, word), 0)


def prepared(history, clock, *, quantum=False, purified=False, diary=0, formation=0):
    state = native.prepare_state(history, clock, m=1, k=1, diary=diary, formation=formation,
                                 quantum_diary=quantum, purify_formation=purified)
    total, ket = independent_preparation(history, clock, 1, 1, diary, formation, quantum, purified)
    need(state.total == total and decode(state.ket) == ket, "actual original preparation and native prefix")
    need(state.reference == ((history.spec.n,) if quantum else ()), "Ref retained separately")
    need(state.formation_environment == ((history.spec.n + int(quantum),) if purified else ()),
         "E_F retained separately")
    rho = exact.pure(ket)
    need(decode(state.physical_density()) == exact.partial(rho, total, tuple(range(history.spec.n))),
         "actual physical marginal")
    return state, ket, rho


def formation_reference_checks(histories):
    rows = []
    for name, history in histories:
        if not name.startswith("literal_") or history.spec.n < 2:
            continue
        for quantum in (False, True):
            for diary in ((0,) if quantum else (0, 1)):
                for clock in (0, history.spec.n):
                    conditioned = [prepared(history, clock, quantum=quantum, diary=diary, formation=f)
                                   for f in (0, 1)]
                    purified, ket, rho = prepared(history, clock, quantum=quantum,
                                                  purified=True, diary=diary)
                    physical = decode(purified.physical_density())
                    average = exact.ms(exact.ma(*(decode(s.physical_density()) for s, _, _ in conditioned)),
                                       Fraction(1, 2))
                    need(physical == average, "E_F trace equals the actual uniform formation catalogue mixture")
                    expected_conditioned = exact.q(Fraction(1, 2 if quantum else 1))
                    expected_mixture = exact.q(Fraction(1, 4 if quantum else 2))
                    need(all(purity(decode(s.physical_density())) == expected_conditioned
                             for s, _, _ in conditioned), "conditioned physical purity is 1/r")
                    need(purity(physical) == expected_mixture, "formation mixture is not a conditioned entropy input")
                    inv = native.native_inverse(history.prefix_word(clock))
                    recovered = exact.mm(exact.propagate(purified.total, tokens(inv)), ket)
                    _, initial, _ = prepared(history, 0, quantum=quantum, purified=True, diary=diary)
                    need(recovered == initial, "full native inverse restores Ref and E_F with the physical source")
                    need(decode(purified.coherent_defect(purified.physical)) ==
                         exact.zeros(1 << (len(purified.reference) + len(purified.formation_environment))),
                         "full-access coherent environment still retains E_F")
                    rows.append(dict(history=name, clock=clock, quantum_diary=quantum, diary=diary,
                                     reference=list(purified.reference), E_F=list(purified.formation_environment),
                                     conditioned_purity=exact.es(expected_conditioned),
                                     formation_averaged_purity=exact.es(expected_mixture),
                                     inverse_restores_full_reference_and_E_F=True))
    # Explicit false-positive control: omitting E_F hides quantum leakage.
    history = native.NativeHistory(native.NativeSourceSpec(2, (0, 0, 1)),
                                   ((Gate("cx", (1, 0)),), ()))
    state, _, rho = prepared(history, 1, quantum=True, purified=True)
    correct = decode(state.coherent_defect((0,)))
    joint_without = exact.partial(rho, state.total, state.reference + (1,))
    product_without = kron(exact.partial(rho, state.total, state.reference),
                           exact.partial(rho, state.total, (1,)))
    need(correct != exact.zeros(len(correct)), "correct coherent complement detects E_F-correlated leakage")
    need(joint_without == product_without, "dropping E_F must produce the declared false positive")
    classical = [prepared(history, 1, diary=d, formation=f)[0]
                 for d in (0, 1) for f in (0, 1)]
    averaged = [exact.ms(exact.ma(decode(classical[2*d].density((0,))),
                                 decode(classical[2*d+1].density((0,)))), Fraction(1, 2)) for d in (0, 1)]
    need(averaged[0] == averaged[1], "uniform unknown formation removes classical distinguishability")
    overlap = exact.tr(exact.mm(averaged[0], averaged[1]))
    need(overlap == exact.q(Fraction(1, 2)), "actual averaged-class overlap")
    control = dict(word=tokens(history.words[0]), access=[0], reference=list(state.reference),
                   correct_environment=list(state.coherent_environment((0,))),
                   dropping_E_F_falsely_decouples=True, correct_E_F_defect_nonzero=True,
                   correct_defect_hs_square=exact.es(exact.tr(exact.mm(exact.dag(correct), correct))),
                   classical_uniform_formation_overlap=exact.es(overlap))
    return rows, control


def rejection_checks():
    tests = []
    def reject(name, factory):
        try:
            factory()
        except (ValueError, TypeError):
            tests.append(name)
        else:
            raise ValueError("invalid source accepted: " + name)
    reject("boolean_word_length", lambda: native.NativeSourceSpec(1, (0, True)))
    reject("nonempty_terminal_hole_word", lambda: native.NativeSourceSpec(1, (1, 1)))
    reject("duplicate_emission", lambda: native.NativeSourceSpec(2, (0, 0, 0), (0, 0)))
    reject("extra_inverse_letter_in_sampled_alphabet", lambda: native.validate_word((Gate("tdg", (0,)),), (0,)))
    reject("cx_identical_endpoints", lambda: native.validate_word((Gate("cx", (0, 0)),), (0,)))
    reject("suffix_touches_emitted_wire", lambda: native.NativeHistory(
        native.NativeSourceSpec(2, (0, 1, 0)), ((), (Gate("t", (0,)),))))
    history = native.NativeHistory(native.NativeSourceSpec(1, (0, 0)), ((),))
    try:
        history.words = ((Gate("t", (0,)),),)
    except FrozenInstanceError:
        tests.append("retained_history_is_immutable")
    else:
        raise ValueError("history unexpectedly mutable")
    return tests


def run_checks():
    words, images = alphabet_and_word_checks()
    histories, samplers = history_fixtures()
    prefixes = retained_prefix_checks(histories, samplers)
    properness, translated = properness_checks(histories)
    preparations, ef_control = formation_reference_checks(histories)
    return dict(schema=SCHEMA, status="PASS", basis_order=native.BASIS_ORDER,
                arithmetic=dict(producer="existing P51 statuses exact SymPy Q(sqrt(2),i)",
                                checker="existing P51 Fraction-tuple Q(sqrt(2),i)",
                                new_scalar_engine=False, floating_point_zero_certificates=False,
                                old_model_or_control_fixture_rerun=False),
                sources={name: sha(ROOT / name) for name in SOURCE_FILES},
                paired_Lean_sources={name: sha(ROOT / name) for name in LEAN_SOURCE_FILES},
                exhaustive_native_words=words, actual_nonuniform_matrix_image_control=images,
                retained_histories=prefixes, native_swap_properness=properness,
                retained_suffix_properness=translated, original_preparation_checks=preparations,
                E_F_omission_false_positive_control=ef_control, rejection_checks=rejection_checks(),
                seeded_realizations=[dict(seed=r.seed, randrange_stops=r.calls) for r, _ in samplers],
                scope=dict(physical_sizes=[1, 2, 3], exhaustive_word_lengths={"1": [0, 1, 2],
                           "2": [0, 1], "3": [0, 1]}, sampled_history_max_block_length=3,
                           literal_history_max_block_length=4, exact_full_matrix_checks=True,
                           ideal_iid_syntax_law_declared=True, seeded_PRNG_is_not_iid_proof=True,
                           one_suffix_retained_across_all_clocks=True,
                           properness_witness_not_required_to_have_sampled_word_length=True,
                           paired_source_bindings_are_not_a_new_kernel_receipt=True,
                           Haar_sampling=False, uniform_matrix_image_sampling=False,
                           Clifford_only_LegalSchedule_claim=False, asymptotic_or_design_claim=False,
                           finite_sample_is_not_a_limit_proof=True, Lean_execution=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the new exact tiny-check certificate")
    parser.add_argument("--check", type=Path, help="recompute and compare an existing tiny-check certificate")
    args = parser.parse_args()
    report = run_checks()
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.check is not None:
        need(args.check.read_text() == text, "certificate does not match this exact recomputation/source binding")
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
