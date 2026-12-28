#!/usr/bin/env python3
"""New finite original-catalogue hiddenness control; exact arithmetic only.

This checker executes only the new controlled-H/copy and matched identity
histories. Accepted primary Clifford evidence is carried by byte hashes without
importing or rerunning its producers, checks or fixtures. No finite control is
interpreted as failure of a random-ensemble shrinking-window assertion.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from six_birds_bh import native_hiddenness as hidden
from six_birds_bh import native_source as native
from six_birds_bh import native_grid as grid
from six_birds_bh.circuits import Gate
import check_status_core as exact

SCHEMA = "native-original-nearest-grid-hiddenness-tiny-v1"
SOURCES = (
    "src/six_birds_bh/native_hiddenness.py", "scripts/check_native_hiddenness.py",
    "src/six_birds_bh/native_source.py", "src/six_birds_bh/native_grid.py",
    "src/six_birds_bh/circuits.py", "src/six_birds_bh/statuses.py",
    "src/six_birds_bh/information.py", "scripts/check_status_core.py",
)
CARRIED_PRIMARY = (
    "certificates/primary_clifford_v1/models.json",
    "certificates/primary_clifford_v1/manifest.json",
)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def decode(matrix):
    return [[tuple(Fraction(v) for v in entry) for entry in row]
            for row in native.encode_matrix(matrix)]


def tokens(word):
    return [[g.name, *g.wires] for g in word]


def literal_controlled_h():
    """F=wire1 controls an exact H on D=wire0, with Z=wire2 untouched."""
    matrix = exact.zeros(8)
    for column in range(8):
        diary, formation, blank = ((column >> 2) & 1, (column >> 1) & 1, column & 1)
        if formation == 0:
            matrix[column][column] = exact.O
        else:
            for output in (0, 1):
                row = (output << 2) | (formation << 1) | blank
                matrix[row][column] = exact.H[output][diary]
    return matrix


def matrix_checks(positive, zero):
    ch_word = hidden.controlled_h_word(1, 0)
    need(len(ch_word) == 23 and len(positive.words[0]) == 24, "native inverse gate bill")
    need(positive.spec == zero.spec, "the new pair has the same finite source-depth declaration")
    need(all(g.name in ("h", "s", "t", "cx") for g in ch_word), "literal native-only CH alphabet")
    v_word = [["s", 0]] * 3 + [["h", 0], ["t", 0], ["h", 0], ["s", 0]]
    vd_word = [["s", 0]] * 3 + [["h", 0]] + [["t", 0]] * 7 + [["h", 0], ["s", 0]]
    v, vd = exact.propagate(1, v_word), exact.propagate(1, vd_word)
    need(vd == exact.dag(v), "native V-adjoint chronology and phases")
    need(exact.mm(exact.mm(v, exact.ZZ), vd) == exact.H, "literal V Z V†=H")
    controlled = exact.propagate(3, tokens(ch_word))
    literal = literal_controlled_h()
    need(controlled == literal == decode(native.word_matrix(3, ch_word)),
         "all 64 exact controlled-H entries and unused-column phases")
    copy = exact.propagate(3, [["cx", 0, 2]])
    full = exact.mm(copy, literal)
    need(exact.propagate(3, tokens(positive.words[0])) == full ==
         decode(native.word_matrix(3, positive.words[0])), "actual CH then D→Z copy chronology")
    need(exact.mm(exact.dag(full), full) == exact.mm(full, exact.dag(full)) == exact.eye(8),
         "both exact physical unitary identities")
    need(exact.propagate(3, tokens(zero.words[0])) == exact.eye(8) ==
         decode(native.word_matrix(3, zero.words[0])), "new matched 24-letter identity control")
    # A Clifford unitary conjugates every Pauli to a phase times a Pauli, which
    # has one nonzero entry per row. This exact conjugate has two in every row.
    formation_x = exact.propagate(3, [["x", 1]])
    image = exact.mm(exact.mm(full, formation_x), exact.dag(full))
    counts = [sum(entry != exact.Z for entry in row) for row in image]
    need(counts == [2] * 8, "literal unitary is a non-Clifford control")
    for diary in (0, 1):
        for formation in (0, 1):
            column = 4*diary + 2*formation
            ket = exact.col(full, column)
            expected = exact.zeros(8, 1)
            if formation == 0:
                expected[4*diary + diary][0] = exact.O
            else:
                expected[2][0] = exact.H[0][diary]
                expected[7][0] = exact.H[1][diary]
            need(ket == expected, "literal original catalogue state after CH and copy")
            original = native.prepare_state(positive, 1, m=1, k=1, diary=diary, formation=formation)
            need(decode(original.ket) == ket, "existing original conditioned-preparation API return")
    return full, dict(native_CH_word=tokens(ch_word), native_gate_count=len(ch_word),
                      V=exact.enc(v), V_adjoint=exact.enc(vd), controlled_H_matrix=exact.enc(controlled),
                      full_CH_copy_matrix=exact.enc(full),
                      non_Clifford_Pauli_conjugate=exact.enc(image),
                      nonzero_entries_per_conjugate_row=counts)


def expected_trajectory(formation, j, positive):
    return [0, formation*j, formation*j, 0] if positive else [0, 0, 0, 0]


def check_family(family, history, full, j, positive):
    need(family["n"] == 3 and family["m"] == family["k"] == family["blank_width"] == 1,
         "original D/F/Z register sizes")
    need(family["j"] == j and family["emission_order"] == [0, 1, 2], "literal nearest-up grid and retained emissions")
    need(family["retained_words"] == [tokens(word) for word in history.words],
         "the same literal native history supplies every catalogue atom and clock")
    atoms = family["atoms"]
    need([(a["diary"], a["formation"]) for a in atoms] == [(d, f) for d in (0, 1) for f in (0, 1)],
         "full original uniform diary/formation catalogue")
    need(family["catalogue_size"] == 4 and all(Fraction(a["weight"]) == Fraction(1, 4) for a in atoms),
         "strictly positive uniform catalogue weights")
    for a in atoms:
        d, f = a["diary"], a["formation"]
        input_index = 4*d + 2*f
        for clock, record in enumerate(a["trajectory"]):
            u = exact.eye(8) if clock == 0 else full
            ket = exact.col(u, input_index)
            rho = exact.partial(exact.pure(ket), 3, tuple(range(clock)))
            purity = exact.tr(exact.mm(rho, rho))
            expected_purity = exact.q(Fraction(1, 2)) if positive and f == 1 and clock in (1, 2) else exact.O
            need(purity == expected_purity, "actual per-member physical marginal purity")
            need(record["density"] == exact.enc(rho) and record["purity"] == exact.es(purity),
                 "all actual reduced-state entries, before averaging formation")
            index = expected_trajectory(f, j, positive)[clock]
            need(record["clock"] == clock and record["radiation"] == list(range(clock)), "retained physical clock")
            need(record["grid_index"] == index and Fraction(record["grid_value"]) == Fraction(index, j),
                 "actual nearest-up entropy observation")
            need(grid.verify_half_open_bin(purity, 3, j, index), "exact nearest-up observation bin")
    clocks = family["two_time_rows"]
    need(len(clocks) == 4, "all original clocks including absorbing terminal")
    for clock, record in enumerate(clocks):
        next_clock = min(clock + 1, 3)
        need(record["clock"] == clock and record["successor_clock"] == next_clock, "absorbing successor clock")
        need(len(record["rows"]) == 3*j+1, "entire original finite current alphabet including zero-support rows")
        total_mass = Fraction(0)
        for index, row in enumerate(record["rows"]):
            members = [r for r, a in enumerate(atoms)
                       if expected_trajectory(a["formation"], j, positive)[clock] == index]
            mass = Fraction(len(members), 4)
            total_mass += Fraction(row["weight"])
            need(row["current"] == [clock, index] and row["successor_clock"] == next_clock and
                 row["catalogue_atoms"] == members and
                 Fraction(row["weight"]) == mass and row["supported"] == bool(mass), "actual current-fibre mass")
            if not mass:
                need(row["status"] == "unsupported" and not row["successor_law"] and
                     row["conditional_entropy_nats"] is None and row["conditional_entropy_bits_exact"] is None and
                     row["split_pair"] is None, "unsupported rows carry no conditional-entropy claim")
                continue
            counts = Counter(expected_trajectory(atoms[a]["formation"], j, positive)[next_clock] for a in members)
            expected_law = [dict(observation=[next_clock, future], probability=str(Fraction(count, len(members))))
                            for future, count in sorted(counts.items())]
            need(row["successor_law"] == expected_law, "exact conditional successor law from positive catalogue weights")
            split = len(counts) > 1
            need(row["status"] == ("positive" if split else "zero"), "intrinsic hiddenness by exact fibre-row split")
            if split:
                pair = row["split_pair"]
                left, right = pair["left"], pair["right"]
                need(left["current"] == right["current"] == [clock, index] and
                     left["successor"] != right["successor"] and
                     Fraction(left["source_weight"]) > 0 and Fraction(right["source_weight"]) > 0,
                     "positive-weight same-current different-successor witness")
                need(left["diary"] == right["diary"] and left["formation"] != right["formation"],
                     "the witness isolates the hidden original formation bit")
                need(row["conditional_entropy_nats"] == dict(infinite=False, log_prime_coefficients={"2": "1"})
                     and row["conditional_entropy_bits_exact"] == "1", "exact supported half/half row has entropy one bit")
            else:
                need(row["split_pair"] is None and row["conditional_entropy_nats"] ==
                     dict(infinite=False, log_prime_coefficients={}) and row["conditional_entropy_bits_exact"] == "0",
                     "single-supported-successor row has exactly zero conditional entropy")
        need(total_mass == 1, "normalized full original catalogue law at each clock")
        expected_bits = "1" if positive and clock == 0 else "0"
        expected_log = {"2": "1"} if expected_bits == "1" else {}
        need(record["intrinsic_deficit_bits_exact"] == expected_bits and record["intrinsic_deficit_nats"] ==
             dict(infinite=False, log_prime_coefficients=expected_log), "exact per-clock intrinsic deficit")
        decomposition = record["exact_KL_decomposition"]
        need(decomposition["intrinsic_deficit"] == record["intrinsic_deficit_nats"] and
             decomposition["predictive_loss"] == record["intrinsic_deficit_nats"] and
             decomposition["misspecification"] == dict(infinite=False, log_prime_coefficients={}),
             "actual conditional kernel has zero misspecification and the earned intrinsic KL")
        need(record["intrinsic_status"] == ("positive" if expected_bits == "1" else "zero"),
             "exact zero versus positive source classification")
    need(clocks[-1]["successor_clock"] == 3 and clocks[-1]["rows"][0]["successor_law"] ==
         [dict(observation=[3, 0], probability="1")], "literal absorbing terminal row")


def rejection_checks():
    out = []
    for name, call in (
        ("same_control_and_target", lambda: hidden.controlled_h_word(0, 0)),
        ("zero_grid_precision", lambda: hidden.classical_catalogue_rows(hidden.controlled_h_copy_history(), m=1, k=1, j=0)),
        ("overlapping_register_sizes", lambda: hidden.classical_catalogue_rows(hidden.controlled_h_copy_history(), m=2, k=2, j=1)),
        ("boolean_catalogue_width", lambda: hidden.classical_catalogue_rows(hidden.controlled_h_copy_history(), m=True, k=1, j=1)),
    ):
        try:
            call()
        except ValueError:
            out.append(name)
        else:
            raise ValueError("invalid new hiddenness source accepted: " + name)
    return out


def run_checks():
    positive, zero = hidden.controlled_h_copy_history(), hidden.matched_identity_history()
    full, matrices = matrix_checks(positive, zero)
    families = []
    for j in (1, 2, 3, 4):
        positive_rows = hidden.classical_catalogue_rows(positive, m=1, k=1, j=j)
        zero_rows = hidden.classical_catalogue_rows(zero, m=1, k=1, j=j)
        check_family(positive_rows, positive, full, j, True)
        check_family(zero_rows, zero, exact.eye(8), j, False)
        families.append(dict(j=j, positive=positive_rows, matched_zero=zero_rows))
    return dict(schema=SCHEMA, status="PASS", sources={name: sha(ROOT/name) for name in SOURCES},
                carried_primary_Clifford_evidence=dict(source_sha256={name: sha(ROOT/name) for name in CARRIED_PRIMARY},
                                                       reused_without_execution=True, old_fixtures_rerun=False),
                exact_native_compilation=matrices, original_uniform_catalogue_families=families,
                rejected_inputs=rejection_checks(),
                scope=dict(n=3, diary_wires=[0], formation_wires=[1], blank_wires=[2],
                           catalogue="all classical diary and conditioned formation basis labels, weight1/4",
                           precision_values=[1, 2, 3, 4], observation="(clock, nearest-up entropy gridbin)",
                           positive_control="literal controlled-H(F→D), CX(D→Z), then emissions D,F,Z",
                           zero_control="new 24-native-letter identity, same source-depth declaration",
                           one_retained_history_per_control=True, absorbing_terminal=True,
                           supported_initial_row_probabilities=["1/2", "1/2"], intrinsic_CD0_bits="1",
                           no_formation_density_average_before_entropy=True, exact_zero_support_handling=True,
                           arithmetic="existing exact P51 Fraction Q(sqrt(2),i), accepted native_grid, formal prime logs",
                           float_zero_or_entropy_test=False, floor_substitute=False, boundary_margin_claim=False,
                           old_model_or_control_fixture_rerun=False, sampled_or_asymptotic_claim=False,
                           random_ensemble_vanishing_failure_refuted=False, new_kernel_interpretation_claim=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    text = json.dumps(run_checks(), sort_keys=True, indent=2) + "\n"
    if args.check is not None:
        need(args.check.read_text() == text, "new hiddenness certificate/source bindings differ from recomputation")
    if args.output is None:
        print(text, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)


if __name__ == "__main__":
    main()
