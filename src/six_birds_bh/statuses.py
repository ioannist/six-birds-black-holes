#!/usr/bin/env python3
"""Exact finite P51 status fixtures; producer arithmetic uses Sympy only.

API: produce() returns a JSON-ready object. CLI: python3 P51_STATUS_MODELS.py
[--output PATH]. Matrices use [a,b,c,d] rational coefficients for
 a + b*sqrt(2) + i*(c+d*sqrt(2)); no floating approximation is a certificate.

The current access is one radiation qubit. Classical codes are the union of
all finite native caps/depths, with free functions of the retained history.
Budgets count actual fresh-zero ancillary width and actual instruction count
(gate layers PLUS measurement rounds). Source preparation is outside that
fixed-cut decoder bill. Universal exclusions are linked to checked structural
Lean returns; finite checks here are not an extrapolated all-code search.
The NoCode source is an explicit secondary Clifford+T extension. Exact
classical readout is separate from approximate readout and coherent fidelity.
"""
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json
import sympy as S

ROOT = Path(__file__).resolve().parents[2]
Q = S.Rational
SQRT2 = S.sqrt(2)
I = S.I
H = S.Matrix([[1, 1], [1, -1]]) / SQRT2
PHASE = S.diag(1, I)
T = S.diag(1, (1 + I) / SQRT2)
GATES = {"h": H, "s": PHASE, "sdg": PHASE.conjugate().T,
         "x": S.Matrix([[0, 1], [1, 0]]), "z": S.diag(1, -1),
         "t": T, "tdg": T.conjugate().T}
STATUSES = ("noSemantic", "noCode", "overBudget", "accessible")
PROOF_LEAVES = ("STATUS_CORE", "NONORTHOGONAL", "READOUT", "SOURCE",
                "SOURCE_NATIVE", "SOURCE_WORD", "NATIVE_LANGUAGE",
                "HIDDEN_SOURCE", "HADAMARD_SOURCE", "ORIGINAL_HIDDEN",
                "STATUS_ASSEMBLY")
SWAP_WORD = [("cx", 0, 1), ("cx", 1, 0), ("cx", 0, 1)]
V_WORD = [("sdg", 0), ("h", 0), ("t", 0), ("h", 0), ("s", 0)]
VDAG_WORD = [("sdg", 0), ("h", 0), ("tdg", 0), ("h", 0), ("s", 0)]
CZ_WORD = [("h", 0), ("cx", 1, 0), ("h", 0)]
OVERLAP_WORD = SWAP_WORD + VDAG_WORD + CZ_WORD + V_WORD


def simple(m):
    return m.applyfunc(S.simplify)


def scalar(x):
    """Canonical exact Q(sqrt(2),i) entry; reject values outside the field."""
    x = S.expand_complex(S.simplify(x))
    re = S.expand(S.re(x))
    im = S.expand(S.im(x))
    b, d = re.coeff(SQRT2), im.coeff(SQRT2)
    a, c = S.simplify(re - b * SQRT2), S.simplify(im - d * SQRT2)
    assert all(v.is_Rational for v in (a, b, c, d))
    assert S.simplify(x - (a + b * SQRT2 + I * (c + d * SQRT2))) == 0
    return [str(v) for v in (a, b, c, d)]


def matrix(m):
    return [[scalar(m[i, j]) for j in range(m.cols)] for i in range(m.rows)]


def rational(x):
    x = S.simplify(x)
    assert x.is_Rational
    return str(x)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def bits(value, n):
    return [(value >> (n - 1 - q)) & 1 for q in range(n)]


def index(word):
    value = 0
    for bit in word:
        value = 2 * value + bit
    return value


def gate_matrix(n, token):
    if token[0] == "cx":
        _, control, target = token
        assert 0 <= control < n and 0 <= target < n and control != target
        out = S.zeros(1 << n)
        for col in range(1 << n):
            word = bits(col, n)
            word[target] ^= word[control]
            out[index(word), col] = 1
        return out
    name, wire = token
    assert name in GATES and 0 <= wire < n
    out = S.Matrix([[1]])
    for q in range(n):
        out = S.kronecker_product(out, GATES[name] if q == wire else S.eye(2))
    return out


def word_matrix(n, word):
    out = S.eye(1 << n)
    for token in word:
        out = simple(gate_matrix(n, token) * out)
    return out


def inverse_word(word):
    inverse = {"h": "h", "s": "sdg", "sdg": "s", "t": "tdg", "tdg": "t",
               "x": "x", "z": "z"}
    return [tuple(token) if token[0] == "cx" else (inverse[token[0]], token[1])
            for token in reversed(word)]


def pure(ket):
    assert simple(ket.conjugate().T * ket) == S.ones(1)
    return simple(ket * ket.conjugate().T)


def reduce_to(rho, n, selected):
    selected = tuple(selected)
    complement = tuple(q for q in range(n) if q not in selected)
    assert len(set(selected)) == len(selected) and all(0 <= q < n for q in selected)
    def full(kept, lost):
        word = [0] * n
        for q, bit in zip(selected, bits(kept, len(selected))):
            word[q] = bit
        for q, bit in zip(complement, bits(lost, len(complement))):
            word[q] = bit
        return index(word)
    return simple(S.Matrix(1 << len(selected), 1 << len(selected), lambda a, b:
        sum(rho[full(a, c), full(b, c)] for c in range(1 << len(complement)))))


def channel(ops, p):
    return simple(sum((op * p * op.conjugate().T for op in ops), S.zeros(ops[0].rows)))


def gram(ops):
    return simple(sum((op.conjugate().T * op for op in ops), S.zeros(ops[0].cols)))


def trace_probability(m):
    value = S.simplify(S.trace(m))
    assert S.im(value) == 0
    return value


def fibers(rows):
    blocks = []
    for d, row in enumerate(rows):
        for block in blocks:
            if row == rows[block[0]]:
                block.append(d)
                break
        else:
            blocks.append([d])
    return blocks


def build_source(source_id, n, word, primary, formal_source):
    u = word_matrix(n, word)
    assert simple(u.conjugate().T * u) == S.eye(1 << n)
    rows, densities = [], []
    for d in (0, 1):
        input_index = d << (n - 1)
        ket = S.eye(1 << n)[:, input_index]
        evolved = simple(u * ket)
        full = pure(evolved)
        current = reduce_to(full, n, [0])
        complement = reduce_to(full, n, range(1, n))
        densities.append(current)
        rows.append({"original_diary": d, "input_basis_index": input_index,
                     "input_ket": matrix(ket), "input_density": matrix(pure(ket)),
                     "evolved_ket": matrix(evolved), "evolved_density": matrix(full),
                     "current_radiation_density": matrix(current),
                     "inaccessible_complement_density": matrix(complement)})
    blocks = fibers(densities)
    semantic = all(len(block) == 1 for block in blocks)
    reached_factor = ([{"density": matrix(densities[block[0]]),
                        "original_target": block[0]} for block in blocks] if semantic else None)
    product_current = simple(densities[0] * densities[1])
    full_product = simple(pure(u[:, 0]) * pure(u[:, 1 << (n - 1)]))
    assert full_product == S.zeros(1 << n)
    return ({"id": source_id, "qubits": n,
             "basis_order": "big endian, wire0=A diary; wire1=B fixed0 when present",
             "original_diary_wire": 0, "formation_qubits": 0,
             "fixed_zero_wires": list(range(1, n)), "emission_order": list(range(n)),
             "current_cut": 1, "current_radiation_wires": [0],
             "current_hole_wires": list(range(1, n)),
             "primary_Clifford_LegalSchedule": primary,
             "formal_original_source": formal_source,
             "word": [list(t) for t in word],
             "source_bill": {"serial_primitives": len(word),
                             "T_or_Tdg": sum(t[0] in ("t", "tdg") for t in word),
                             "CX": sum(t[0] == "cx" for t in word)},
             "unitary": matrix(u), "unitary_gram": matrix(simple(u.conjugate().T * u)),
             "all_phase_fixed_columns": [matrix(u[:, j]) for j in range(1 << n)],
             "original_rows": rows, "current_density_fibers": blocks,
             "semantic_factor_exists": semantic,
             "reached_density_factor": reached_factor,
             "semantic_split_pair": None if semantic else [0, 1],
             "current_pair_product": matrix(product_current),
             "current_trace_overlap": rational(S.trace(product_current)),
             "global_pair_product": matrix(full_product)}, densities, u)


def x_decoder(h_rows):
    effects = [simple(H * S.diag(1 - b, b) * H.conjugate().T) for b in (0, 1)]
    assert all(simple(p * p) == p and simple(p.conjugate().T * p) == p for p in effects)
    assert sum(effects, S.zeros(2)) == S.eye(2)
    # Actual realizedProgram: zero fresh qubits, one X round, then output=empty.
    # Trace-Kraus index o is hidden; b is the visible full one-round history.
    instrument = [(b, o, effects[b][o, :]) for b, o in product(range(2), repeat=2)]
    assert gram([op for _, _, op in instrument]) == S.eye(2)
    # Exact private-index chart of recorded.comp(measurePrepare basis handler):
    # (b,o) for recorded; (r,c) for projective measure/prepare of the record.
    recorded = {(b, o): S.eye(2)[:, b] * op for b, o, op in instrument}
    readout = []
    for b, o, r, c in product(range(2), repeat=4):
        prepare = S.zeros(2)
        if c == r:
            prepare[r, r] = 1
        op = simple(prepare * recorded[b, o])
        readout.append({"label": [b, o, r, c], "operator": matrix(op)})
    readout_ops = [simple((S.eye(2)[:, r] * S.eye(2)[r, :]) * recorded[b, o])
                   if c == r else S.zeros(2)
                   for b, o, r, c in product(range(2), repeat=4)]
    assert gram(readout_ops) == S.eye(2)
    responses = []
    for d, rho in enumerate(h_rows):
        branches = [simple(p * rho * p.conjugate().T) for p in effects]
        probabilities = [trace_probability(m) for m in branches]
        assert probabilities == [S.Integer(1 - d), S.Integer(d)]
        actual_record = S.diag(*probabilities)
        assert channel(readout_ops, rho) == actual_record
        responses.append({"original_diary": d,
                          "program_branches_before_output_trace": [matrix(m) for m in branches],
                          "visible_history_law": [rational(p) for p in probabilities],
                          "recorded_after_output_discard": matrix(actual_record),
                          "complete_readout_channel_output": matrix(channel(readout_ops, rho))})
    handlers = []
    for f in product(range(2), repeat=2):
        laws = []
        for rho in h_rows:
            law = [sum(trace_probability(effects[b] * rho * effects[b])
                       for b in (0, 1) if f[b] == value) for value in (0, 1)]
            laws.append([rational(p) for p in law])
        correct = all(laws[d] == [str(1 - d), str(d)] for d in (0, 1))
        handlers.append({"function_table": list(f), "laws_by_original_diary": laws,
                         "correct_for_all_original_diaries": correct})
    assert [r["function_table"] for r in handlers if r["correct_for_all_original_diaries"]] == [[0, 1]]
    units = []
    for i, j in product(range(2), repeat=2):
        e = S.zeros(2); e[i, j] = 1
        units.append({"input_matrix_unit": [i, j], "output": matrix(channel(readout_ops, e))})
    return {"id": "xCode", "listing_cap": 0, "listing_depth": 1,
            "actual_ancillas": 0, "word": [["measure", [[0, "x"]]]],
            "quantum_output_selected": [], "free_history_handler": [0, 1],
            "history_convention": "native (one measured qubit outcome, PUnit tail); charted by outcome0/1",
            "actual_bill": {"fresh_ancillas": 0, "instructions": 1, "gate_layers": 0,
                            "measurement_rounds": 1, "T_count": 0},
            "measurement_effects": [matrix(p) for p in effects],
            "measurement_completeness": matrix(sum(effects, S.zeros(2))),
            "realized_instrument_operators": [{"label": [b, o], "operator": matrix(op)}
                                               for b, o, op in instrument],
            "realized_instrument_gram": matrix(gram([op for _, _, op in instrument])),
            "complete_readout_operators": readout,
            "complete_readout_gram": matrix(gram(readout_ops)),
            "readout_channel_is_a_denotational_representation_not_an_extra_runtime_bill": True,
            "original_H_responses": responses,
            "all_four_single_round_free_handlers": handlers,
            "all_four_logical_matrix_unit_returns": units}


def zero_instruction_cases(source_rows):
    cases = []
    for a in range(3):
        n = a + 1
        prepare = S.zeros(1 << n, 2)
        prepare[0, 0] = 1; prepare[1 << a, 1] = 1
        assert simple(prepare.conjugate().T * prepare) == S.eye(2)
        for size in range(n + 1):
            for selected in combinations(range(n), size):
                lost = tuple(q for q in range(n) if q not in selected)
                ops = []
                for t in range(1 << len(lost)):
                    trace = S.zeros(1 << len(selected), 1 << n)
                    for col in range(1 << n):
                        word = bits(col, n)
                        if index([word[q] for q in lost]) == t:
                            trace[index([word[q] for q in selected]), col] = 1
                    ops.append(trace * prepare)
                assert gram(ops) == S.eye(2)
                outputs = []
                for source_id, rows in source_rows.items():
                    for d, rho in enumerate(rows):
                        quantum = channel(ops, rho)
                        probability = trace_probability(quantum)
                        assert probability == 1
                        handler_laws = []
                        for label in (0, 1):
                            law = [probability if b == label else 0 for b in (0, 1)]
                            handler_laws.append({"handler_value": label,
                                                 "output_law": [rational(p) for p in law],
                                                 "correct_for_this_original_diary": label == d})
                        outputs.append({"source_id": source_id, "original_diary": d,
                                        "quantum_output_density": matrix(quantum),
                                        "visible_empty_history_law": [rational(probability)],
                                        "all_two_free_unit_history_handlers": handler_laws})
                cases.append({"actual_ancillas": a, "actual_instructions": 0,
                              "output_selected": list(selected), "complement_order": list(lost),
                              "fresh_zero_preparation_isometry": matrix(prepare),
                              "output_trace_after_preparation_operators": [matrix(op) for op in ops],
                              "completeness_gram": matrix(gram(ops)), "source_returns": outputs})
    assert len(cases) == 14
    return {"finite_ancilla_widths": [0, 1, 2], "cases": cases,
            "visible_history_cardinality": 1,
            "all_free_handlers_of_this_history": [[0], [1]],
            "free_handler_may_read_quantum_output_density_description": False,
            "finite_caps_exhaust_all_unbounded_caps": False,
            "all_cap_authority": "SixBirdsBH.Research.P51NativeStatus.zero_depth_constant"}


def physical_controls(overlap_rows, overlap_u):
    rho0, rho1 = overlap_rows
    bad = S.diag(0, 2)
    bad_factor = S.diag(0, SQRT2)
    assert bad_factor.conjugate().T * bad_factor == bad
    bad_readings = [trace_probability(bad * p) for p in overlap_rows]
    assert bad_readings == [0, 1]
    complement = S.eye(2) - bad
    assert complement[1, 1] == -1
    # Actual projective readout with imperfect but positive accuracy. This
    # controls exact/approximate conflation, not coherent Bell fidelity.
    direction = (GATES["z"] - GATES["x"]) / SQRT2
    e0 = simple((S.eye(2) + direction) / 2)
    e1 = S.eye(2) - e0
    assert simple(e0.conjugate().T * e0) == e0
    assert simple(e1.conjugate().T * e1) == e1
    assert simple(e0 + e1) == S.eye(2)
    success = [trace_probability(e0 * rho0), trace_probability(e1 * rho1)]
    assert all(S.simplify(p - (2 + SQRT2) / 4) == 0 for p in success)
    epsilon = Q(1, 4)
    assert all(S.simplify(p - (1 - epsilon)).is_positive for p in success)
    inverse = word_matrix(2, inverse_word(OVERLAP_WORD))
    assert inverse == overlap_u.conjugate().T
    global_returns = []
    for d in (0, 1):
        source = pure(overlap_u[:, 2 * d])
        returned = simple(inverse * source * inverse.conjugate().T)
        assert returned == pure(S.eye(4)[:, 2 * d])
        global_returns.append({"original_diary": d, "returned_full_density": matrix(returned)})
    return {"nonpositive_complement": {"candidate_effect": matrix(bad),
              "positive_effect_factor": matrix(bad_factor),
              "claimed_exact_scalar_readings": [rational(p) for p in bad_readings],
              "complement": matrix(complement), "negative_witness_basis_index": 1,
              "negative_witness_expectation": "-1", "valid_complete_binary_effect": False},
            "exact_is_not_approximate": {"predicate": "per-input classical correct-label probability >=1-epsilon",
              "epsilon": rational(epsilon), "effects": [matrix(e0), matrix(e1)],
              "positive_Gram_factors": [matrix(e0), matrix(e1)],
              "complete_effect_sum": matrix(simple(e0 + e1)),
              "per_diary_success": [scalar(p) for p in success],
              "success_minus_threshold": [scalar(p - (1 - epsilon)) for p in success],
              "strict_gap_certificate": "(sqrt(2)-1)/4>0 since sqrt(2)>1",
              "native_program_or_depth_claim": False, "coherent_fidelity_claim": False},
            "global_inverse_is_not_current_radiation_decoder": {
              "word": [list(t) for t in inverse_word(OVERLAP_WORD)],
              "inverse_unitary": matrix(inverse), "required_accessible_wires": [0, 1],
              "current_accessible_wires": [0], "current_cut_admissible": False,
              "full_original_returns": global_returns}}


def proof_bindings():
    out = {}
    for name in PROOF_LEAVES:
        source = ROOT / "review/exploration" / f"P51_{name}.lean"
        receipt = source.with_name(f"P51_{name}_CHECK.json")
        data = json.loads(receipt.read_text())
        assert data["terminal_exit"] == 0 and data["source_sha256"] == sha(source)
        out[str(source.relative_to(ROOT))] = {"sha256": sha(source),
            "check_receipt": str(receipt.relative_to(ROOT)), "check_sha256": sha(receipt),
            "queried_roots": data["queried_roots"]}
    assert sum(len(row["queried_roots"]) for row in out.values()) == 70
    return out


def status_flags(semantic, has_code, within):
    assert not has_code or semantic
    assert not within or has_code
    flags = {"noSemantic": not semantic, "noCode": semantic and not has_code,
             "overBudget": has_code and not within, "accessible": within}
    assert sum(flags.values()) == 1
    return flags


def produce():
    hidden, hidden_rows, _ = build_source("hidden_swap", 2, SWAP_WORD, True,
        "P51_ORIGINAL_HIDDEN: ClassicalWires(Unit,Fin0,Unit), hiddenSchedule, actual cut1 accessSet={A}")
    overlap, overlap_rows, overlap_u = build_source("overlapping", 2, OVERLAP_WORD, False,
        "P51_SOURCE_WORD: original|d,0>, common16primitive source extension, emitA retainB")
    hadamard, h_rows, _ = build_source("hadamard", 1, [("h", 0)], True,
        "Decoding.oneDiarySchedule/oneClassicalRadiation: original terminal classical diary")
    assert hidden_rows[0] == hidden_rows[1] == S.diag(1, 0)
    assert overlap_rows == [S.diag(1, 0), S.ones(2) / 2]
    assert simple(h_rows[0] * h_rows[1]) == S.zeros(2)
    assert simple(overlap_rows[0] * overlap_rows[1]) != S.zeros(2)
    sources = [hidden, overlap, hadamard]
    source_rows = {"hidden_swap": hidden_rows, "overlapping": overlap_rows, "hadamard": h_rows}
    decoder = x_decoder(h_rows)
    empty = zero_instruction_cases(source_rows)
    semantics = {s["id"]: s["semantic_factor_exists"] for s in sources}
    specs = [("noSemantic", "hidden_swap", 0, 0, False, False,
              "original_no_semantic_status", "original equal-density split plus actual code soundness"),
             ("noCode", "overlapping", 0, 0, False, False,
              "no_code_example", "complete positive-effect obstruction plus actual all-cap/depth native channel"),
             ("overBudget", "hadamard", 0, 0, True, False,
              "over_budget_example", "explicit xCode exists; actual zero-instruction history is singleton"),
             ("accessible", "hadamard", 0, 1, True, True,
              "accessible_example", "same explicit xCode fits actual0fresh/1instruction bill")]
    cases = []
    for claimed, source, a, depth, has_code, within, root, evidence in specs:
        flags = status_flags(semantics[source], has_code, within)
        assert flags[claimed]
        cases.append({"mathematical_status": claimed, "source_id": source,
                      "budget": {"fresh_ancillas": a, "instructions": depth},
                      "semantic_factor": semantics[source], "has_unbounded_native_code": has_code,
                      "has_native_code_within_actual_budget": within,
                      "exclusive_status_flags": flags,
                      "code_witness": "xCode" if has_code else None,
                      "evidence_kind": evidence,
                      "structural_root": "SixBirdsBH.Research.P51NativeStatus." + root,
                      "accepted_report_may_be_unknown": None})
    budget_grid = [{"fresh_ancilla_budget": a, "instruction_budget": depth,
                    "within_budget": depth >= 1,
                    "mathematical_status": "accessible" if depth >= 1 else "overBudget"}
                   for a, depth in product(range(4), range(5))]
    listing = [{"word": [], "listing_cap": 4, "listing_depth": 7,
                "actual_ancillas": 0, "actual_instructions": 0,
                "fits_budget_0_0": True, "correct_on_H": False},
               {"word": decoder["word"], "listing_cap": 3, "listing_depth": 7,
                "actual_ancillas": 0, "actual_instructions": 1,
                "fits_budget_0_0": False, "fits_budget_0_1": True, "correct_on_H": True}]
    bounded_report = {"semantic_established": True,
                      "budget": {"fresh_ancillas": 0, "instructions": 0},
                      "bounded_feasible": False, "included_finite_existence_witness": None,
                      "included_unbounded_exclusion_certificate": None}
    ambiguity = [{"source_id": source, "same_limited_report": dict(bounded_report),
                  "accepted_status_report": None, "actual_mathematical_status": status}
                 for source, status in [("hadamard", "overBudget"), ("overlapping", "noCode")]]
    assert ambiguity[0]["same_limited_report"] == ambiguity[1]["same_limited_report"]
    checkpoints = ["P51_IMPLEMENTATION_CHECKPOINT.json", "P51_STATUS_ACCEPTANCE_CHECKPOINT.json",
                   "P51_CHANNEL_SOURCE_SELECTION.json", "P51_STATUS_BINDINGS.json"]
    return {"schema": "p51-native-status-models-v1", "field": "Q(sqrt(2),i)",
            "entry_encoding": "[a,b,c,d] rational strings = a+b*sqrt(2)+i*(c+d*sqrt(2))",
            "mathematical_scope": {
                "branch": "exact classical original-diary readout at one fixed current-radiation cut",
                "semantic": "factor on actual reached radiation-density labels; not physical density-description access",
                "code_type": "Sigma cap Nat, Sigma depth Nat, MultiCode Unit Bool cap depth",
                "budget": "actual fresh-zero ancilla width and actual charged instruction count",
                "instructions": "gate layers plus nonempty local X/Z measurement rounds",
                "free_processing": "every fixed function of the whole retained native history",
                "unbounded_authority": "checked structural proof-source roots; finite arithmetic is corroboration",
                "NoCode_source": "explicit Clifford+T extension; not primary Clifford LegalSchedule",
                "epistemic_unknown": "None means no accepted status assertion at that evidence grade"},
            "sources": sources, "x_decoder": decoder, "zero_instruction_controls": empty,
            "four_status_fixtures": cases, "H_budget_grid": budget_grid,
            "H_all_Nat_budget_return": {"formula": "AtBudget(A,D) iff1<=D for all A,D:Nat",
              "root": "SixBirdsBH.Research.P51NativeStatus.h_at_budget_iff",
              "finite_grid_proves_universal_formula": False},
            "outer_listing_bounds_controls": listing,
            "epistemic_bounded_failure_control": ambiguity,
            "mathematical_statuses": list(STATUSES), "physical_controls": physical_controls(overlap_rows, overlap_u),
            "coverage": {"actual_source_families": len(sources),
              "original_source_returns": sum(len(s["original_rows"]) for s in sources),
              "full_matrix_columns": sum(len(s["all_phase_fixed_columns"]) for s in sources),
              "complete_readout_matrix_units": len(decoder["all_four_logical_matrix_unit_returns"]),
              "X_round_free_handlers": len(decoder["all_four_single_round_free_handlers"]),
              "zero_instruction_output_selections": len(empty["cases"]),
              "zero_instruction_actual_source_outputs": sum(len(c["source_returns"]) for c in empty["cases"]),
              "H_budget_grid_rows": len(budget_grid), "mathematical_outcomes": len(cases)},
            "scope": {"four_actual_exact_classical_status_fixtures": True,
              "same_unbounded_native_language_for_all_four": True,
              "source_preparation_in_decoder_budget": False,
              "quantum_gate_depth_equals_instruction_depth": False,
              "full_history_functions_are_free": True,
              "zero_instruction_free_handler_can_read_quantum_density_description": False,
              "NoCode_source_is_primary_Clifford_LegalSchedule": False,
              "unbounded_no_code_inferred_from_bounded_enumeration": False,
              "positive_tolerance_readout_excluded": False,
              "approximate_control_is_coherent_fidelity": False,
              "unknown_is_fifth_mathematical_status": False,
              "bounded_failure_decides_no_code_or_over_budget": False,
              "all_primary_partial_cut_decoders_compiled": False,
              "complete_Theorem_C_or_ensemble_status_sequence": False,
              "certificate_alone_proves_full_P3_STATUS": False, "full_goal_complete": False},
            "metadata": {"producer_path": str(Path(__file__).resolve().relative_to(ROOT)),
              "producer_sha256": sha(Path(__file__)), "proof_sources": proof_bindings(),
              "checkpoint_sources": {"review/exploration/" + name:
                  sha(ROOT / "review/exploration" / name) for name in checkpoints}}}


