#!/usr/bin/env python3
"""Exact P3.ORACLE source and deterministic-query construction with frozen proof bindings.

API produce(); CLI --output PATH. Only stdlib integer/Fraction arithmetic.
No P50/P51 producer is imported. Actual whole-code membership comes from
original inverse-encoded source matrices, complete Z records and both input
projection responses. Query trees have Empty non-oracle input: their sole
hidden-source information is the Boolean answer to a named membership query.

This is an oracle-query model of decoder SYNTHESIS and supplied-code checking.
A membership query denotes WHOLE original-source correctness, not one decoder
execution, quantum measurement or diary output check. Public-label access is
an explicit zero-oracle-query countercontrol. No quantum/randomized/runtime
or decoder-execution lower bound, arbitrary decoder mask realizability, or
full project completion is inferred. The 36-root P53 proof packet is frozen; independent numerical audit and
parent integration are separate gates.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
MASKS2 = list(product((False, True), repeat=2))
PARITY = (2, 1, 0, 3)
IDENTITY = (0, 1, 2, 3)
SWAP12 = (0, 2, 1, 3)


def zero(rows, cols):
    return [[F(0) for _ in range(cols)] for _ in range(rows)]


def eye(n):
    out = zero(n, n)
    for i in range(n):
        out[i][i] = F(1)
    return out


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    assert len(a[0]) == len(b)
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def mat(a):
    return [[str(x) for x in row] for row in a]


def basis(n, i):
    out = zero(n, n); out[i][i] = F(1)
    return out


def bit0(z):
    return z < 2


def bit1(z):
    return z % 2 == 0


def physical(z):
    return 2 * int(bit0(z)) + int(bit1(z))


def inverse(p):
    return tuple(p.index(i) for i in range(4))


def source_matrix(p):
    inv = inverse(p)
    out = zero(4, 4)
    for z in range(4):
        out[physical(inv[z])][physical(z)] = F(1)
    return out


def derive_native_sources():
    zops = [basis(4, j) for j in range(4)]
    complete = [[sum((mul(transpose(k), k)[i][j] for k in zops), F(0))
                 for j in range(4)] for i in range(4)]
    assert complete == eye(4)
    sources = []
    for p in permutations(range(4)):
        u = source_matrix(p)
        assert mul(transpose(u), u) == eye(4)
        rows = []
        outputs = [[], []]
        for z in range(4):
            rho_in = basis(4, physical(z))
            rho = mul(mul(u, rho_in), transpose(u))
            probabilities = [trace(mul(mul(k, rho), transpose(k))) for k in zops]
            assert sum(probabilities) == 1 and probabilities.count(F(1)) == 1
            record = probabilities.index(F(1))
            projection_laws = []
            for q in range(2):
                handler = [bool(j // 2) if q == 0 else bool(j % 2) for j in range(4)]
                law = [sum((probabilities[j] for j in range(4) if handler[j] == b), F(0))
                       for b in (False, True)]
                answer = bool(record // 2) if q == 0 else bool(record % 2)
                assert law == [F(not answer), F(answer)]
                outputs[q].append(answer)
                projection_laws.append([str(v) for v in law])
            rows.append({"original_catalogue": z, "original_diary": bit0(z),
                         "original_formation": bit1(z), "input_physical_basis": physical(z),
                         "encoded_catalogue": inverse(p)[z], "input_density": mat(rho_in),
                         "encoded_density": mat(rho), "full_Z_record_law": [str(v) for v in probabilities],
                         "saved_physical_record": record,
                         "projection_output_laws": projection_laws,
                         "projection_outputs": [outputs[q][-1] for q in range(2)],
                         "projection_matches_original_diary": [outputs[q][-1] == bit0(z) for q in range(2)]})
        good = [all(outputs[q][z] == bit0(z) for z in range(4)) for q in range(2)]
        failures = [next((z for z in range(4) if outputs[q][z] != bit0(z)), None) for q in range(2)]
        sources.append({"permutation": list(p), "inverse_permutation": list(inverse(p)),
                        "source_unitary": mat(u), "source_gram": mat(mul(transpose(u), u)),
                        "rows": rows, "projection_responses": outputs,
                        "whole_source_membership_mask": good,
                        "first_failure_catalogue_by_projection": failures,
                        "original_diary_target": [bit0(z) for z in range(4)],
                        "induced_reached_target": [bit0(p[x]) for x in range(4)]})
    return sources, {"operators": [mat(k) for k in zops], "completeness_gram": mat(complete)}


def leaf(value):
    return {"tag": "leaf", "value": value}


def query(q, on_false, on_true):
    return {"tag": "oracle", "coordinate": q, "on_false": on_false, "on_true": on_true}


def validate_tree(tree, n, output_type):
    if tree["tag"] == "leaf":
        assert set(tree) == {"tag", "value"}
        value = tree["value"]
        if output_type == "Bool":
            assert type(value) is bool
        else:
            assert output_type == "OptionFin"
            assert value is None or type(value) is int and 0 <= value < n
        return
    assert tree["tag"] == "oracle" and set(tree) == {"tag", "coordinate", "on_false", "on_true"}
    assert type(tree["coordinate"]) is int and 0 <= tree["coordinate"] < n
    validate_tree(tree["on_false"], n, output_type)
    validate_tree(tree["on_true"], n, output_type)


def evaluate(tree, mask):
    transcript = []
    node = tree
    while node["tag"] != "leaf":
        q = node["coordinate"]
        assert 0 <= q < len(mask)
        answer = mask[q]
        transcript.append({"kind": "oracle", "coordinate": q, "answer": answer})
        node = node["on_true"] if answer else node["on_false"]
    return {"output": node["value"], "transcript": transcript,
            "events": [{"oracle": row["coordinate"]} for row in transcript],
            "oracle_queries": len(transcript), "non_oracle_input_queries": 0}


def scan_tree(n, finder=False, offset=0):
    if offset == n:
        return leaf(None if finder else False)
    return query(offset, scan_tree(n, finder, offset + 1), leaf(offset if finder else True))


def correct_output(task, mask, output):
    if task == "decide":
        return type(output) is bool and output == any(mask)
    assert task == "find_or_none"
    return all(not bit for bit in mask) if output is None else (
        type(output) is int and 0 <= output < len(mask) and mask[output])


def run_record(tree, mask, task):
    run = evaluate(tree, mask)
    return {"mask": list(mask), **run, "specification_satisfied": correct_output(task, mask, run["output"])}


def serialize(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def digest(value):
    return hashlib.sha256(serialize(value).encode()).hexdigest()


def all_trees(n, depth, output_type):
    leaves = [leaf(False), leaf(True)] if output_type == "Bool" else [leaf(None)] + [leaf(i) for i in range(n)]
    if depth == 0:
        return leaves
    previous = all_trees(n, depth - 1, output_type)
    return leaves + [query(q, lo, hi) for q in range(n) for lo in previous for hi in previous]


def finite_tree_vocabulary():
    summary = []
    for output_type, task, expected in [("Bool", "decide", 202), ("OptionFin", "find_or_none", 885)]:
        trees = all_trees(2, 2, output_type)
        assert len(trees) == expected
        correct = []
        information_tests = []
        for ix, tree in enumerate(trees):
            validate_tree(tree, 2, output_type)
            runs = [run_record(tree, mask, task) for mask in MASKS2]
            zero = evaluate(tree, (False, False))
            positions = [event["coordinate"] for event in zero["transcript"]]
            agreeing = [mask for mask in MASKS2 if all(not mask[q] for q in positions)]
            assert all(evaluate(tree, mask) == zero for mask in agreeing)
            information_tests.append({"tree_index": ix, "zero_coordinates": positions,
                                      "agreeing_masks": [list(mask) for mask in agreeing]})
            if all(run["specification_satisfied"] for run in runs):
                correct.append({"tree_index": ix, "zero_trace": positions,
                                "zero_queries": zero["oracle_queries"],
                                "worst_queries": max(run["oracle_queries"] for run in runs)})
        assert correct and min(c["zero_queries"] for c in correct) == 2
        assert min(c["worst_queries"] for c in correct) == 2
        assert all(set(c["zero_trace"]) == {0, 1} for c in correct)
        summary.append({"output_type": output_type, "task": task, "n": 2, "depth_bound": 2,
                        "tree_count": len(trees), "ordered_tree_vocabulary_sha256": digest(trees),
                        "information_flow_checks": len(information_tests),
                        "information_flow_records_sha256": digest(information_tests),
                        "exact_correct_count": len(correct), "correct_tree_records": correct,
                        "minimum_zero_trace_queries_among_correct": 2,
                        "minimum_worst_queries_among_correct": 2,
                        "finite_depth_enumeration_proves_unbounded_lower_bound": False})
    return summary


def generic_scans():
    cases = []
    for n in range(7):
        scans = []
        masks = list(product((False, True), repeat=n))
        for task, finder in [("decide", False), ("find_or_none", True)]:
            tree = scan_tree(n, finder)
            validate_tree(tree, n, "OptionFin" if finder else "Bool")
            runs = [run_record(tree, mask, task) for mask in masks]
            assert all(r["specification_satisfied"] for r in runs)
            zero = evaluate(tree, (False,) * n)
            assert zero["oracle_queries"] == n
            assert max(r["oracle_queries"] for r in runs) == n
            scans.append({"task": task, "tree": tree, "all_mask_runs": runs,
                          "zero_trace_covers_all_coordinates":
                              [x["coordinate"] for x in zero["transcript"]] == list(range(n)),
                          "worst_oracle_queries": n})
        certificates = []
        for mask in masks:
            for coordinate in range(n):
                checker = query(coordinate, leaf(False), leaf(True))
                run = evaluate(checker, mask)
                assert run["oracle_queries"] == 1 and run["output"] == mask[coordinate]
                certificates.append({"mask": list(mask), "supplied_index": coordinate,
                                     "checker_tree": checker, **run,
                                     "acceptance_is_named_membership": run["output"] == mask[coordinate]})
        cases.append({"n": n, "scans": scans, "supplied_positive_candidate_checks": certificates,
                      "positive_certificate_type_empty": n == 0,
                      "native_decoder_mask_realization_claim": False})
    return cases


def native_protocols(sources):
    runs = []
    for source in sources:
        mask = tuple(source["whole_source_membership_mask"])
        decide_tree, finder_tree = scan_tree(2), scan_tree(2, True)
        decision, finder = run_record(decide_tree, mask, "decide"), run_record(finder_tree, mask, "find_or_none")
        certs = []
        for q in (0, 1):
            checked = evaluate(query(q, leaf(False), leaf(True)), mask)
            assert checked["output"] == mask[q]
            certs.append({"supplied_code_index": q, **checked,
                          "checked_whole_source_rows": 4,
                          "membership_query_is_not_one_decoder_execution": True})
        runs.append({"permutation": source["permutation"], "mask": list(mask),
                     "decision": decision, "finder": finder, "supplied_code_checks": certs})
    return {"fixed_decider_tree": scan_tree(2), "fixed_finder_tree": scan_tree(2, True),
            "tree_varies_with_hidden_permutation": False, "non_oracle_input_type": "Empty",
            "coordinate_chart": {"0": "projection false / input0 / physical wireA",
                                 "1": "projection true / input1 / physical wireB"},
            "membership_specification": "good(p,q) iff the SAME code returns original diary for ALL4 original diary/formation inputs",
            "runs_on_all_24_actual_sources": runs}


def post_eval(expr, word):
    tag = expr[0]
    if tag == "input":
        return word[expr[1]]
    if tag == "neg":
        return not post_eval(expr[1], word)
    if tag == "conj":
        return post_eval(expr[1], word) and post_eval(expr[2], word)
    assert tag == "disj"
    return post_eval(expr[1], word) or post_eval(expr[2], word)


def post_cost(expr):
    return 0 if expr[0] == "input" else 1 + sum(post_cost(e) for e in expr[1:])


def controls(sources):
    by_p = {tuple(source["permutation"]): source for source in sources}
    named = [{"name": name, "permutation": list(p), "mask": by_p[p]["whole_source_membership_mask"]}
             for name, p in [("parity", PARITY), ("identity", IDENTITY), ("swap12", SWAP12)]]
    assert [x["mask"] for x in named] == [[False, False], [True, False], [False, True]]
    repeated = query(0, query(0, leaf(False), leaf(True)), leaf(True))
    repeated_zero = run_record(repeated, by_p[PARITY]["whole_source_membership_mask"], "decide")
    repeated_one = run_record(repeated, by_p[SWAP12]["whole_source_membership_mask"], "decide")
    assert repeated_zero["transcript"] == repeated_one["transcript"]
    assert repeated_zero["oracle_queries"] == 2 and not repeated_one["specification_satisfied"]
    incomplete = query(0, leaf(None), leaf(0))
    bad_null = run_record(incomplete, by_p[SWAP12]["whole_source_membership_mask"], "find_or_none")
    assert bad_null["output"] is None and not bad_null["specification_satisfied"]
    public = []
    for source in sources:
        mask = source["whole_source_membership_mask"]
        chosen = next((q for q in range(2) if mask[q]), None)
        public.append({"public_permutation": source["permutation"], "computed_membership_mask": mask,
                       "finder_output": chosen, "oracle_transcript": [], "oracle_queries": 0,
                       "specification_satisfied": correct_output("find_or_none", mask, chosen)})
    parity = by_p[PARITY]
    point = parity["rows"][1]
    wrong = parity["rows"][0]
    assert point["projection_matches_original_diary"][0] and not wrong["projection_matches_original_diary"][0]
    xor = ["disj", ["conj", ["input", 0], ["neg", ["input", 1]]],
           ["conj", ["neg", ["input", 0]], ["input", 1]]]
    xor_rows = []
    for row in parity["rows"]:
        record = row["saved_physical_record"]
        out = post_eval(xor, [bool(record // 2), bool(record % 2)])
        assert out == row["original_diary"]
        xor_rows.append({"original_catalogue": row["original_catalogue"],
                         "saved_physical_record": record, "original_diary": row["original_diary"],
                         "handler_output": out})
    assert post_cost(xor) == 5
    return {"named_actual_masks": named,
            "repeated_query_does_not_cover": {"tree": repeated, "zero_source": list(PARITY),
                "missed_one_hot_source": list(SWAP12), "zero_run": repeated_zero,
                "one_hot_run": repeated_one, "distinct_queried_coordinates": [0],
                "missing_coordinate": 1, "query_count_equals_n_but_incorrect": True},
            "noncovering_vocabulary_null": {"tested_code_indices": [0], "full_code_indices": [0, 1],
                "tree": incomplete, "source": list(SWAP12), "run": bad_null,
                "tested_family_covers_declared_two_code_universe": False,
                "null_is_valid_for_full_two_code_universe": False},
            "public_label_sidechannel": {"algorithm": "use public p to derive matrices/whole-source responses, then choose first good code or none",
                "receives_hidden_permutation_directly": True, "allowed_by_Empty_input_tree_contract": False,
                "non_oracle_computation_time_cost_claim": False, "all_24_runs": public},
            "point_vs_whole_code": {"source": list(PARITY), "code_index": 0,
                "point_target_agreement_catalogue": point["original_catalogue"],
                "point_target_agreement_output": point["projection_outputs"][0],
                "original_diary_at_agreeing_point": point["original_diary"],
                "counterexample_catalogue": wrong["original_catalogue"],
                "counterexample_output": wrong["projection_outputs"][0],
                "original_diary_at_counterexample": wrong["original_diary"],
                "whole_code_oracle_answer": False,
                "point_claimed_output": wrong["projection_outputs"][0],
                "point_execution_claim_accepted": True, "point_claim_proves_target_correct": False,
                "decoder_execution_membership_oracle_queries": 0,
                "point_output_comparison_membership_oracle_queries": 0},
            "zero_mask_is_not_unbounded_no_code": {"source": list(PARITY),
                "postprocessor_expression": xor, "charged_postprocessor_cost": post_cost(xor),
                "gate_prefix_layers": 0, "final_Z_rounds": 1, "native_instructions": 1,
                "belongs_to_zero_postprocessor_budget_class": False, "actual_original_rows": xor_rows,
                "zero_mask_excludes_all_decoders_or_larger_budgets": False}}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def frozen_proof_bindings():
    """Local frozen evidence only; never consult historical live source paths."""
    directory = ROOT / "review/exploration"
    selection_path = directory / "P53_SOURCE_SELECTION.json"
    selected_check_path = directory / "P53_SOURCE_CHECK.json"
    packet_path = directory / "P53_ORACLE_PACKET_CHECKPOINT.json"
    assert sha(selection_path) == "b4e4627902055eeed3f692396481f4f0457d7414532b07e3be1138a77ae946f1"
    assert sha(selected_check_path) == "9bda3de3ebc3c866c9cb20de0db8e63eb88ec10dccf809d6a41f0bab57d5f437"
    assert sha(packet_path) == "3f596b5054ef8f3179acd10fe01867199aa2481d112706cd25214f53852215a6"
    selection = json.loads(selection_path.read_text())
    selected = json.loads(selected_check_path.read_text())
    packet = json.loads(packet_path.read_text())
    assert selected["status"] == "PASS" and len(selected["modules"]) == 8
    assert packet["queried_root_count"] == 36
    selected_rows = []
    by_source = {row["source"]: row for row in selected["modules"]}
    for row in selection["files"]:
        path = ROOT / row["staged"]
        assert sha(path) == row["staged_sha256"] == row["source_sha256"]
        assert by_source[row["staged"]]["exit_code"] == 0
        assert by_source[row["staged"]]["source_sha256"] == sha(path)
        selected_rows.append({"module": row["module"], "local_path": row["staged"], "sha256": sha(path)})
    leaves = []
    for name, count in [("TREE", 17), ("NATIVE", 19)]:
        path = directory / ("P53_ORACLE_" + name + ".lean")
        check_path = path.with_name("P53_ORACLE_" + name + "_CHECK.json")
        check = json.loads(check_path.read_text())
        assert check["terminal_exit"] == 0 and check["status"] == "PASS"
        assert check["source_sha256"] == sha(path)
        assert len(check["queried_roots"]) == count
        assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                   for axioms in check["queried_roots"].values())
        leaves.append({"source": str(path.relative_to(ROOT)), "source_sha256": sha(path),
                       "receipt": str(check_path.relative_to(ROOT)), "receipt_sha256": sha(check_path),
                       "queried_roots": check["queried_roots"]})
    return {"status": "frozen scratch proof packet; not owned/full checkpoint completion",
            "queried_root_count": 36, "selected_source_count": 8,
            "selected_sources": selected_rows, "proof_leaves": leaves,
            "source_selection": {"path": str(selection_path.relative_to(ROOT)), "sha256": sha(selection_path)},
            "selected_source_check": {"path": str(selected_check_path.relative_to(ROOT)), "sha256": sha(selected_check_path)},
            "packet_checkpoint": {"path": str(packet_path.relative_to(ROOT)), "sha256": sha(packet_path)},
            "generic_all_n_authority": "P53_ORACLE_TREE kernel returns; finite scan examples do not prove the universal law",
            "finite_tree_vocabulary_correctness_domain": "all4 abstract two-bit masks; native source promise reaches only00/10/01",
            "public_label_control_binding": "formal one-ordinary-OR-read decider and numerical direct-public-p finder are separate zero-oracle countercontrols"}


def produce():
    sources, instrument = derive_native_sources()
    counts = Counter(tuple(source["whole_source_membership_mask"]) for source in sources)
    assert counts == {(False, False): 16, (True, False): 4, (False, True): 4}
    generic = generic_scans()
    vocab = finite_tree_vocabulary()
    # Explicit missing-coordinate adversary for every short two-coordinate
    # all-zero trace (including repetitions), realized by actual sources.
    adversaries = []
    representative = {0: IDENTITY, 1: SWAP12}
    for length in range(2):
        for trace0 in product(range(2), repeat=length):
            missing = next(q for q in range(2) if q not in trace0)
            zero_mask = (False, False)
            one_hot = tuple(q == missing for q in range(2))
            assert all(zero_mask[q] == one_hot[q] for q in trace0)
            adversaries.append({"queried_zero_coordinates": list(trace0), "missing_coordinate": missing,
                "zero_source": list(PARITY), "one_hot_source": list(representative[missing]),
                "zero_answers": [zero_mask[q] for q in trace0],
                "one_hot_answers_on_same_coordinates": [one_hot[q] for q in trace0],
                "opposite_correct_OR_answers": [False, True]})
    binding_paths = ["lean/SixBirdsBH/Decoding/Counting.lean",
                     "lean/SixBirdsBH/Decoding/Counting/Core.lean",
                     "lean/SixBirdsBH/Decoding/Counting/NativeZero.lean",
                     "lean/SixBirdsBH/Decoding/Counting/Source.lean",
                     "lean/SixBirdsBH/Decoding/Counting/Readout.lean",
                     "proposal_black_holes_six_birds/FINAL_PROPOSAL.md"]
    paper = ROOT / "review/exploration/P53_SOURCE/PRIMARY_RGAT5.tex"
    assert sha(paper) == "c57babe1d5857ec1eda0fe08e1749db25076393bc9ff65ba5b15ac353ad5792d"
    binding_paths.append("review/exploration/P53_SOURCE/PRIMARY_RGAT5.tex")
    return {"schema": "p53-synthesis-oracle-exploration-v1",
            "model_phase": "exact finite numerical/protocol construction with frozen36-root/8-source proof bindings; independent numerical audit pending",
            "oracle_contract": {"tree_non_oracle_input_type": "Empty", "public_parameter": "number of code coordinates n",
                "hidden_source_information": "Boolean membership answers good(p,q) only",
                "program_fixed_across_hidden_sources": True,
                "query_meaning": "whole-code original-source correctness, forall4 diary/formation inputs",
                "query_charge": "one per actual oracle event, including repeats",
                "oracle_evaluation_internal_time_or_physical_execution_cost": "opaque; no bound claimed",
                "positive_certificate": "supplied code index q; checker asks good(p,q) once",
                "decide_specification": "output OR of all declared membership bits",
                "finder_specification": "return a true index or None iff every declared bit is false",
                "lower_bound_requires_no_public_label_or_other_hidden_source_access": True},
            "actual_counted_code_class": {"code_indices": [0, 1], "code_postprocessors": [["input", 0], ["input", 1]],
                "all_zero_budget_codes_are_these_two_projections": True,
                "ancilla_budget": 0, "gate_prefix_budget": 0, "charged_postprocessor_budget": 0,
                "measurement_rounds": 1, "native_total_instructions": 1,
                "class_has_unrestricted_free_handlers": False,
                "whole_code_correctness_is_derived_from_projection_readout_rows": True,
                "coordinate_order": "mask[0]=projection false/wireA; mask[1]=projection true/wireB"},
            "catalogue_chart": [{"z": z, "diary": bit0(z), "formation": bit1(z), "physical_index": physical(z)} for z in range(4)],
            "actual_full_Z_instrument": instrument, "actual_sources": sources,
            "actual_mask_distribution": [{"mask": list(mask), "source_count": counts.get(mask, 0)} for mask in MASKS2],
            "native_protocols": native_protocols(sources), "native_short_zero_trace_adversaries": adversaries,
            "generic_finite_scan_examples": generic, "finite_tree_vocabulary": vocab,
            "controls": controls(sources),
            "coverage": {"actual_source_labels": len(sources), "actual_original_source_rows": sum(len(s["rows"]) for s in sources),
                "actual_projection_source_responses": sum(len(s["rows"]) * 2 for s in sources),
                "actual_whole_code_oracle_bits": len(sources) * 2, "native_distinct_reached_masks": len(counts),
                "generic_scan_dimensions": [c["n"] for c in generic],
                "generic_scan_runs": sum(len(scan["all_mask_runs"]) for c in generic for scan in c["scans"]),
                "supplied_positive_candidate_checks": sum(len(c["supplied_positive_candidate_checks"]) for c in generic),
                "finite_Bool_trees": vocab[0]["tree_count"], "finite_OptionFin_trees": vocab[1]["tree_count"]},
            "scope": {"finite_two_code_native_whole_source_application": True,
                "all_n_kernel_theorem_claim_in_this_provisional_payload": False,
                "generic_masks_claimed_as_arbitrary_decoder_masks": False,
                "actual_native_mask11_realized": False,
                "query_tree_may_read_public_permutation": False,
                "quantum_or_randomized_query_bound": False,
                "oracle_call_is_one_decoder_execution": False,
                "decoder_execution_or_diary_verification_lower_bound": False,
                "non_oracle_runtime_or_hardware_lower_bound": False,
                "positive_certificate_acquisition_is_free_search": False,
                "null_in_noncovering_vocabulary_is_global_negative": False,
                "zero_mask_implies_no_decoder_at_any_depth": False,
                "finite_tree_enumeration_is_unbounded_proof": False,
                "original_P3_ORACLE_or_full_goal_completed": False},
            "metadata": {"producer": str(Path(__file__).resolve().relative_to(ROOT)), "producer_sha256": sha(Path(__file__)),
                "frozen_source_bindings": {p: sha(ROOT / p) for p in binding_paths},
                "primary_RGAT5_paper": {"local_path": str(paper.relative_to(ROOT)), "sha256": sha(paper),
                    "historical_original_path": "/home/repos/six-birds-papers/Tsiokos_2026_Six_Birds_Verified_V_The_Cost_of_Access.tex",
                    "historical_original_sha256": "c57babe1d5857ec1eda0fe08e1749db25076393bc9ff65ba5b15ac353ad5792d",
                    "statement_lines": [1011, 1047], "proof_lines": [2551, 2593]},
                "P53_proof_bindings": frozen_proof_bindings(),
                "P53_proof_metadata_status": "frozen36-root proof packet and8 exact local selected sources; no live sibling path is read"}}


