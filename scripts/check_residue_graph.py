#!/usr/bin/env python3
"""Check original-obligation coverage and scope guards, without replaying science.

This checks a reviewed claim map, not mathematical applicability. In particular,
matching statement/source/consumer scopes requires the independent acceptance
review. A matching filename, hash, or status cannot supply that argument.
"""
import argparse
from collections import Counter, defaultdict, deque
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "closure/residue.json"
BACKLOG = "docs/plans/THEORY_BACKLOG.json"
PROPOSAL = "proposal_black_holes_six_birds/FINAL_PROPOSAL.md"
SOURCE_MAP = "closure/residue/SOURCE_MAP.json"
CRITICAL_ACCEPTANCE = "review/execution/P9_AUDIT_CRITICAL_HIDDENNESS_ACCEPTANCE_v01.json"
C5_PASSIVE_ACCEPTANCE = "review/execution/P9_AUDIT_C5_PASSIVE_HISTORY_ACCEPTANCE_v01.json"
C5_QUANTUM_ACCEPTANCE = "review/execution/P9_AUDIT_C5_QUANTUM_PORT_OPTIMUM_ACCEPTANCE_v01.json"
CLOCK_ATOM = "REPLICA_PHYSICAL_EVAPORATION_CLOCK"
CLOCK_SCOPE = "original_transparent_JT_semiclassical_source_clock_and_retained_CAR"
ROOT_KEYS = ["LORENTZIAN_RETURN", "HIDDENNESS_AT_SCALE", "ISLAND_EQUALS_TRUE_LAW",
             "RECOVERY_AND_ACCESS", "SMOOTHNESS_THRESHOLD", "HAWKING_TEMPERATURE",
             "F36_CURVATURE_COMPLETION", "SINGULARITY_SELF_CARRIAGE",
             "PHYSICAL_BMS_IDENTIFICATION", "T5_RECOVERY_RESIDUAL"]
AOR = {"zero", "budgeted", "bridged", "hidden", "moduli", "selected", "probabilistic",
       "out_of_scope", "nonclaim", "blocked", "approved_other", "summable", "contractive",
       "asymptotic_budgeted", "eventual_zero"}

# The positive matches to review, each at the stated scope. Everything else
# remains unpaid unless a literal original terminal regime says it converges.
POSITIVE = {
    CLOCK_ATOM: ("P6.REPLICA", CLOCK_SCOPE),
    "IID_CRITICAL_HIDDENNESS_MAGNITUDE": ("P6.HIDDENNESS", "original_iid_fixed_m_j_absolute_all_clock_vanishing_in_probability"),
    "SCR_PRIOR_UNIFORMITY_MATCHING": ("P9.APPROX", "selected_MM_m1k0_matched_certificates"),
    "SCR_SMOOTHNESS_INPUT": ("P9.APPROX", "selected_MM_prescribed_1plus1_finite_receiver"),
    "SCR_LOGICAL_SOURCE_INDEPENDENCE": ("P9.INDEPENDENCE", "selected_full_Gamma_scr_common_A_finite_variant"),
    "T5_RECOVERY_RESIDUAL": ("P2.BRIDGE", "primary_relative_encoded_HS_and_diagonal_tangent_families"),
    "DECLARED_LAYER": ("P9.LAYER", "full_declared_finite_layer"),
    "SELECTED_MM_APPROXIMATE": ("P9.APPROX", "actual_selected_MM_prior_nearest_up_known_program"),
    "EXACT_FINITE_CONDITIONAL": ("P9.EXACT", "explicit_conditional_statement_and_separate_exact_finite_witness"),
    "F36_DECLARED_P43": ("P7.CURVATURE", "actual_stationary_EF_P43_extended_curvature"),
    "SOURCE_SELECTION_DECLARED": ("P9.INDEPENDENCE", "selected_MM_frame_Gamma_scr_and_common_A_countermodel"),
    "E_WITNESS_API": ("P6.WITNESS_INSTANCE", "actually_vendored_GenericCompactWitness_and_BH_fixed_pool_payload"),
}
LATER = {
    "UNIFORMITY_HIDDENNESS_WINDOW_STRONGER_0": "P6.HIDDENNESS",
    "RESULT_BRIDGES_SINGULARITY_CALIBRATION_0": "P7.EXIT_LIMIT",
    "RESULT_BRIDGES_SINGULARITY_CALIBRATION_1": "P7.CURVATURE",
    "RESULT_BRIDGES_SINGULARITY_EXIT_LIMIT_0": "P7.CURVATURE",
    "RESULT_CLOSURE_WITNESS_RETURN_0": "P7.CURVATURE",
    "RESULT_CLOSURE_WITNESS_RETURN_1": "P7.EXIT_LIMIT",
    "RESULT_BRIDGES_SOFT_HAIR_BMS_0": "P8.GREYBODY",
    "RESULT_BRIDGES_TEMPERATURE_NORMALIZATION_1": "P7.FIRST_LAW",
    "RESULT_BRIDGES_TEMPERATURE_SHELLS_0": "P7.TEMP_SIGN",
    "RESULT_BRIDGES_TEMPERATURE_SHELLS_1": "P7.TEMP_NORM",
    "RESULT_BRIDGES_TEMPERATURE_SHELLS_3": "P7.FIRST_LAW",
    "RESULT_BRIDGES_TEMPERATURE_SIGN_0": "P7.TEMP_NORM",
    "RESULT_BRIDGES_TEMPERATURE_SIGN_2": "P7.FIRST_LAW",
}
POSITIVE.update({key: (task, "exact_later_declared_consumer") for key, task in LATER.items()})


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def raw_hash(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


def read(path):
    return json.loads((ROOT / path).read_text())


def token(value):
    return re.sub(r"[^A-Z0-9]+", "_", value.upper()).strip("_")


def require(value, why):
    if not value:
        raise ValueError(why)


def obligation_inventory(backlog):
    """Read the original obligations directly, including historical duplicates."""
    wanted, positive = {}, dict(POSITIVE)

    def add(path, selector, value, name):
        ident = (path, selector)
        require(ident not in wanted, "duplicate original selector: " + str(ident))
        wanted[ident] = (raw_hash(value), "A:" + name)

    task = next(t for t in backlog["tasks"] if t["id"] == "P9.RESIDUE")
    for field, values in task.items():
        if not field.startswith("retained_"):
            continue
        for i, value in enumerate(values):
            name = value.partition(":")[0] if isinstance(value, str) else value["id"]
            add(BACKLOG, f"P9.RESIDUE.{field}/{i}", value, name)
    for path in ["bridges/replica/gravitational_return/RETAINED_OBLIGATIONS.json",
                 "closure/scrambling_source/RETAINED_OBLIGATIONS.json",
                 "closure/smoothness_adapter/RETAINED_OBLIGATIONS.json"]:
        for i, value in enumerate(read(path)["atoms"]):
            add(path, f"atoms/{i}", value, value["id"])
    for base in ["bridges", "closure"]:
        for path in sorted((ROOT / base).rglob("RESULTS.json")):
            rel = str(path.relative_to(ROOT))
            values = read(rel).get("retained_original_obligations")
            if isinstance(values, list):
                for i, value in enumerate(values):
                    add(rel, f"retained_original_obligations/{i}", value,
                        "RESULT_" + token(str(path.parent.relative_to(ROOT))) + "_" + str(i))
    aliases = read(SOURCE_MAP)
    for path, fields in aliases["fields"].items():
        source = read(path)
        for field, names in fields.items():
            require(len(source[field]) == len(names), "retained source alias list changed")
            for i, (value, name) in enumerate(zip(source[field], names)):
                add(path, f"{field}/{i}", value, name)
    path = "bridges/uniformity/terminal_evidence.json"
    terminal = read(path)
    for i, target in enumerate(terminal["targets"]):
        name = "UNIFORMITY_" + token(target["id"])
        records = [(name, target, f"targets/{i}")]
        records += [(name + "_REGIME_" + str(j), regime, f"targets/{i}/regimes/{j}")
                    for j, regime in enumerate(target.get("regimes", []))]
        for key, value, selector in records:
            add(path, selector, value, key)
            outcome = value.get("terminal_outcome", value.get("outcome"))
            if outcome == "converges":
                owner = "P6.HIDDENNESS" if "hiddenness" in target["id"] else "P6.DEPTH" if target["id"] == "coherent_depth" else "P6.MARGINS" if target["id"] == "regularized_margins" else "P6.PROFILES"
                positive[key] = (owner, "exact_tested_source_regime_of_terminal_record")
        for j, value in enumerate(target.get("stronger_residuals", [])):
            add(path, f"targets/{i}/stronger_residuals/{j}", value, name + "_STRONGER_" + str(j))
    for i, family in enumerate(terminal["finite_only_source_extensions"]):
        for j, target in enumerate(family["target_ids"]):
            add(path, f"finite_only_source_extensions/{i}/target_ids/{j}", target,
                "HELDOUT_" + token(family["family"]) + "_" + token(target))
    add(path, "hiddenness_seven_state_record", terminal["hiddenness_seven_state_record"],
        "IID_CRITICAL_HIDDENNESS_MAGNITUDE")
    path = "bridges/uniformity/depth/RESULTS.json"
    for i, value in enumerate(read(path)["residual_targets"]):
        add(path, f"residual_targets/{i}", value, "DEPTH_STRONGER_" + str(i))
    section = (ROOT / PROPOSAL).read_text().split("### 3.5 ", 1)[1].split("### 3.6 ", 1)[0]
    rows = [line for line in section.splitlines() if line.startswith("| ")][1:]
    require(len(rows) == 10, "original ten-row proposal table changed")
    for i, key in enumerate(ROOT_KEYS):
        add(PROPOSAL, f"3.5/table/row/{i}", rows[i], key)
    for external in backlog["external_dependencies"]:
        add(BACKLOG, "external_dependencies/" + external["id"], external,
            external["id"].replace(".", "_"))
    return wanted, positive


def metadata_inventory():
    links = []
    mapped = read(SOURCE_MAP)["fields"]
    for base in ("bridges", "closure"):
        for path in sorted([*(ROOT/base).rglob("RESULTS.json"), *(ROOT/base).rglob("CONTRACT.json")]):
            rel = str(path.relative_to(ROOT))
            for field, value in read(rel).items():
                if not field.startswith(("retained_", "unvalued_", "remaining_original_obligations")):
                    continue
                paths = (isinstance(value, str) and value.endswith(".json")) or (isinstance(value, list) and value and all(isinstance(v, str) and v.endswith(".json") for v in value))
                if field.endswith("consumers") or paths:
                    links.append({"path": rel, "selector": field, "raw": value,
                                  "metadata_link_not_discharge": True})
                elif isinstance(value, list) and (field != "retained_original_obligations" or rel.endswith("CONTRACT.json")):
                    require(field in mapped.get(rel, {}), "new retained scientific list is unmapped")
    return links


def validate_clock_return(graph, backlog):
    residue_task = next(task for task in backlog["tasks"] if task["id"] == "P9.RESIDUE")
    pin = residue_task["JT_original_evaporation_clock_return"]["acceptance"]
    require(digest(pin["path"]) == pin["sha256"], "evaporation-clock acceptance receipt changed")
    receipt = read(pin["path"])
    nodes = {node["id"]: node for node in graph["nodes"]}
    atom = nodes["A:" + CLOCK_ATOM]
    witness = nodes["W:" + CLOCK_ATOM]
    child = nodes[atom["id"] + ":RETURN"]
    next_witness = nodes[witness["id"] + ":NEXT"]
    edges = {(edge["from"], edge["to"]): edge for edge in graph["edges"]}
    pins = [pin, receipt["component"], receipt["independent_review"]]
    require(receipt["id"] == CLOCK_ATOM
            and receipt["status"] == "accepted_proved_original_payload_at_declared_semiclassical_JT_scope"
            and receipt["independent_review_verdict"] == "PASS"
            and receipt["original_required_payload_unchanged"] is True
            and all(digest(item["path"]) == item["sha256"] for item in pins),
            "original JT clock evidence incomplete")
    require(atom["statement"] == receipt["original_required_payload"]
            and atom["positive_discharged"] and atom["aor_status"] == "bridged"
            and atom["scope_id"] == witness["scope_id"] == CLOCK_SCOPE
            and atom["accepted_scope"] == receipt["scope"] and witness["evidence"] == pins
            and witness["availability"] == "accepted_scoped_evidence"
            and edges[(atom["id"], witness["id"])]["exact_payload_match"] is True,
            "evaporation-clock proof misplaced or promoted beyond its accepted model")
    require(receipt["legacy_quantum_source_and_consuming_row_matching"] == "unproved"
            and child["positive_discharged"] is False and child["aor_status"] == "nonclaim"
            and child["scope_id"] == CLOCK_SCOPE + ":distinct_source_matching"
            and edges[(witness["id"], child["id"])]["relation"] == "requires_distinct_source_matching"
            and next_witness["availability"] == "planned_not_proved"
            and next_witness["scope_id"] == child["scope_id"]
            and (child["id"], next_witness["id"]) in edges,
            "evaporation clock substituted for matching to a distinct source")


def validate(graph):
    require(graph["schema"] == "bh-original-residual-witness-graph-v1", "wrong graph schema")
    require(graph["milestone"] == "P9.RESIDUE", "wrong milestone")
    require(graph["full_goal_complete"] is False, "accounting cannot complete physical goal")
    require(graph["new_Lean_theorem_credit"] == 0, "graph is not a new Lean proof")
    require(graph["old_model_runs"] == graph["accepted_parent_rebuilds"] == 0,
            "accepted science must carry without replay")
    require(graph["accepted_parent_reviews_repeated"] is False, "duplicate parent review")
    require(graph["semantics"]["exactly_one_obligation_remains"] is False,
            "multiple original duties remain")
    require(graph["root_atoms"] == ["A:" + key for key in ROOT_KEYS], "original roots lost")
    backlog = read(BACKLOG)
    validate_clock_return(graph, backlog)
    tasks = {t["id"]: t for t in backlog["tasks"]}
    base = read(graph["carried_base_acceptance"])
    require(base["milestone"] == "P9.RESIDUE" and base["original_milestone_complete"],
            "original graph acceptance absent")
    critical_acceptance = read(CRITICAL_ACCEPTANCE)
    require(critical_acceptance["status"] == "accepted_proved_original_iid_critical_magnitude"
            and critical_acceptance["original_critical_magnitude_return_complete"]
            and critical_acceptance["checks_pass"]
            and critical_acceptance["independent_review_verdict"] == "accept_original_critical_magnitude_extension"
            and critical_acceptance["scope_id"] == POSITIVE["IID_CRITICAL_HIDDENNESS_MAGNITUDE"][1]
            and critical_acceptance["original_milestone_count_credit"] == 0
            and critical_acceptance["full_goal_complete"] is False,
            "new original native magnitude acceptance absent or wrong grade")
    require(digest(critical_acceptance["independent_review"]) == critical_acceptance["independent_review_sha256"],
            "critical mathematical review changed")
    passive = read(C5_PASSIVE_ACCEPTANCE)
    require(passive["status"] == "accepted_bounded_original_source_passive_history_obstruction_and_contextual_return"
            and passive["original_milestone_count_credit"] == passive["new_Lean_roots"] == 0
            and passive["full_goal_complete"] is False,
            "bounded original C5 passive-history acceptance missing")
    for field in ("independent_review", "new_written_return", "actual_source_check", "contract", "claim_map"):
        require(digest(passive[field]) == passive[field+"_sha256"], "C5 evidence changed: "+field)
    quantum = read(C5_QUANTUM_ACCEPTANCE)
    require(quantum["status"] == "accepted_original_source_quantum_port_optimum"
            and quantum["checks_pass"] and quantum["kernel_public_theorems"] == 40
            and quantum["independent_review_verdict"] == "accept_original_quantum_port_optimum_return"
            and quantum["whole_original_C5_complete"] is False and quantum["full_goal_complete"] is False,
            "original quantum-port optimum acceptance absent or overpromoted")
    for field in ("independent_review", "scoped_check", "public_umbrella_check", "contract", "claim_map", "new_exact_source_check"):
        require(digest(quantum[field]) == quantum[field+"_sha256"], "quantum evidence changed: "+field)
    wanted, positive = obligation_inventory(backlog)
    expected_links = metadata_inventory()
    require(graph["retained_metadata_links"] == expected_links,
            "retained consumer/source metadata links changed or missing")
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(len(nodes) == len(graph["nodes"]), "duplicate graph node")
    c5 = nodes["W:C5_ORIGINAL_CLASS_HISTORY"]["bounded_negative_return"]
    require(c5["acceptance"] == C5_PASSIVE_ACCEPTANCE
            and c5["acceptance_sha256"] == digest(C5_PASSIVE_ACCEPTANCE)
            and c5["scope"] == "original_cut2_each_input_binary_POVM_refinement_same_raw_map"
            and c5["joint_record_TV"] == c5["approximate_return_error_sum_lower"] == "1/4"
            and c5["passive_same_raw_map_required"] is True
            and c5["contextual_instrument_constructed"] is True
            and c5["excludes_contextual_common_spaces"] is False
            and c5["whole_original_C5_discharged"] is False
            and nodes["A:C5_ORIGINAL_CLASS_HISTORY"]["positive_discharged"] is False,
            "bounded C5 passive obstruction promoted beyond same-map scope")
    q5 = nodes["W:C5_QUANTUM_SCOPE_AND_ERRORS"]["bounded_quantum_return"]
    require(q5["acceptance"] == C5_QUANTUM_ACCEPTANCE
            and q5["acceptance_sha256"] == digest(C5_QUANTUM_ACCEPTANCE)
            and q5["scope"] == "original_cut2_each_phase_full_flagged_quantum_AB_same_B"
            and q5["maximum_BC_overlap"] == "5/8" and q5["minimum_BC_half_trace_error"] == "3/8"
            and q5["full_flagged_quantum_AB_required"] is True and q5["same_B_required"] is True
            and q5["flag_frequencies_suffice"] is False and q5["kernel_public_theorems"] == 40
            and q5["all_time_or_gravity_proved"] is False
            and q5["whole_original_C5_discharged"] is False
            and nodes["A:C5_QUANTUM_SCOPE_AND_ERRORS"]["positive_discharged"] is False,
            "original quantum optimum used on a weaker or broader port")
    require(all(n["kind"] in ("residual", "witness") for n in nodes.values()), "unknown node kind")
    sources = graph["source_hashes"]
    require(sources.get("scripts/build_residue_graph.py") == digest("scripts/build_residue_graph.py"),
            "builder source changed")
    for path, value in sources.items():
        require(digest(path) == value, "source hash differs: " + path)
    for snapshot in graph["input_snapshots"]:
        path = snapshot["path"]
        if "sha256" in snapshot:
            require(digest(path) == snapshot["sha256"], "input changed: " + path)
        else:
            retained = {k: v for k, v in tasks["P9.RESIDUE"].items() if k.startswith("retained_")}
            require(raw_hash(retained) == snapshot["semantic_sha256"], "retained backlog changed")
    require(({path for path, _ in wanted} | {SOURCE_MAP, CRITICAL_ACCEPTANCE, C5_PASSIVE_ACCEPTANCE, C5_QUANTUM_ACCEPTANCE} | {x["path"] for x in expected_links}) <= {s["path"] for s in graph["input_snapshots"]},
            "original input snapshot omitted")
    coverage = {}
    for entry in graph["coverage"]:
        key = (entry["path"], entry["selector"])
        require(key not in coverage, "duplicate coverage selector")
        coverage[key] = (entry["raw_sha256"], entry["atom"])
    for key, value in wanted.items():
        require(coverage.get(key) == value, "original obligation missing/changed: " + str(key))
    require(len(coverage) == len(wanted) + 5, "unexpected original coverage inventory")
    indexed = {}
    for node in nodes.values():
        if node["kind"] != "residual":
            continue
        require(node["aor_status"] in AOR, "diagnostic used as AOR status")
        require(node["original_requirements_waived"] is False, "original requirement waived")
        require(bool(node["owner"]) and bool(node["consumers"]), "owner/consumer absent")
        if "original_specs" not in node:
            require(node["positive_discharged"] is False, "unpaid outgoing return made positive")
            continue
        for original in node["original_specs"]:
            key = (original["path"], original["selector"])
            require(key not in indexed, "same original represented twice")
            indexed[key] = (raw_hash(original["raw"]), node["id"])
    require(indexed == coverage, "graph origins disagree with source-coverage table")

    adjacency, indegree = defaultdict(list), Counter()
    edge_keys = set()
    for edge in graph["edges"]:
        start, end = edge["from"], edge["to"]
        require(start in nodes and end in nodes, "edge endpoint absent")
        require(nodes[start]["kind"] != nodes[end]["kind"], "residual/witness alternation broken")
        require((start, end) not in edge_keys, "duplicate graph edge")
        edge_keys.add((start, end))
        require(edge.get("weaker_payload_pays_stronger_atom", False) is False,
                "weaker payload promoted to stronger return")
        require(edge.get("positive_discharge_inferred", False) is False,
                "grouping inferred a positive discharge")
        adjacency[start].append(end)
        indegree[end] += 1
    queue = deque(n for n in nodes if not indegree[n])
    count = 0
    while queue:
        start = queue.popleft()
        count += 1
        for end in adjacency[start]:
            indegree[end] -= 1
            if not indegree[end]:
                queue.append(end)
    require(count == len(nodes), "circular obligation graph")
    reachable, pending = set(), list(graph["root_atoms"])
    while pending:
        start = pending.pop()
        if start not in reachable:
            reachable.add(start)
            pending.extend(adjacency[start])
    require(reachable == set(nodes), "original proposal roots cannot reach every retained duty")
    edges = {(e["from"], e["to"]): e for e in graph["edges"]}
    for key, node in nodes.items():
        if node["kind"] != "residual" or "original_specs" not in node:
            continue
        name = node["key"]
        witness = nodes.get("W:" + name)
        require(witness is not None, "original atom lacks scoped evidence")
        authority = witness["authority"]
        task = tasks[authority["task"]]
        require(task["status"] in ("proved", "implemented", "verified_import"), "unaccepted authority")
        require(task["status"] == authority["ledger_status"] and task["acceptance"] == authority["criterion"],
                "authority no longer matches current accepted criterion")
        require(bool(authority["evidence"]), "accepted evidence absent")
        require(all(record["path"] in task["evidence"] for record in authority["evidence"]),
                "unrelated file substituted for accepted task evidence")
        for record in authority["evidence"] + witness.get("evidence", []):
            require(digest(record["path"]) == record["sha256"], "witness evidence changed")
        edge = edges.get((key, witness["id"]))
        require(edge is not None, "original atom lacks witness edge")
        is_positive = name in positive
        require(node["positive_discharged"] is is_positive, "unreviewed positive/scope change: " + name)
        require(edge["exact_payload_match"] is is_positive, "false exact payload match")
        require(witness["scope_id"] == node["scope_id"], "atom/witness scope disagreement")
        if node.get("terminal_outcome") == "regime_split":
            require(node["disposition"] == "accepted_terminal_regime_split" and
                    node["diagnostic"] == "accepted_terminal_evidence_with_scope_splits",
                    "accepted mixed terminal contents put back as unproved")
        if is_positive:
            expected_task, expected_scope = positive[name]
            require((authority["task"], node["scope_id"]) == (expected_task, expected_scope),
                    "positive uses a different source/consumer scope: " + name)
            require(witness["availability"] == "accepted_scoped_evidence", "planned evidence paid a claim")
            require(edge["relation"] == "discharges", "positive discharge relation missing")
        if name in ("IID_CRITICAL_HIDDENNESS_MAGNITUDE", "UNIFORMITY_HIDDENNESS_WINDOW_STRONGER_0",
                    "UNIFORMITY_HIDDENNESS_MAGNITUDE_REGIME_1", "HIDDENNESS_AT_SCALE"):
            require(CRITICAL_ACCEPTANCE in {x["path"] for x in authority["evidence"]},
                    "outside-window evidence substituted for new critical magnitude proof")
        if name == "IID_CRITICAL_HIDDENNESS_MAGNITUDE":
            require(node["aor_status"] == "probabilistic", "native limiting bound changed to finite zero/persistent budget")
        if not is_positive:
            require(node["aor_status"] in ("nonclaim", "blocked", "out_of_scope"),
                    "unpaid physical/stronger atom made zero or budgeted")
            require(edge["relation"] != "discharges", "partial witness paid original atom")
            child, planned = nodes.get(key + ":RETURN"), nodes.get(witness["id"] + ":NEXT")
            require(child is not None and planned is not None, "unpaid descendant/next attempt absent")
            require((witness["id"], child["id"]) in edges and (child["id"], planned["id"]) in edges,
                    "unpaid consuming edge removed")
            require(child["positive_discharged"] is False and planned["availability"] == "planned_not_proved",
                    "unproved descendant paid")
            require(child["owner"] == node["owner"] and child["consumers"] == node["consumers"],
                    "outgoing owner or consumer changed")
            require(planned["scope_id"] == child["scope_id"], "outgoing construction scope changed")
            require(isinstance(child["next_attempt"], str) and len(child["next_attempt"]) > 35,
                    "no concrete outgoing construction")
            require(planned["construction"] == child["next_attempt"], "next construction changed")
    for key in ["E_C2", "E_C4", "TEMPERATURE_ABSOLUTE_C4_MATCH", "LORENTZIAN_RETURN"]:
        require(nodes["A:" + key]["owner"] == "six-birds-qg-gr", "external owner lost")
        require(nodes["W:" + key]["availability"] == "availability_only_not_discharge",
                "upstream partial availability paid physical adapter")
    for key in ["ISLAND_EQUALS_TRUE_LAW", "REPLICA_FINITE_AND_ISLAND_ROW_COMPARISON",
                "SMOOTH_ORIGINAL_BINARY_QUANTUM_HISTORY"]:
        require(nodes["A:" + key]["diagnostic"] == "proved_negative_at_stated_scope",
                "known scoped obstruction changed into an open proof attempt")
    critical = nodes["A:IID_CRITICAL_HIDDENNESS_MAGNITUDE"]["original_specs"][0]["raw"]
    require(critical["whole_original_critical_window_atom"] == "zero"
            and critical["probabilistic_uniform_in_clock_vanishing_upper_proved"] is True
            and critical["accepted_critical_magnitude"] == CRITICAL_ACCEPTANCE
            and critical["accepted_critical_magnitude_sha256"] == digest(CRITICAL_ACCEPTANCE)
            and critical["numerical_hiddenness_tolerance_granted_for_critical_window"] is False,
            "native probabilistic grade changed or unproved physical tolerance granted")
    unknown = nodes["A:UNIFORM_UNKNOWN_ENCODING_DECODER"]
    require(unknown["disposition"] == "unasserted_scope_boundary" and
            nodes[unknown["id"] + ":RETURN"]["return_role"] == "only_if_the_unasserted_stronger_corollary_is_claimed",
            "unknown-encoding stronger quantifier turned into an unconditional obligation")
    return {"roots": len(ROOT_KEYS), "original_scope_records": len(indexed),
            "canonical_scope_records": sum("original_specs" in n for n in nodes.values()),
            "nodes": len(nodes), "edges": len(edges),
            "positive_at_exact_declared_scopes": len(positive),
            "unpaid_or_negative_original_scopes": sum("original_specs" in n and not n["positive_discharged"] for n in nodes.values()),
            "all_nodes_reachable": True, "acyclic": True,
            "retained_metadata_links": len(expected_links),
            "mathematical_scope_matching_proved_by_checker": False,
            "independent_scope_review_required": True}


def corruption_controls(graph):
    changes = []
    changes.append(("dropped_source_obligation", lambda g: g["coverage"].pop()))
    changes.append(("dropped_retained_atom", lambda g: g["nodes"].pop()))

    def node(g, ident):
        return next(n for n in g["nodes"] if n["id"] == ident)

    changes += [
        ("external_owner_reassigned", lambda g: node(g, "A:E_C4").update(owner="six-birds-black-holes")),
        ("planned_witness_pays_exact", lambda g: node(g, "W:EXACT_FINITE_CONDITIONAL").update(availability="planned_not_proved")),
        ("selected_MM_exact_claim", lambda g: node(g, "A:ISLAND_EQUALS_TRUE_LAW").update(positive_discharged=True)),
        ("MM_pays_original_iid_critical", lambda g: node(g, "A:IID_CRITICAL_HIDDENNESS_MAGNITUDE").update(scope_id="selected_MM_prior")),
        ("one_plus_one_pays_four_dimensions", lambda g: node(g, "A:SMOOTH_4D_STATE_TRANSVERSE_RECOGNITION").update(positive_discharged=True)),
        ("different_positive_scope", lambda g: node(g, "A:SCR_PRIOR_UNIFORMITY_MATCHING").update(scope_id="all_original_iid_probabilities")),
        ("missing_next_attempt", lambda g: node(g, "A:REPLICA_CONTINUUM_JT_EINSTEIN:RETURN").update(next_attempt="")),
        ("unpaid_return_declared_zero", lambda g: node(g, "A:E_C2:RETURN").update(positive_discharged=True)),
        ("approximate_becomes_exact", lambda g: node(g, "A:SELECTED_MM_APPROXIMATE").update(scope_id="exact_island_identity")),
        ("accounting_completes_physics", lambda g: g.update(full_goal_complete=True)),
        ("lower_bound_grants_upper_tolerance", lambda g: node(g, "A:IID_CRITICAL_HIDDENNESS_MAGNITUDE").update(aor_status="budgeted")),
        ("known_word_decoder_becomes_uniform_unknown", lambda g: node(g, "A:UNIFORM_UNKNOWN_ENCODING_DECODER").update(positive_discharged=True)),
        ("accepted_mixed_record_reopened", lambda g: node(g, "A:UNIFORMITY_COHERENT_DEPTH_REGIME_3").update(diagnostic="unknown_at_grade")),
        ("native_limit_becomes_finite_exact_zero", lambda g: node(g, "A:IID_CRITICAL_HIDDENNESS_MAGNITUDE").update(scope_id="finite_exact_zero_for_every_history")),
        ("passive_obstruction_bans_contextual_histories", lambda g: node(g, "W:C5_ORIGINAL_CLASS_HISTORY")["bounded_negative_return"].update(excludes_contextual_common_spaces=True)),
        ("passive_obstruction_loses_same_raw_map", lambda g: node(g, "W:C5_ORIGINAL_CLASS_HISTORY")["bounded_negative_return"].update(passive_same_raw_map_required=False)),
        ("flag_frequencies_pay_quantum_port", lambda g: node(g, "W:C5_QUANTUM_SCOPE_AND_ERRORS")["bounded_quantum_return"].update(flag_frequencies_suffice=True)),
        ("quantum_optimum_uses_two_B_copies", lambda g: node(g, "W:C5_QUANTUM_SCOPE_AND_ERRORS")["bounded_quantum_return"].update(same_B_required=False)),
    ]

    def remove_return(g):
        g["edges"] = [e for e in g["edges"] if not (e["from"] == "W:SMOOTH_INSERTED_TOTAL_STRESS" and e["to"].endswith(":RETURN"))]

    def weaker(g):
        g["edges"][0]["weaker_payload_pays_stronger_atom"] = True

    def cycle(g):
        g["edges"].append({"from": "W:SELECTED_MM_APPROXIMATE", "to": "A:ISLAND_EQUALS_TRUE_LAW",
                           "relation": "circular_source_selection"})

    def old_window(g):
        witness = node(g, "W:IID_CRITICAL_HIDDENNESS_MAGNITUDE")
        witness["authority"]["evidence"] = [r for r in witness["authority"]["evidence"]
                                             if r["path"] != CRITICAL_ACCEPTANCE]

    changes += [("missing_unpaid_consuming_edge", remove_return),
                ("weaker_payload_promoted", weaker), ("circular_source_selection", cycle),
                ("old_window_pays_new_magnitude", old_window)]
    results = []
    for name, change in changes:
        altered = deepcopy(graph)
        change(altered)
        try:
            validate(altered)
        except (ValueError, KeyError) as error:
            results.append({"control": name, "rejected": True, "reason": str(error)})
        else:
            raise ValueError("corruption accepted: " + name)
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--corruptions", action="store_true")
    args = parser.parse_args()
    graph = json.loads(GRAPH.read_text())
    result = validate(graph)
    controls = corruption_controls(graph) if args.corruptions else []
    receipt = {"schema": "bh-residual-graph-check-v1", "milestone": "P9.RESIDUE",
               "checks_pass": True, "graph": "closure/residue.json",
               "graph_sha256": digest("closure/residue.json"),
               "checker_sha256": digest("scripts/check_residue_graph.py"),
               "coverage": result, "corruptions": controls,
               "old_model_runs": 0, "accepted_parent_rebuilds": 0,
               "accepted_parent_reviews_repeated": False, "new_Lean_theorem_credit": 0,
               "full_goal_complete": False}
    rendered = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
