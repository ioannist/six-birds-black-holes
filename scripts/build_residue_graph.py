#!/usr/bin/env python3
"""Reconcile original obligations with accepted, scope-specific payloads.

The stored matches below are mathematical judgments, checked at acceptance;
this builder does not infer them from theorem names or prove applicability.
Unchanged parent proofs/models are never executed here.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "closure/residue.json"
BACKLOG = "docs/plans/THEORY_BACKLOG.json"
PROPOSAL = "proposal_black_holes_six_birds/FINAL_PROPOSAL.md"
SOURCE_MAP = "closure/residue/SOURCE_MAP.json"
CRITICAL_ACCEPTANCE = "review/execution/P9_AUDIT_CRITICAL_HIDDENNESS_ACCEPTANCE_v01.json"
C5_PASSIVE_ACCEPTANCE = "review/execution/P9_AUDIT_C5_PASSIVE_HISTORY_ACCEPTANCE_v01.json"
C5_QUANTUM_ACCEPTANCE = "review/execution/P9_AUDIT_C5_QUANTUM_PORT_OPTIMUM_ACCEPTANCE_v01.json"
CLOCK_ATOM = "REPLICA_PHYSICAL_EVAPORATION_CLOCK"
CLOCK_SCOPE = "original_transparent_JT_semiclassical_source_clock_and_retained_CAR"


def sha(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def canon(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def slug(value):
    return re.sub(r"[^A-Z0-9]+", "_", value.upper()).strip("_")


ROOT_ATOMS = {
    "LORENTZIAN_RETURN": ("Continuum Lorentzian/causal return on the actual BH three-patch cover and capacities, with stationary and evaporating regimes distinguished.", "six-birds-qg-gr", "3.5 row1; Dictionary3.3(1)"),
    "HIDDENNESS_AT_SCALE": ("Original hiddenness target at its actual source/catalog/readout and scale, including the critical-window magnitude and required upper tolerance.", "six-birds-black-holes", "3.5 row2;2.2"),
    "ISLAND_EQUALS_TRUE_LAW": ("Exact island law on the actual supported rows of a matched gravitational source, with continuation/concentration; approximate selected-source return is a distinct payload.", "six-birds-black-holes", "3.5 row3;2.4;3.4"),
    "RECOVERY_AND_ACCESS": ("Actual classical/coherent recovery, native budget boundary and the separately certified broad joint-access formulation, with original source/class/clock matching.", "six-birds-black-holes", "3.5 row4;1.4;1.5C5"),
    "SMOOTHNESS_THRESHOLD": ("Actual outgoing/interior correlation threshold from a matched gravitational source and compatible instrument, including any asserted physical observer return.", "six-birds-black-holes", "3.5 row5;3.2(2e)"),
    "HAWKING_TEMPERATURE": ("Matched Hawking-temperature sign, absolute normalization and first law with work terms; branch, reference entropy, source and units all retained.", "six-birds-black-holes", "3.5 row6;2.1"),
    "F36_CURVATURE_COMPLETION": ("Matching quantum witness, curvature-readout map and capacity-limit estimate at the physical consuming source; no finite-curvature repair inferred.", "six-birds-black-holes", "3.5 row7;2.3(iii)"),
    "SINGULARITY_SELF_CARRIAGE": ("Physical loss of geometric self-carriage with calibrated exit-time return at the actual observer/source/protocol; a focusing inequality alone is insufficient.", "six-birds-black-holes", "3.5 row8;2.3"),
    "PHYSICAL_BMS_IDENTIFICATION": ("Physical BMS identification with actual edge dynamics/source/observer, greybody action and entropy-production statement at the claimed limiting scale.", "six-birds-black-holes", "3.5 row9;2.5"),
    "T5_RECOVERY_RESIDUAL": ("Theorem B recovery/linear-residual bridge on its declared actual encoded relative tangent families; scalar-output repair and operational access currencies stay separate.", "six-birds-black-holes", "3.5 row10;1.4B3"),
}

# Concrete next constructions, not new hypotheses counted as proofs.
NEXT = {
    "thermal": "Construct an open-interval physical source map to shell mass/area/entropy, prove global curve and energy/entropy-unit/reference identities, then apply Norm.PhysicalCurve.actual_source_curve_return; finite samples cannot determine the physical derivative.",
    "c4": "After actual V2.C4.DICTIONARY delivery, pin its proof/assumptions and construct the BH shell entropy/area/energy-unit/reference adapter; apply the accepted normalization only on the identified branch/curve.",
    "c2": "After actual V2.C2.CONSUMPTION delivery, pin its proof and match U_ext/U_infall/U_rad, capacities, topology and parameters. Prove stationary and evaporating returns separately; a joint negative needs a marginal obstruction or an every-candidate lift.",
    "singularity": "Fix one physical observer/probe policy on the stationary EF sampler, construct its source/readout/cost map to H9 and the normalized affine timestamp, and prove admissibility/errors; treat global/evaporating extension as a separate map.",
    "normal": "Specify the required original spatial algebra/protocol and normality. Apply the stored source-escape obstruction there; if a normal target is required, construct an alternative normalized source preserving the capacity/curvature/witness payload rather than renaming the singular state normal.",
    "focus": "Discretize an independently given inward congruence to an actual coarse stochastic kernel, calculate its Dobrushin coefficient and strict contraction gate, and return the crowding estimate to the H9 acquisition clock.",
    "indirect": "Define occurrence-level production dependencies, lifetime weights and explicit renewal bounds; prove a weighted longest-path lifetime bound on the finite DAG, then instantiate the rules or give the regeneration-cycle counterexample.",
    "interior": "At one declared old-hole intermediate cut, identify the actual encoding and physical readout/resource class with the accepted six-lane record/channel maps; prove the isometry, partial-trace and record-capacity returns separately.",
    "island": "Construct an actual intermediate logical-code/access square and geometric region, prove its radiation/recovery map commutes, then identify its Page/kernel/replica clock. The terminal inverse does not identify an intermediate island.",
    "cech": "Construct the actual observer/overlap outcome-value maps and explicit positive AR01 conditioning, prove naturality and the physical access interpretation, and retain the separate support-relative restriction counterexample.",
    "sweep": "Specify one physically charged complete causal decoder source and all future-readable memory, embed it in the mandatory P;D retained phase, and calibrate the geometric prices before consuming the proved bottleneck memory bound.",
    "c5": "Freeze the actual time-indexed full J_D, binary/fine instrument and whole-record semantics. Prove a common-history/no-joint-record theorem or construct its counterexample, preserving the product-X disturbance and cut3 shortcut controls.",
    "quantum": "For the consuming source/time/class, construct the full selected quantum-output Choi maps with Ref and AB poststate retained; prove the same-history fidelity/compatibility bound. Classical label cells and a separate hardness bound do not pay it.",
    "replica": "Specify the interacting JT-plus-matter UV seam regulator/completion, its normalized mixed-time contour observables and a uniform saddle/continuation remainder; coupled-SYK is a separately declared regulated model, not the continuum return.",
    "evaporation": "Construct one retained dynamical source with an actual outgoing radiation/extraction channel and calibrated observation/physical clock; prove the current/next source map rather than revealing a static external reference or changing species count.",
    "source": "Use the accepted MM/frame/native Gamma_scr and same-model finite adapters at their actual scope; construct its physical dynamical/observer/clock recognition. A future full Gamma_wedge additionally needs its own independence/exposure and matching; do not retry the refuted exact MM row claim.",
    "hardness": "For the actual source and fixed positive tolerance, prove a same-channel small-tube escape estimate that pays the full finite native-code union, with cap/width and source-length dependence; no rate follows from design or mere CPTP existence.",
    "critical": "Use the actual Haar purity mean including its Page-window deficit, prove a fixed-j gap from half-bin ties for its integer cut offsets, and earn a higher centered-moment relative-purity bound strong enough to pay all clocks/full catalogue. Transfer it through the ACTUAL iid native higher-design error; the selected MM prior does not discharge this original iid target.",
    "family": "Define the independently specified growing probability law for this held-out family and its register/clock/readout coupling, then prove the target estimate or scoped counterexample; frozen finite forecasts are not an asymptotic theorem.",
    "smooth": "Construct the actual coupled formation/endpoint and derived ray/source map, retaining the computed constrained-source failures and the complete inserted controller/guide/receiver stress; then prove the finite readout/clock return.",
    "hardware": "Choose one finite-speed material receiver/guide/control realization, derive preparation/storage/launch/native/readout errors and full apparatus costs, and return them to the global cap+n/error/deadline ledger.",
    "field": "Construct the actual radiation algebra capture/storage/release and entropy-margin map for the claimed source regime; for a 4D claim derive the changed radial/transverse covariance and propagator before transferring finite-port estimates.",
    "observer": "Apply the proved class/cost map to one actual observer ceiling, port-access pattern and analysis event, paying private Bell banks, global cap+n reads and early-only communication/deadline constraints.",
    "bms": "Match the constructed spherical edge action to actual charges/news/dynamics and the observer/scattering source; independently construct any claimed normalized continuum stationary probability and entropy-production limit.",
    "profiles": "At the explicitly declared original source (primary Clifford or iid native as appropriate), declare the requested diary/formation scaling and original clock/readout, then prove its budget/saturation/joint-time distribution with finite-size failure and a return at the claimed normalization. Preserve the accepted parity and cheap-classical counterexamples.",
    "margins": "On the actual source and current-law marginal, retain the regularization baseline and conditional Shannon term, and prove a uniform upper error before granting a tolerance; derive any strengthened margin in its declared n/eta/source regime.",
    "recovery": "Use the accepted actual native recovery minima and normalized-time profiles at their declared scopes; freeze the broader consuming source/class/clock and joint-access target, then construct its matching classical or full-quantum-output/resource certificate.",
    "linear": "Use the proved relative-HS encoded and diagonal tangent-family recovery/residual bridge. Before extending it, specify the new actual source/tangent/probe/metric and prove the physical partial-trace and null-legality identities, retaining the general-CPTP countercontrols.",
    "optional_api": "Continue using the accepted own XiCore/encoded-tangent construction. No import is needed by that proof; only if a future consumer needs the optional shared interface, pin its actual exported theorem and prove the new local applicability adapter.",
    "external": "Keep BOTH E.C2 and E.C4: after actual delivery, separately match the causal patch/capacity/topology/stationary-or-evaporating source and the absolute area/entropy/energy-unit/reference coefficient. Partial availability is not either consuming theorem.",
    "hawking": "Specify the actual gravitational/Hawking emitted-mode state and independently fixed Hamiltonian; derive its canonical Gibbs/number-package and clock match with errors before consuming the finite thermal-packaging theorem.",
    "description": "Construct a physically realizable instrument or estimation protocol for the asserted sampled mixed-output claim, and prove its probability/error/resource return to the exact density-description chart; a faithful symbolic chart does not supply one-shot state discrimination.",
    "unknown_encoding": "If this stronger corollary is asserted, fix the unavailable-encoding ensemble/information pattern and construct one source-independent decoder or prove an obstruction. Separate calibration for each known word does not meet that quantifier.",
}


def category(name, text=""):
    # Route by the named obligation, not incidental words in its prose:
    # 'coefficient presheaf', 'absolute deficit' and 'normalized probability'
    # must not become C4 or normal-state requests.
    direct = {
        "LORENTZIAN_RETURN": "c2", "E_C2": "c2", "E_C4": "c4",
        "TEMPERATURE_ABSOLUTE_C4_MATCH": "c4", "E_ADEQUACY_API": "optional_api",
        "E_WITNESS_API": "normal", "HIDDENNESS_AT_SCALE": "critical",
        "IID_CRITICAL_HIDDENNESS_MAGNITUDE": "critical", "RECOVERY_AND_ACCESS": "recovery",
        "T5_RECOVERY_RESIDUAL": "linear", "SMOOTHNESS_THRESHOLD": "smooth",
        "HAWKING_TEMPERATURE": "thermal", "PHYSICAL_BMS_IDENTIFICATION": "bms",
        "THERMAL_HAWKING_RECOGNITION": "hawking", "THERMAL_DESCRIPTION_ACCESS": "description",
        "RESULT_CLOSURE_WITNESS_RETURN_0": "singularity",
        "RESULT_CLOSURE_WITNESS_RETURN_1": "singularity",
        "RESULT_CLOSURE_WITNESS_RETURN_2": "normal",
        "RESULT_CLOSURE_WITNESS_RETURN_3": "source",
        "RESULT_BRIDGES_SOFT_HAIR_GREYBODY_1": "smooth",
        "RESULT_BRIDGES_SOFT_HAIR_GREYBODY_2": "external",
        "RESULT_BRIDGES_SINGULARITY_CURVATURE_1": "smooth",
        "RESULT_BRIDGES_SINGULARITY_CURVATURE_2": "c2",
        "RESULT_BRIDGES_TEMPERATURE_FIRST_LAW_0": "c4",
        "RESULT_BRIDGES_TEMPERATURE_NORMALIZATION_0": "c4",
        "RESULT_BRIDGES_TEMPERATURE_SHELLS_2": "c4",
        "RESULT_BRIDGES_TEMPERATURE_SIGN_1": "c4",
        "UNIFORMITY_BUDGET_PROFILES_STRONGER_2": "hardness",
    }
    if name in direct:
        return direct[name]
    s = name.upper()
    for needles, result in [
        (("CECH",), "cech"),
        (("C5_QUANTUM",), "quantum"),
        (("C5", "BINARY_QUANTUM_HISTORY"), "c5"),
        (("HIDDENNESS",), "critical"),
        (("JT_EINSTEIN", "CONTINUUM_JT"), "replica"),
        (("EVAPORATION_CLOCK",), "evaporation"),
        (("SOURCE_SELECTION", "SOURCE_INDEPENDENCE", "SELECTED_CLOSURE", "PHYSICAL_DYNAMICS", "EXACT_WEDGE"), "source"),
        (("INDIRECT_DEPENDENCY",), "indirect"),
        (("FOCUSING_CROWDING",), "focus"),
        (("QUANTUM_WITNESS",), "normal"),
        (("HARDNESS", "DEPTH"), "hardness"),
        (("REGULARIZED_MARGINS",), "margins"),
        (("UNIFORMITY_SATURATION", "UNIFORMITY_BUDGET", "UNIFORMITY_JOINT"), "profiles"),
        (("THERMAL", "TEMPERATURE", "FIRST_LAW"), "thermal"),
        (("T8", "SWEEP"), "sweep"),
        (("INTERIOR_PHYSICAL",), "interior"),
        (("ISLAND_CODE",), "island"),
        (("MATERIAL", "HARDWARE"), "hardware"),
        (("WHOLE_FIELD", "4D_STATE", "TRANSVERSE"), "field"),
        (("OBSERVER_RESOURCE",), "observer"),
        (("SOFT_HAIR", "BMS", "GREYBODY"), "bms"),
        (("SINGULAR", "CURVATURE", "CALIBRATION", "EXIT_LIMIT", "F36"), "singularity"),
        (("SMOOTH", "STRESS", "FORMATION_ENDPOINT"), "smooth"),
    ]:
        if any(n in s for n in needles):
            return result
    return "source"


def inventories():
    b = json.loads((ROOT/BACKLOG).read_text())
    tasks = {t["id"]: t for t in b["tasks"]}
    residual_task = tasks["P9.RESIDUE"]
    specs, inputs = {}, []
    critical = json.loads((ROOT/CRITICAL_ACCEPTANCE).read_text())
    assert critical["status"] == "accepted_proved_original_iid_critical_magnitude"
    assert critical["independent_review_verdict"] == "accept_original_critical_magnitude_extension"
    assert critical["original_critical_magnitude_return_complete"] and critical["checks_pass"]
    inputs.append({"path": CRITICAL_ACCEPTANCE, "sha256": sha(CRITICAL_ACCEPTANCE)})
    passive = json.loads((ROOT/C5_PASSIVE_ACCEPTANCE).read_text())
    assert passive["status"] == "accepted_bounded_original_source_passive_history_obstruction_and_contextual_return"
    assert passive["original_milestone_count_credit"] == 0 and not passive["full_goal_complete"]
    inputs.append({"path": C5_PASSIVE_ACCEPTANCE, "sha256": sha(C5_PASSIVE_ACCEPTANCE)})
    for field in ("independent_review", "new_written_return", "actual_source_check", "contract", "claim_map"):
        path = passive[field]
        assert sha(path) == passive[field+"_sha256"], path
        inputs.append({"path": path, "sha256": sha(path)})
    quantum = json.loads((ROOT/C5_QUANTUM_ACCEPTANCE).read_text())
    assert quantum["status"] == "accepted_original_source_quantum_port_optimum"
    assert quantum["checks_pass"] and quantum["kernel_public_theorems"] == 40
    assert not quantum["whole_original_C5_complete"] and not quantum["full_goal_complete"]
    inputs.append({"path": C5_QUANTUM_ACCEPTANCE, "sha256": sha(C5_QUANTUM_ACCEPTANCE)})
    for field in ("independent_review", "scoped_check", "public_umbrella_check", "contract", "claim_map", "new_exact_source_check"):
        path = quantum[field]
        assert sha(path) == quantum[field+"_sha256"], path
        inputs.append({"path": path, "sha256": sha(path)})

    def add(key, statement, path, selector, raw, **extra):
        spec = specs.setdefault(key, {"id": key, "statement": statement,
                                     "owner": "six-birds-black-holes", "origins": []})
        spec["origins"].append({"path": path, "selector": selector, "raw": raw})
        for k, v in extra.items():
            if v and (k not in spec or k == "owner"):
                spec[k] = v

    selected = {k: residual_task.get(k, []) for k in residual_task if k.startswith("retained_")}
    inputs.append({"path": BACKLOG, "selector": "P9.RESIDUE.retained_*",
                   "semantic_sha256": hashlib.sha256(canon(selected).encode()).hexdigest()})
    bare_origins = []
    for k, values in selected.items():
        for i, value in enumerate(values):
            if isinstance(value, str):
                name, _, statement = value.partition(":")
                if not statement:  # Keep this origin after expanding its definition.
                    bare_origins.append((name, k, i, value))
                    continue
                add(name, statement.strip(), BACKLOG, f"P9.RESIDUE.{k}/{i}", value)
            elif isinstance(value, dict):
                add(value["id"], value.get("required_payload", value.get("target", value["id"])),
                    BACKLOG, f"P9.RESIDUE.{k}/{i}", value,
                    next_attempt=value.get("next_construction"), owner=value.get("owner"),
                    consumers=value.get("consumers"), imported_status=value.get("status"))

    retained = ["bridges/replica/gravitational_return/RETAINED_OBLIGATIONS.json",
                "closure/scrambling_source/RETAINED_OBLIGATIONS.json",
                "closure/smoothness_adapter/RETAINED_OBLIGATIONS.json"]
    for path in retained:
        x = json.loads((ROOT/path).read_text())
        inputs.append({"path": path, "sha256": sha(path)})
        for i, a in enumerate(x["atoms"]):
            add(a["id"], a.get("required_payload", a.get("target")), path, f"atoms/{i}", a,
                next_attempt=a.get("next_construction"), consumers=a.get("consumers"),
                imported_status=a.get("status"))

    for name, field, i, raw in bare_origins:
        assert name in specs, (name, "retained ID has no definition")
        add(name, specs[name]["statement"], BACKLOG,
            f"P9.RESIDUE.{field}/{i}", raw)

    # Every retained result-level outgoing obligation is preserved, including
    # historical 'unproved' entries now discharged by later SAME-scope proofs.
    files = sorted([*(ROOT/"bridges").rglob("RESULTS.json"),
                    *(ROOT/"closure").rglob("RESULTS.json")])
    for rel in files:
        rel = rel.relative_to(ROOT)
        path = str(rel)
        x = json.loads((ROOT/path).read_text())
        values = x.get("retained_original_obligations")
        if not isinstance(values, list):
            continue  # A path-valued field is already covered by its source.
        inputs.append({"path": path, "sha256": sha(path)})
        for i, a in enumerate(values):
            if isinstance(a, str):
                statement, consumer, status = a, "P9.RESIDUE/P9.AUDIT", "unproved"
            else:
                statement, consumer = a["obligation"], a.get("consumer", "P9.RESIDUE/P9.AUDIT")
                status = a.get("status", "unproved")
            key = "RESULT_"+slug(str(rel.parent))+"_"+str(i)
            add(key, statement, path, f"retained_original_obligations/{i}", a,
                consumers=[consumer], imported_status=status)

    # Later acceptance packets also preserve literal aliases in other retained
    # fields. The manual map is a reviewed scope judgment, never inferred from
    # a similar theorem name. Broad conjunctions get their own unpaid record.
    source_map = json.loads((ROOT/SOURCE_MAP).read_text())
    inputs.append({"path": SOURCE_MAP, "sha256": sha(SOURCE_MAP)})
    for path, fields in source_map["fields"].items():
        x = json.loads((ROOT/path).read_text())
        inputs.append({"path": path, "sha256": sha(path)})
        for field, names in fields.items():
            values = x[field]
            assert len(values) == len(names), (path, field, "retained list changed")
            for i, (name, raw) in enumerate(zip(names, values)):
                policy = source_map["policy"].get(name, {})
                add(name, specs.get(name, {}).get("statement", raw), path,
                    f"{field}/{i}", raw, **policy,
                    consumers=["P9.EXACT", "P9.APPROX", "P9.RESIDUE", "P9.AUDIT"])
    metadata = retained_metadata_links(source_map)
    known_paths = {x["path"] for x in inputs}
    for link in metadata:
        if link["path"] not in known_paths:
            inputs.append({"path": link["path"], "sha256": sha(link["path"])})
            known_paths.add(link["path"])

    path = "bridges/uniformity/terminal_evidence.json"
    terminal = json.loads((ROOT/path).read_text())
    inputs.append({"path": path, "sha256": sha(path)})
    for i, a in enumerate(terminal["targets"]):
        add("UNIFORMITY_"+slug(a["id"]), "The tested original "+a["id"]+" target at the source/regimes explicitly recorded in its terminal certificate.",
            path, f"targets/{i}", a, terminal_outcome=a["terminal_outcome"],
            consumers=["P9.EXACT", "P9.APPROX", "P9.RESIDUE"])
        for j, text in enumerate(a.get("stronger_residuals", [])):
            add("UNIFORMITY_"+slug(a["id"])+"_STRONGER_"+str(j), text, path,
                f"targets/{i}/stronger_residuals/{j}", text)
        for j, regime in enumerate(a.get("regimes", [])):
            add("UNIFORMITY_"+slug(a["id"])+"_REGIME_"+str(j),
                "The original "+a["id"]+" target on the declared regime: "+regime["domain"],
                path, f"targets/{i}/regimes/{j}", regime,
                terminal_outcome=regime["outcome"],
                next_attempt=regime.get("next_attempt"),
                uniformity_target=a["id"])
    for i, family in enumerate(terminal["finite_only_source_extensions"]):
        for j, target in enumerate(family["target_ids"]):
            add("HELDOUT_"+slug(family["family"])+"_"+slug(target),
                f"Growing-family {target} for the separate finite-only {family['family']} source.",
                path, f"finite_only_source_extensions/{i}/target_ids/{j}", target,
                next_attempt=family["next_attempt"], category="family")
    add("IID_CRITICAL_HIDDENNESS_MAGNITUDE", "Absolute limiting original iid-native critical-window hiddenness, with a proved upper tolerance and any asserted positive lower limit separately earned.",
        path, "hiddenness_seven_state_record", terminal["hiddenness_seven_state_record"],
        next_attempt=terminal["hiddenness_seven_state_record"]["next_executable_attempt"],
        consumers=["P9.RESIDUE", "P9.AUDIT"])
    path = "bridges/uniformity/depth/RESULTS.json"
    depth = json.loads((ROOT/path).read_text())
    inputs.append({"path": path, "sha256": sha(path)})
    for i, a in enumerate(depth["residual_targets"]):
        add("DEPTH_STRONGER_"+str(i), a["target"], path, f"residual_targets/{i}", a,
            next_attempt=a["next_obligation"], category="hardness")

    section = (ROOT/PROPOSAL).read_text().split("### 3.5 ", 1)[1].split("### 3.6 ", 1)[0]
    rows = [line for line in section.splitlines() if line.startswith("| ")][1:]
    assert len(rows) == len(ROOT_ATOMS), "Original proposal residual table changed"
    for i, (key, (statement, owner, reference)) in enumerate(ROOT_ATOMS.items()):
        add(key, statement, PROPOSAL, f"3.5/table/row/{i}", rows[i],
            owner=owner, original_reference=reference)
        specs[key]["owner"] = owner
        specs[key]["proposal_root"] = True
    inputs.append({"path": PROPOSAL, "sha256": sha(PROPOSAL)})

    for e in b["external_dependencies"]:
        key = e["id"].replace(".", "_")
        add(key, e["target"], BACKLOG, "external_dependencies/"+e["id"], e,
            owner=e["owner"], consumers=e["consumer"], external_id=e["id"])
        specs[key]["owner"] = e["owner"]
    for name, task, statement in [
        ("DECLARED_LAYER", "P9.LAYER", "Formed source-independent finite exterior class, lawfulness/saturation/strictness and actual native chronology return."),
        ("SELECTED_MM_APPROXIMATE", "P9.APPROX", "Selected MM/frame/native source's actual quantitative approximate closure, paid recovery/receiver and nonempty common event."),
        ("EXACT_FINITE_CONDITIONAL", "P9.EXACT", "Finite exact conditional theorem under its explicit statistical row premise, supported uniqueness and genuine separate original instance."),
        ("F36_DECLARED_P43", "P7.CURVATURE", "Full typed P43 stationary EF quantum/capacity/curvature/F36 extended-boundary payload on its declared source."),
        ("SOURCE_SELECTION_DECLARED", "P9.INDEPENDENCE", "Selected full Gamma_scr exposure and A and X and notGamma independence at the actual declared-model/common-A scope."),
    ]:
        add(name, statement, BACKLOG, "tasks/"+task, {"task": task, "statement": statement}, paid_task=task)
    return b, tasks, specs, inputs, metadata


def retained_metadata_links(source_map):
    links = []
    for base in ("bridges", "closure"):
        files = sorted([*(ROOT/base).rglob("RESULTS.json"), *(ROOT/base).rglob("CONTRACT.json")])
        for p in files:
            path = str(p.relative_to(ROOT))
            for field, value in json.loads(p.read_text()).items():
                if not field.startswith(("retained_", "unvalued_", "remaining_original_obligations")):
                    continue
                is_reference = isinstance(value, str) and value.endswith(".json")
                is_reference_list = isinstance(value, list) and value and all(isinstance(v, str) and v.endswith(".json") for v in value)
                if field.endswith("consumers") or is_reference or is_reference_list:
                    links.append({"path": path, "selector": field, "raw": value,
                                  "metadata_link_not_discharge": True})
                elif isinstance(value, list) and (field != "retained_original_obligations" or path.endswith("CONTRACT.json")):
                    assert field in source_map["fields"].get(path, {}), (path, field, "unmapped retained scientific list")
    return links


# Exact or scoped positive payloads. Scope and original requirements stay
# visible; this table does NOT promote the stronger physical descendants.
PAID = {
    "IID_CRITICAL_HIDDENNESS_MAGNITUDE": ("P6.HIDDENNESS", "probabilistic", "original_iid_fixed_m_j_absolute_all_clock_vanishing_in_probability"),
    "SCR_PRIOR_UNIFORMITY_MATCHING": ("P9.APPROX", "zero", "selected_MM_m1k0_matched_certificates"),
    "SCR_SMOOTHNESS_INPUT": ("P9.APPROX", "bridged", "selected_MM_prescribed_1plus1_finite_receiver"),
    "SCR_LOGICAL_SOURCE_INDEPENDENCE": ("P9.INDEPENDENCE", "zero", "selected_full_Gamma_scr_common_A_finite_variant"),
    "REPLICA_FINITE_AND_ISLAND_ROW_COMPARISON": ("P6.WEDGE_SOURCE", "nonclaim", "matched_declared_MM_comparison_scoped_counterexample"),
    "T5_RECOVERY_RESIDUAL": ("P2.BRIDGE", "bridged", "primary_relative_encoded_HS_and_diagonal_tangent_families"),
    "DECLARED_LAYER": ("P9.LAYER", "zero", "full_declared_finite_layer"),
    "SELECTED_MM_APPROXIMATE": ("P9.APPROX", "probabilistic", "actual_selected_MM_prior_nearest_up_known_program"),
    "EXACT_FINITE_CONDITIONAL": ("P9.EXACT", "zero", "explicit_conditional_statement_and_separate_exact_finite_witness"),
    "F36_DECLARED_P43": ("P7.CURVATURE", "bridged", "actual_stationary_EF_P43_extended_curvature"),
    "SOURCE_SELECTION_DECLARED": ("P9.INDEPENDENCE", "selected", "selected_MM_frame_Gamma_scr_and_common_A_countermodel"),
    "E_WITNESS_API": ("P6.WITNESS_INSTANCE", "bridged", "actually_vendored_GenericCompactWitness_and_BH_fixed_pool_payload"),
}

# Stale outgoing statements whose EXACT declared consumer has since landed.
LATER_PAID = {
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


def related_task(name, spec):
    if name in PAID:
        return PAID[name][0]
    if name in LATER_PAID:
        return LATER_PAID[name]
    if name == "SINGULARITY_QUANTUM_WITNESS_RETURN":
        return "P7.CURVATURE"
    if name == "SMOOTH_SELECTED_CLOSURE_SOURCE_MATCH":
        return "P9.APPROX"
    if spec.get("witness_task"):
        return spec["witness_task"]
    cat = spec.get("category", category(name, spec["statement"]))
    return {"thermal": "P7.FIRST_LAW", "c4": "P7.TEMP_NORM", "c2": "P7.CALIBRATION",
            "critical": "P6.HIDDENNESS", "replica": "P6.REPLICA", "evaporation": "P6.SCR_SOURCE",
            "source": "P9.INDEPENDENCE", "indirect": "P7.LIFETIME", "focus": "P7.LIFETIME",
            "normal": "P6.WITNESS_INSTANCE", "hardness": "P6.DEPTH", "c5": "P3.F37",
            "quantum": "P3.QUANTUM_ACCESS", "cech": "P4.T5_CECH", "sweep": "P4.T8_SWEEP",
            "interior": "P4.T7_LINEAR", "island": "P4.T5_GROWTH", "hardware": "P9.SMOOTHNESS",
            "field": "P9.SMOOTHNESS", "observer": "P9.SMOOTHNESS", "bms": "P8.BMS",
            "singularity": "P7.CURVATURE", "smooth": "P9.SMOOTHNESS", "family": "P5.SCORE",
            "profiles": "P6.PROFILES", "margins": "P6.MARGINS", "recovery": "P2.BUDGETS",
            "linear": "P2.BRIDGE", "optional_api": "P2.TANGENT", "external": "P8.GREYBODY",
            "hawking": "P4.T4_PACKAGING", "description": "P4.T4_PACKAGING",
            "unknown_encoding": "P9.APPROX"}[cat]


def authority(tasks, key):
    task = tasks[key]
    assert task["status"] in ("proved", "verified_import", "implemented"), key
    accepted = [p for p in task["evidence"] if "ACCEPTANCE" in p.upper()]
    # Old finite milestones have accepted source/audit/review tuples rather
    # than a new-style root acceptance filename. Preserve their actual ledger.
    paths = accepted[-2:] or task["evidence"][-2:]
    assert paths
    return {"task": key, "ledger_status": task["status"], "criterion": task["acceptance"],
            "evidence": [{"path": p, "sha256": sha(p)} for p in paths],
            "reuse": "Accepted evidence and scope; no proof/model/review replay."}


def disposition(name, spec):
    if name in PAID:
        task, status, scope = PAID[name]
        negative = name == "REPLICA_FINITE_AND_ISLAND_ROW_COMPARISON"
        return dict(task=task, aor_status=status, scope=scope, positive_discharged=not negative,
                    disposition="scoped_counterexample" if negative else "proved_at_declared_scope")
    if name in LATER_PAID:
        return dict(task=LATER_PAID[name], aor_status="bridged", scope="exact_later_declared_consumer",
                    positive_discharged=True, disposition="later_same_scope_consumer_paid")
    if name == "SMOOTH_ORIGINAL_BINARY_QUANTUM_HISTORY":
        return dict(task="P9.SMOOTHNESS", aor_status="nonclaim", scope="stated_ownership_and_times",
                    positive_discharged=False, disposition="proved_scoped_history_obstruction")
    if name in ("LORENTZIAN_RETURN", "E_C2"):
        return dict(task="P7.CALIBRATION", aor_status="nonclaim", scope="physical_BH_causal_capacity_consumer",
                    positive_discharged=False, disposition="waiting_external")
    if name in ("E_C4", "TEMPERATURE_ABSOLUTE_C4_MATCH"):
        return dict(task="P7.TEMP_NORM", aor_status="blocked", scope="absolute_coefficient_actual_source_units",
                    positive_discharged=False, disposition="waiting_external")
    if name == "ISLAND_EQUALS_TRUE_LAW":
        return dict(task="P9.EXACT", aor_status="nonclaim", scope="selected_MM_bare_source_exact_rows",
                    positive_discharged=False, disposition="refuted_for_selected_source")
    if name == "HIDDENNESS_AT_SCALE":
        return dict(task="P6.HIDDENNESS", aor_status="nonclaim",
                    scope="original_native_magnitude_paid_unmatched_stronger_consumers_open",
                    positive_discharged=False, disposition="original_native_magnitude_paid_stronger_returns_open")
    if spec.get("negative_scope"):
        return dict(task=related_task(name, spec), aor_status="nonclaim",
                    scope=spec["negative_scope"], positive_discharged=False,
                    disposition=spec["negative_scope"])
    if spec.get("imported_status") == "not_claimed" or "scope_boundary" in spec.get("consumers", []):
        return dict(task=related_task(name, spec), aor_status="nonclaim", scope="explicit_unasserted_stronger_scope",
                    positive_discharged=False, disposition="unasserted_scope_boundary")
    if name == "E_ADEQUACY_API":
        return dict(task="P2.TANGENT", aor_status="nonclaim", scope="optional_upstream_API_not_used_as_BH_proof",
                    positive_discharged=False, disposition="own_XiCore_construction_used_instead")
    if name.startswith("UNIFORMITY_") and "_STRONGER_" not in name:
        # 'regime_split' can contain evidenced-unresolved branches. It grants
        # only terminal accounting, never an all-positive target certificate.
        outcome = spec.get("terminal_outcome")
        if outcome == "converges":
            task = "P6.HIDDENNESS" if "HIDDENNESS" in name else "P6.DEPTH" if "DEPTH" in name else "P6.MARGINS" if "MARGINS" in name else "P6.PROFILES"
            return dict(task=task, aor_status="probabilistic", scope="exact_tested_source_regime_of_terminal_record",
                        positive_discharged=True, disposition="proved_tested_regime_certificate")
        if outcome == "proved_non_convergence":
            return dict(task=related_task(name, spec), aor_status="nonclaim",
                        scope="exact_tested_source_regime_of_terminal_record",
                        positive_discharged=False, disposition="proved_scoped_non_convergence")
        if outcome == "regime_split":
            return dict(task=related_task(name, spec), aor_status="nonclaim",
                        scope="accepted_terminal_regime_split_at_original_source",
                        positive_discharged=False, disposition="accepted_terminal_regime_split")
    return dict(task=related_task(name, spec), aor_status="nonclaim", scope="original_stronger_or_unmatched_consumer",
                positive_discharged=False, disposition="unproved_with_next_attempt")


def proposal_parents(name):
    """Group original obligations without changing their discharge status."""
    if name == "RESULT_CLOSURE_WITNESS_RETURN_3":
        return ["ISLAND_EQUALS_TRUE_LAW"]
    if name == "RESULT_CLOSURE_WITNESS_RETURN_1":
        return ["SINGULARITY_SELF_CARRIAGE"]
    if name in ("RESULT_BRIDGES_SOFT_HAIR_GREYBODY_1", "RESULT_BRIDGES_SINGULARITY_CURVATURE_1"):
        return ["SMOOTHNESS_THRESHOLD"]
    if name == "RESULT_BRIDGES_SOFT_HAIR_GREYBODY_2":
        return ["LORENTZIAN_RETURN", "HAWKING_TEMPERATURE"]
    if name.startswith("E_C2"):
        return ["LORENTZIAN_RETURN"]
    if name.startswith("E_C4"):
        return ["HAWKING_TEMPERATURE"]
    if name == "EXTERNAL_C2_C4_PHYSICAL_MATCH":
        return ["LORENTZIAN_RETURN", "HAWKING_TEMPERATURE"]
    if name == "UNIFORM_UNKNOWN_ENCODING_DECODER" or name.startswith("TRANSLATION_PHYSICAL_"):
        return ["RECOVERY_AND_ACCESS"]
    if name.startswith(("HELDOUT_", "UNIFORMITY_", "IID_")):
        if "HIDDENNESS" in name or "MARGINS" in name:
            return ["HIDDENNESS_AT_SCALE"]
        if "SATURATION_TIME" in name:
            return ["ISLAND_EQUALS_TRUE_LAW"]
        return ["RECOVERY_AND_ACCESS"]
    if name.startswith("DEPTH_") or name.startswith("C5_") or name.startswith("T8_") or name.startswith("INTERIOR_"):
        return ["RECOVERY_AND_ACCESS"]
    if name.startswith("SMOOTH_") or name == "SCR_SMOOTHNESS_INPUT":
        return ["SMOOTHNESS_THRESHOLD"]
    if name.startswith("THERMAL_") or "TEMPERATURE" in name:
        return ["HAWKING_TEMPERATURE"]
    if "SOFT_HAIR" in name:
        return ["PHYSICAL_BMS_IDENTIFICATION"]
    if name.startswith("SINGULARITY_") or "SINGULARITY_" in name:
        return ["F36_CURVATURE_COMPLETION"] if any(s in name for s in ("QUANTUM", "PROBE", "CURVATURE", "NORMAL", "ROUTE_UNION")) else ["SINGULARITY_SELF_CARRIAGE"]
    if name.startswith("F36_") or "WITNESS" in name:
        return ["F36_CURVATURE_COMPLETION"]
    if name.startswith("ISLAND_CODE_"):
        return ["RECOVERY_AND_ACCESS", "ISLAND_EQUALS_TRUE_LAW"]
    if name.startswith("CECH_"):
        return ["RECOVERY_AND_ACCESS"]
    if name == "E_ADEQUACY_API":
        return ["T5_RECOVERY_RESIDUAL"]
    if name.startswith(("REPLICA_", "SCR_", "EXACT_", "SELECTED_MM_", "SOURCE_SELECTION_", "DECLARED_LAYER", "WEDGE_", "FULL_GOAL_")):
        return ["ISLAND_EQUALS_TRUE_LAW"]
    raise AssertionError((name, "needs an explicit original proposal parent"))


# These links are required only for the named stronger consuming corollaries;
# they do not withdraw the accepted finite theorem at its original declared scope.
STRONGER_CONSUMERS = {
    "IID_CRITICAL_HIDDENNESS_MAGNITUDE": ["SCR_PHYSICAL_DYNAMICS_RECOGNITION", "REPLICA_PHYSICAL_EVAPORATION_CLOCK"],
    "SCR_PRIOR_UNIFORMITY_MATCHING": ["SCR_PHYSICAL_DYNAMICS_RECOGNITION"],
    "SCR_SMOOTHNESS_INPUT": ["SMOOTH_SELECTED_CLOSURE_SOURCE_MATCH", "SMOOTH_COUPLED_FORMATION_ENDPOINT",
        "SMOOTH_INSERTED_TOTAL_STRESS", "SMOOTH_MATERIAL_HARDWARE_RETURN",
        "SMOOTH_WHOLE_FIELD_RADIATION_MATCH", "SMOOTH_PHYSICAL_OBSERVER_RESOURCE_MATCH",
        "SMOOTH_4D_STATE_TRANSVERSE_RECOGNITION", "SMOOTH_ORIGINAL_BINARY_QUANTUM_HISTORY"],
    "SCR_LOGICAL_SOURCE_INDEPENDENCE": ["EXACT_WEDGE_RECOGNITION_INDEPENDENCE_EXPOSURE",
        "SCR_PHYSICAL_DYNAMICS_RECOGNITION"],
    "EXACT_FINITE_CONDITIONAL": ["EXACT_WEDGE_RECOGNITION_INDEPENDENCE_EXPOSURE"],
    "SELECTED_MM_APPROXIMATE": ["SCR_PHYSICAL_DYNAMICS_RECOGNITION", "SCR_HARDNESS_INPUT",
        "C5_ORIGINAL_CLASS_HISTORY", "C5_ORIGINAL_TIME_AND_SOURCE_RETURN", "C5_QUANTUM_SCOPE_AND_ERRORS"],
    "F36_DECLARED_P43": ["SINGULARITY_PHYSICAL_CALIBRATION", "SINGULARITY_PROBE_AND_CURVATURE"],
}


def install_clock_return(graph, tasks):
    """Carry the accepted model's clock and retain its separate source match."""
    record = tasks["P9.RESIDUE"]["JT_original_evaporation_clock_return"]
    receipt_pin = record["acceptance"]
    receipt = json.loads((ROOT / receipt_pin["path"]).read_text())
    assert sha(receipt_pin["path"]) == receipt_pin["sha256"]
    assert receipt["id"] == CLOCK_ATOM and receipt["independent_review_verdict"] == "PASS"
    assert receipt["original_required_payload_unchanged"] is True
    assert receipt["legacy_quantum_source_and_consuming_row_matching"] == "unproved"
    pins = [receipt_pin, receipt["component"], receipt["independent_review"]]
    assert receipt["component"] == record["component"]
    assert all(sha(pin["path"]) == pin["sha256"] for pin in pins)

    a_id, w_id = "A:" + CLOCK_ATOM, "W:" + CLOCK_ATOM
    nodes = {node["id"]: node for node in graph["nodes"]}
    atom, witness = nodes[a_id], nodes[w_id]
    child, next_witness = nodes[a_id + ":RETURN"], nodes[w_id + ":NEXT"]
    assert atom["statement"] == receipt["original_required_payload"]
    attempt = ("For any asserted transfer to a legacy quantum source, construct the actual source, "
               "clock, receiving-mode and consuming-row matching on that source.")
    atom.update(aor_status="bridged", diagnostic="proved_at_declared_grade",
                disposition="proved_at_declared_scope", positive_discharged=True,
                scope_id=CLOCK_SCOPE, accepted_scope=receipt["scope"], next_attempt=attempt)
    witness.update(availability="accepted_scoped_evidence", authority=authority(tasks, "P6.REPLICA"),
                   evidence=pins, scope_id=CLOCK_SCOPE, reconciliation=atom["disposition"],
                   payload=receipt["scope"], semantic_match_review_required=False)
    child.update(statement="Matching the accepted JT clock and retained radiation to a distinct "
                           "legacy source and its consuming rows.",
                 scope_id=CLOCK_SCOPE + ":distinct_source_matching",
                 return_role="only_if_a_distinct_source_transfer_is_claimed", next_attempt=attempt)
    next_witness.update(scope_id=child["scope_id"], construction=attempt)
    edges = {(edge["from"], edge["to"]): edge for edge in graph["edges"]}
    edges[(a_id, w_id)].update(relation="discharges", exact_payload_match=True)
    edges[(w_id, child["id"])].update(relation="requires_distinct_source_matching",
                                     positive_discharge_inferred=False)


def build():
    backlog, tasks, specs, inputs, metadata = inventories()
    nodes, edges, coverage = [], [], []
    for name, spec in sorted(specs.items()):
        d = disposition(name, spec)
        cat = spec.get("category", category(name, spec["statement"]))
        attempt = spec.get("next_attempt") or NEXT[cat]
        if name == "C5_ORIGINAL_CLASS_HISTORY":
            attempt = "The universal same-raw-map passive extension is refuted on the original retained binary-POVM product-X context, with per-input TV1/4 and an explicit contextual instrument. Construct the ORIGINAL context-aware access quotients and uniform whole-record split/leakage return with source, clock and resources matched; a contextual law alone grants no F37 conclusion."
        if name == "C5_QUANTUM_SCOPE_AND_ERRORS":
            attempt = "The original cut2 full-flagged-AB/SAME-B port now has a proved overlap optimum5/8, trace-error optimum3/8 and explicit two-error return. Address ONLY the remaining broader observer/refinement/source/clock, full quantum-diary, optimal-depth or physical consumer, with actual full quantum-port recognition or a proved port-error certificate; flag frequencies do not pay this matching."
        if d["disposition"] == "proved_scoped_non_convergence":
            attempt = "Carry the proved counterexample on this exact branch; any proposed positive replacement needs a separately specified source/regime and its own return. "+attempt
        if d["disposition"] == "accepted_terminal_regime_split":
            attempt = "Carry the accepted regime-split/finite-control contents unchanged. Address only the explicitly unresolved or newly asserted stronger branch: "+attempt
        if name == "UNIFORMITY_HIDDENNESS_WINDOW_STRONGER_1":
            attempt = "Specify the independently declared other source law or changed entropy functional, prove its coupling/clock/catalog/readout return to the original target, then earn the actual two-time bound. The iid higher-design route is not a transfer theorem for it."
        if name in ("HIDDENNESS_AT_SCALE", "UNIFORMITY_HIDDENNESS_MAGNITUDE"):
            attempt = "Carry the accepted original iid-native fixedm,j whole-clock absolute magnitude result unchanged. Construct the actual consuming physical/different-prior source, readout, clock and error adapter; a growingm/j, different functional or rare-row claim needs its own priced return. No native critical-magnitude proof is still owed."
        if d["positive_discharged"] and "HIDDENNESS" in name:
            attempt = "Carry the accepted original native result at its exact stated grade. Only an actually asserted different-source/readout/parameter or physical consumer requires a new matching return."
        atom_id, witness_id = "A:"+name, "W:"+name
        a = {"id": atom_id, "kind": "residual", "key": name, "statement": spec["statement"],
             "owner": spec["owner"], "consumers": spec.get("consumers", ["P9.RESIDUE", "P9.AUDIT"]),
             "original_specs": spec["origins"], "proposal_root": spec.get("proposal_root", False),
             "aor_status": d["aor_status"], "diagnostic": "proved_at_declared_grade" if d["positive_discharged"] else "unknown_at_grade",
             "disposition": d["disposition"], "positive_discharged": d["positive_discharged"],
             "scope_id": d["scope"], "next_attempt": attempt,
             "original_requirements_waived": False}
        if "obstruction" in d["disposition"] or "refuted" in d["disposition"] or "counterexample" in d["disposition"]:
            a["diagnostic"] = "proved_negative_at_stated_scope"
        if d["disposition"] == "proved_scoped_non_convergence":
            a["diagnostic"] = "proved_negative_at_stated_scope"
        if d["disposition"] == "accepted_terminal_regime_split":
            a["diagnostic"] = "accepted_terminal_evidence_with_scope_splits"
        if d["disposition"] == "original_native_magnitude_paid_stronger_returns_open":
            a["diagnostic"] = "proved_original_native_component_stronger_consumers_unvalued"
        a["terminal_outcome"] = spec.get("terminal_outcome")
        w = {"id": witness_id, "kind": "witness", "availability": "accepted_scoped_evidence",
             "authority": authority(tasks, d["task"]), "scope_id": d["scope"],
             "payload": "The accepted task's actual declared payload only; read its criterion/evidence and the scope reconciliation below.",
             "reconciliation": d["disposition"], "consuming_atom": atom_id,
             "semantic_match_review_required": True}
        if name in ("LORENTZIAN_RETURN", "E_C2", "E_C4", "TEMPERATURE_ABSOLUTE_C4_MATCH"):
            which = "C2" if name in ("LORENTZIAN_RETURN", "E_C2") else "C4"
            path = "bridges/"+("singularity/c2_adapter" if which == "C2" else "temperature/c4_adapter")+"/AVAILABILITY_v02.json"
            w.update(availability="availability_only_not_discharge", evidence=[{"path": path, "sha256": sha(path)}])
        if name == "ISLAND_EQUALS_TRUE_LAW":
            w["evidence"] = [{"path": "review/work/P9_EXACT/MMExactObstructionReturn.md", "sha256": sha("review/work/P9_EXACT/MMExactObstructionReturn.md")}]
            w["payload"] = "On unchanged selected MM nearest-up host, rowTV>=qN>0, full-clockTV>=qN/(n+1)>0 and deterministicKL infinity. No universal wedge no-go."
        if name in ("IID_CRITICAL_HIDDENNESS_MAGNITUDE", "UNIFORMITY_HIDDENNESS_WINDOW_STRONGER_0", "UNIFORMITY_HIDDENNESS_MAGNITUDE_REGIME_1", "HIDDENNESS_AT_SCALE"):
            w["payload"] = "Accepted original iid-native fixedm,j full-catalogue/clock return at already-sufficient4N moment length: actual mixed-rank variance and half-bin gap earn P[exists branch,t:CD_t>A_N]<=F_N with BOTH A_N,F_N->0 on allN. Paid N0(j,m), native bias, same history, support and nonzero baseline retained. No finite exact0, rare-row supremum, selected-MM prior transfer or physical recognition."
        if name == "EXACT_FINITE_CONDITIONAL":
            w["payload"] = "Conditional finite theorem and separate exact rainbow instance; statistical row Gamma is law-coordinate-equivalent, not an independent full wedge source."
            a["target_kind"] = "explicit_conditional_statement"
        if name == "SELECTED_MM_APPROXIMATE":
            w["payload"] = "Actual same-MM prior raw-mean/row/decoder/receiver return with explicit finite-size/design/failure errors; n127 total failure<1/100, full-clockTV57355/524288<1/8. No uniform rare/Page-row bound or arbitrary-design Haar profile."
        if name == "SCR_PRIOR_UNIFORMITY_MATCHING":
            w["payload"] = "All certificates actually consumed by the selected m1k0 MM/native approximate variant are derived for that nonuniform prior; old iid rates are not transferred. Other regimes keep their own obligations."
        if name == "SCR_SMOOTHNESS_INPUT":
            w["payload"] = "Same selected-MM word/prior, actual Hole polar receiver/fine instrument/full Ref, paid header/work/clock/rate in prescribed1+1 cells; canonical/coupled/whole-field/material recognition unpaid."
        if name == "SCR_LOGICAL_SOURCE_INDEPENDENCE":
            w["payload"] = "Actual same-common-A rainbow X and not selected FULL Gamma_scr; no transfer to a future Gamma_wedge or unmatched optional certificates."
        if name == "REPLICA_SOURCE_SELECTION_AND_INDEPENDENCE":
            w["payload"] = "Gamma_scr mathematical exposure/independence is accepted; physical source/clock recognition and a future wedge candidate's own exposure/independence remain distinct unpaid inputs."
        if name == "SMOOTH_SELECTED_CLOSURE_SOURCE_MATCH":
            w["authority"] = authority(tasks, "P9.APPROX")
            w["payload"] = "Actual MM prior/program finite receiver join now exists; full Lorentzian/canonical-Hawking/whole-field/material recognition still absent."
        if spec.get("partial_payload"):
            w["payload"] = spec["partial_payload"]
        if name == "C5_ORIGINAL_CLASS_HISTORY":
            w["bounded_negative_return"] = {
                "acceptance": C5_PASSIVE_ACCEPTANCE,
                "acceptance_sha256": sha(C5_PASSIVE_ACCEPTANCE),
                "scope": "original_cut2_each_input_binary_POVM_refinement_same_raw_map",
                "joint_record_TV": "1/4",
                "approximate_return_error_sum_lower": "1/4",
                "passive_same_raw_map_required": True,
                "contextual_instrument_constructed": True,
                "excludes_contextual_common_spaces": False,
                "whole_original_C5_discharged": False}
            w["payload"] += " New accepted original-source return refutes the universal SAME-RAW-MAP passive extension (TV1/4 per input) and constructs a complete contextual instrument. The whole C5 history/class/time/quantum/physical consumer remains unpaid."
        if name == "C5_QUANTUM_SCOPE_AND_ERRORS":
            w["bounded_quantum_return"] = {
                "acceptance": C5_QUANTUM_ACCEPTANCE,
                "acceptance_sha256": sha(C5_QUANTUM_ACCEPTANCE),
                "scope": "original_cut2_each_phase_full_flagged_quantum_AB_same_B",
                "maximum_BC_overlap": "5/8", "minimum_BC_half_trace_error": "3/8",
                "full_flagged_quantum_AB_required": True, "same_B_required": True,
                "flag_frequencies_suffice": False, "kernel_public_theorems": 40,
                "all_time_or_gravity_proved": False, "whole_original_C5_discharged": False}
            w["payload"] += " New original-port kernel bound/derived faces, exact source/native attainment and reviewed norm return give optimum5/8 and minimum trace error3/8 for each original phase, with conservative approximate-AB bound. Broader original consumers remain unpaid."
        nodes.extend([a, w])
        relation = "discharges" if a["positive_discharged"] else "obstructs_at_scope" if a["diagnostic"].startswith("proved_negative") else "partial_evidence"
        edges.append({"from": atom_id, "to": witness_id, "relation": relation,
                      "exact_payload_match": a["positive_discharged"], "weaker_payload_pays_stronger_atom": False})
        for o in spec["origins"]:
            coverage.append({"path": o["path"], "selector": o["selector"], "atom": atom_id,
                             "raw_sha256": hashlib.sha256(canon(o["raw"]).encode()).hexdigest()})
        if not a["positive_discharged"]:
            child_id, route_id = atom_id+":RETURN", witness_id+":NEXT"
            child = {"id": child_id, "kind": "residual", "key": name+":RETURN",
                     "statement": "Unpaid consuming return: "+spec["statement"], "owner": spec["owner"],
                     "consumers": a["consumers"], "aor_status": "blocked" if a["disposition"] == "waiting_external" and name != "LORENTZIAN_RETURN" else "nonclaim",
                     "diagnostic": "unknown_at_grade", "positive_discharged": False,
                     "scope_id": d["scope"]+":unpaid_original_return", "next_attempt": attempt,
                     "original_requirements_waived": False}
            if a["disposition"] == "refuted_for_selected_source":
                child["statement"] = "A DIFFERENT exact wedge candidate's own independence/exposure and actual source/readout/clock recognition; selected-MM exact claim is refuted, not waiting to be reproved."
            if a["disposition"] == "original_native_magnitude_paid_stronger_returns_open":
                child["statement"] = "Physical/different-source/readout/clock recognition or actually asserted stronger parameter/rare-row return. Original iid-native critical magnitude at fixedm,j is already proved and is not sent back for proof."
            if a["disposition"] in ("accepted_terminal_regime_split", "proved_scoped_non_convergence"):
                child["statement"] = "Only the explicitly unresolved or newly asserted stronger extension of this accepted terminal record; its proved mixed/negative/control contents remain accepted: "+spec["statement"]
                child["return_role"] = "unresolved_or_new_stronger_branch_only"
            elif spec.get("negative_scope"):
                child["return_role"] = "alternative_only_after_the_proved_scoped_obstruction"
            elif a["disposition"] == "unasserted_scope_boundary":
                child["return_role"] = "only_if_the_unasserted_stronger_corollary_is_claimed"
            elif a["disposition"] == "own_XiCore_construction_used_instead":
                child["return_role"] = "optional_unused_API_not_required_by_existing_proof"
            else:
                child["return_role"] = "original_unpaid_consuming_return"
            route = {"id": route_id, "kind": "witness", "availability": "planned_not_proved",
                     "construction": attempt, "scope_id": child["scope_id"],
                     "payload": "No discharge witness is claimed for this planned construction.",
                     "consuming_atom": child_id, "semantic_match_review_required": True}
            nodes.extend([child, route])
            edges.extend([{"from": witness_id, "to": child_id, "relation": "requires_unpaid_return"},
                          {"from": child_id, "to": route_id, "relation": "next_executable_attempt",
                           "exact_payload_match": False, "weaker_payload_pays_stronger_atom": False}])

    for name in sorted(specs):
        if name not in ROOT_ATOMS:
            for parent in proposal_parents(name):
                edges.append({"from": "W:"+parent, "to": "A:"+name,
                              "relation": "original_question_component",
                              "positive_discharge_inferred": False})
    for name, children in STRONGER_CONSUMERS.items():
        for child in children:
            assert name in specs and child in specs
            edges.append({"from": "W:"+name, "to": "A:"+child,
                          "relation": "required_for_named_stronger_consumer",
                          "finite_accepted_statement_preserved": True,
                          "positive_discharge_inferred": False})
    graph = {"schema": "bh-original-residual-witness-graph-v1", "milestone": "P9.RESIDUE",
            "status": "accepted_base_accounting_with_reviewed_original_critical_extension",
            "original_milestone_complete": True,
            "carried_base_acceptance": "review/execution/P9_RESIDUE_ACCEPTANCE_v01.json",
            "new_mathematical_acceptance": CRITICAL_ACCEPTANCE,
            "new_scoped_negative_acceptance": C5_PASSIVE_ACCEPTANCE,
            "new_scoped_quantum_acceptance": C5_QUANTUM_ACCEPTANCE,
            "accepted_parent_milestones_complete": 81, "full_goal_complete": False,
            "current_original_milestones_complete": sum(t["status"] in ("proved", "implemented", "verified_import") for t in tasks.values()),
            "no_unproved_requirement_counted_complete": True,
            "semantics": {"alternation": "Residual -> candidate/discharge witness -> outgoing residual -> next construction.",
                          "zero_rule": "Only exact same-scope accepted payload can positively discharge. New scope matches are human mathematical judgments reviewed once, not inferred by the checker.",
                          "unknown_at_grade": "Diagnostic extension, not an AOR zero/budget allowance or blocked-goal claim.",
                          "counterexample": "Resolves the negative statement at its scope, never discharges the positive physical claim.",
                          "accounting_vs_science": "Graph completion accounts for the obligations; unresolved mathematics remains unfinished. Node counts are not theorem or independent-problem counts.",
                          "physical_gates": "Absent/mismatched physical certificates remain unvalued; conditional theorem completion does not discharge its recognition premise.",
                          "exactly_one_obligation_remains": False},
            "root_atoms": ["A:"+k for k in ROOT_ATOMS], "nodes": nodes, "edges": edges,
            "coverage": coverage, "input_snapshots": inputs,
            "retained_metadata_links": metadata,
            "source_hashes": {"scripts/build_residue_graph.py": sha("scripts/build_residue_graph.py")},
            "accepted_parent_rebuilds": 0, "accepted_parent_reviews_repeated": False,
            "old_model_runs": 0, "new_Lean_theorem_credit": 0}
    install_clock_return(graph, tasks)
    return graph


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graph = build()
    data = json.dumps(graph, indent=2, sort_keys=True, ensure_ascii=False)+"\n"
    if args.write:
        OUT.write_text(data)
    else:
        assert OUT.read_text() == data, "residue graph differs from current authoritative inputs"
    print(json.dumps({"original_roots": len(graph["root_atoms"]),
                      "original_scope_records": len({v['atom'] for v in graph['coverage']}),
                      "nodes": len(graph["nodes"]), "edges": len(graph["edges"]),
                      "coverage_entries": len(graph["coverage"]), "old_model_runs": 0}))


if __name__ == "__main__":
    main()
