import importlib.util
import json
import os
from pathlib import Path
from shutil import copyfile
import stat
import subprocess
import sys
from threading import Barrier, Event

import pytest

try:
    from scripts import check_research_records as historical
except ImportError:  # Excluded from public release snapshots; tests using it are skipped via conftest.py.
    historical = None


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/verify_claims.py"
SPEC = importlib.util.spec_from_file_location("verify_claims", SCRIPT)
verify = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(verify)


def test_lean_audits_share_a_finished_build_in_all_receipt(monkeypatch, tmp_path):
    built = Event()
    simultaneous = Barrier(3, timeout=5)

    def build():
        built.set()
        return {}

    def audit():
        assert built.is_set()
        simultaneous.wait()
        return {}

    def checks_for(claim, root, no_lean_build, scratch):
        assert claim == "lean-axioms"
        yield "build", build
        for name in ("first.lean", "second.lean", "third.lean"):
            yield name, audit

    monkeypatch.setattr(verify, "ALL_CLAIMS", ("lean-axioms",))
    monkeypatch.setattr(verify, "checks_for", checks_for)
    receipt = verify.verify_claims(["all"], root=tmp_path)
    assert receipt["status"] == "PASS"
    assert [check["name"] for check in receipt["claims"][0]["checks"]] == [
        "build", "first.lean", "second.lean", "third.lean",
    ]


def run_cli(*arguments, root=ROOT, env=None, script=SCRIPT):
    return subprocess.run(
        [sys.executable, "-B", str(root / script.relative_to(ROOT)), *arguments],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def test_imported_list(capsys):
    assert verify.main(["--list"]) == 0
    output = capsys.readouterr().out
    assert set(line.split()[0] for line in output.splitlines()) == set(verify.CLAIMS)
    assert "Lean 4 kernel" in output
    assert "Exact Python/SymPy" in output
    assert any(line.startswith("finish-line-a") and line.endswith("[Exact Python/SymPy]")
               for line in output.splitlines())


def test_cli_list():
    completed = run_cli("--list")
    assert completed.returncode == 0, completed.stderr
    assert completed.stderr == ""
    assert set(line.split()[0] for line in completed.stdout.splitlines()) == set(verify.CLAIMS)


def test_external_scratch_skips_read_only_tmpdir_and_checkout(tmp_path, monkeypatch):
    root = tmp_path / "checkout"
    read_only = tmp_path / "read-only"
    writable = tmp_path / "writable"
    for path in (root, read_only, writable):
        path.mkdir()
    monkeypatch.setenv("TMPDIR", str(read_only))
    monkeypatch.setenv("TEMP", str(root))
    monkeypatch.setenv("TMP", str(writable))

    probed = []
    temporary_directory = verify.TemporaryDirectory

    def probe(*, prefix, dir):
        path = Path(dir)
        probed.append(path)
        if path == read_only:
            raise PermissionError("read-only scratch")
        return temporary_directory(prefix=prefix, dir=dir)

    monkeypatch.setattr(verify, "TemporaryDirectory", probe)
    assert verify._resolve_external_scratch_base(root) == writable
    assert probed == [read_only, writable]
    assert list(writable.iterdir()) == []


def test_cli_kill_tests_leaves_frozen_receipts_unchanged():
    pattern = "FROZEN_KILL_check_a*.json"
    before = {path: path.read_bytes() for path in ROOT.rglob(pattern)}

    completed = run_cli("--claim", "kill-tests", "--json", "-")

    assert completed.returncode == 0, completed.stdout + completed.stderr
    assert completed.stderr == ""
    receipt = json.loads(completed.stdout)
    assert receipt["status"] == "PASS"
    assert [(check["name"], check["status"]) for check in receipt["claims"][0]["checks"]] == [
        (" ".join(verify.KILL_SCIENCE), "PASS"),
        (" ".join(verify.KILL_FORECAST), "PASS"),
    ]
    assert {path: path.read_bytes() for path in ROOT.rglob(pattern)} == before


def test_cli_kill_tests_on_read_only_checkout(tmp_path):
    if os.name != "posix" or os.geteuid() == 0:
        pytest.skip("requires POSIX mode bits enforced for the test process")

    checkout = tmp_path / "read-only-checkout"
    files = {path.relative_to(ROOT) for directory in ("src", "scripts")
             for path in (ROOT / directory).rglob("*.py")}
    files.update(Path("certificates/kill_tests_v1") / name
                 for name in ("inputs_and_expectations.json", "models.json"))
    for relative in files:
        target = checkout / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / relative, target)

    paths = [checkout, *checkout.rglob("*")]
    modes = {path: stat.S_IMODE(path.stat().st_mode) for path in paths}
    try:
        for path, mode in modes.items():
            path.chmod(mode & ~0o222)
        assert all(not os.access(path, os.W_OK) for path in paths)
        before = {path: path.stat().st_mtime_ns for path in paths}
        completed = run_cli("--claim", "kill-tests", "--json", "-", root=checkout,
                            env={**os.environ, "TMPDIR": str(tmp_path)})
        assert completed.returncode == 0, completed.stdout + completed.stderr
        assert completed.stderr == ""
        assert json.loads(completed.stdout)["status"] == "PASS"
        assert {path: path.stat().st_mtime_ns for path in [checkout, *checkout.rglob("*")]} == before
        assert set(tmp_path.iterdir()) == {checkout}
    finally:
        for path, mode in modes.items():
            path.chmod(mode)


def test_cli_bridges_covers_all_five_stage_two_bridges():
    completed = run_cli("--claim", "bridges", "--json", "-")
    assert completed.returncode == 0, completed.stdout + completed.stderr
    assert completed.stderr == ""
    receipt = json.loads(completed.stdout)
    checks = receipt["claims"][0]["checks"]
    assert receipt["status"] == "PASS"
    assert {check["name"].split()[0] for check in checks} == {"2.1", "2.2", "2.3", "2.4", "2.5"}
    assert {check["name"] for check in checks if check["name"].startswith("2.4")} == {
        "2.4 Replica scripts/check_replica_gravity.py --check certificates/replica_gravity_v2.json",
        "2.4 Replica scripts/check_dirac_own_coefficient.py",
        "2.4 Replica scripts/check_canonical_current_bins.py",
        "2.4 Replica v1 scientific payload equality with v2",
    }
    assert "bridges" in verify.ALL_CLAIMS


def test_replica_v1_payload_comparison_uses_public_data_and_rejects_tampering(tmp_path):
    for relative in (verify.REPLICA_V1, verify.REPLICA_V2):
        target = tmp_path / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / relative, target)
    assert verify.compare_replica_payloads(tmp_path)["certificate"] == verify.REPLICA_V1.as_posix()

    path = tmp_path / verify.REPLICA_V1
    payload = verify.load_json(path)
    payload["replica_cases"][0]["radial"] += 1
    path.write_text(json.dumps(payload), encoding="utf-8")
    with pytest.raises(verify.VerificationError, match="replica v1 and v2 scientific payloads differ"):
        verify.compare_replica_payloads(tmp_path)


def test_schwarzschild_sampling_verifies_from_public_files(tmp_path):
    paths = {
        SCRIPT.relative_to(ROOT),
        Path("scripts/check_status_core.py"),
        Path("src/six_birds_bh/witness_return.py"),
        Path("src/six_birds_bh/singularity.py"),
        Path("certificates/singularity_v1/models.json"),
    }
    paths.update(Path("bridges/singularity") / name / "CONTRACT.json"
                 for name in ("calibration", "exit_limit", "curvature"))
    for script, _, certificate in verify.SCHWARZSCHILD_SAMPLING:
        assert Path(script).parts[0] == "scripts"
        assert Path(certificate).parts[0] == "certificates"
        paths.update((Path(script), Path(certificate)))
    for relative in paths:
        target = tmp_path / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / relative, target)

    completed = run_cli("--claim", "schwarzschild-sampling", "--json", "-", root=tmp_path)
    assert completed.returncode == 0, completed.stdout + completed.stderr
    checks = json.loads(completed.stdout)["claims"][0]["checks"]
    geometry, exit_event, witness, curvature = [json.loads(check["details"]["output"]) for check in checks]
    assert geometry["full_metric_points"] == 13
    assert exit_event["new_time_rate_bills"] == 3
    assert witness["actual_normalized_source_stages"] == 10
    assert curvature["cached_quantum_curvature_returns"] == 18
    assert curvature["corruptions_rejected"] == 18


@pytest.mark.historical_provenance
def test_uniformity_rejects_tampered_result(tmp_path):
    terminal = verify.load_json(ROOT / historical.UNIFORMITY_TERMINAL)
    relatives = [historical.UNIFORMITY_TERMINAL, *(row["path"] for row in terminal["evidence_bindings"]),
                 terminal["accepted_review"]["path"]]
    for relative in relatives:
        path = tmp_path / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / relative, path)
    assert historical.verify_uniformity_evidence(tmp_path)["terminal_targets"] == 7
    result = tmp_path / "bridges/uniformity/hiddenness/RESULTS.json"
    result.write_bytes(result.read_bytes() + b"\n")
    with pytest.raises(historical.VerificationError, match="SHA-256 mismatch for bridges/uniformity/hiddenness"):
        historical.verify_uniformity_evidence(tmp_path)


@pytest.mark.historical_provenance
def test_imported_plan_as_json(capsys):
    assert historical.main(["--claim", "plan", "--json", "-"]) == 0
    receipt = json.loads(capsys.readouterr().out)
    assert receipt["status"] == "PASS"
    assert receipt["check_count"] == 1
    plan = receipt["claims"][0]["checks"][0]["details"]
    assert plan == {
        "obligations": 85,
        "complete_or_accounted": 84,
        "external": ["P7.C4_ADAPTER"],
        "status_counts": {"proved": 75, "implemented": 7, "verified_import": 2, "waiting_external": 1},
    }


@pytest.mark.historical_provenance
def test_imported_finish_line_a():
    receipt = historical.verify_records(["finish-line-a"])
    assert receipt["status"] == "PASS", receipt
    checks = {check["name"]: check["details"] for check in receipt["claims"][0]["checks"]}
    assert checks["Finish Line A frozen pins and acceptance"] == {
        "files": 12, "accepted_leaves": sorted(historical.ACCEPTED_LEAVES),
    }
    assert checks["Finish Line A verbatim excerpts"] == {"excerpts": 17}
    overlap = checks["Finish Line A Rank 7b and overlap calculations"]
    assert overlap["open_overlap_margin"] == "5/4"
    assert overlap["gap_finite_strip_equality_rejected"] is True
    dag = checks["Finish Line A predecessor DAG and cycle controls"]
    assert dag == {
        "ranks": 11, "edges": 31,
        "order": ["1", "2", "3", "4", "5", "6", "7a", "7b", "7c", "8", "9"],
        "backward_edge_controls": 4,
    }


@pytest.mark.parametrize("radius_power", [8, 7])
def test_gap_finite_strip_overlap_rejects_nonpositive_margin(radius_power):
    with pytest.raises(verify.VerificationError, match="gap–finite-strip overlap requires"):
        verify.verify_gap_finite_strip_overlap(radius_power, 7)
    assert verify.verify_gap_finite_strip_overlap(9, 7) > 0


@pytest.mark.historical_provenance
def test_cli_plan_and_finish_line_a_json():
    completed = run_cli("--claim", "plan", "--claim", "finish-line-a", "--json", "-",
                        script=ROOT / "scripts/check_research_records.py")
    assert completed.returncode == 0, completed.stdout + completed.stderr
    assert completed.stderr == ""
    receipt = json.loads(completed.stdout)
    assert receipt["status"] == "PASS"
    assert receipt["seconds"] > 0
    assert receipt["check_count"] == 13
    assert [claim["claim"] for claim in receipt["claims"]] == ["plan", "finish-line-a"]
    assert all(check["seconds"] >= 0 for claim in receipt["claims"] for check in claim["checks"])


def test_cli_json_file(tmp_path):
    path = tmp_path / "receipt.json"
    completed = run_cli("--claim", "matched-history-components", "--json", str(path))
    assert completed.returncode == 0, completed.stdout + completed.stderr
    assert "PASS matched-history-components" in completed.stdout
    assert json.loads(path.read_text(encoding="utf-8"))["status"] == "PASS"


def test_finish_line_a_component_alias_on_empty_root(tmp_path):
    scripts_dir = tmp_path / "scripts"
    scripts_dir.mkdir(parents=True, exist_ok=True)
    for name in ("check_occupied_bell_word.py", "check_matched_readout_execution.py"):
        (scripts_dir / name).write_bytes((ROOT / "scripts" / name).read_bytes())
    receipt = verify.verify_claims(["finish-line-a"], root=tmp_path)
    assert receipt["status"] == "PASS", receipt
    assert receipt["check_count"] == 9
    assert any(check["name"] == "Finish Line A outgoing path and null endpoint"
               for check in receipt["claims"][0]["checks"])
    assert any(check["name"] == "Finish Line A causal geodesic energy rates"
               for check in receipt["claims"][0]["checks"])
    assert any(check["name"] == "Finish Line A forming and trapped band"
               for check in receipt["claims"][0]["checks"])
    assert "plan" not in verify.CLAIMS
    assert "governance" not in verify.CLAIMS


@pytest.fixture
def frozen_package(tmp_path):
    v2 = (ROOT / historical.V2).read_text(encoding="utf-8")
    parent_pins = historical.parse_parent_pins(v2)
    paths = [
        *historical.FROZEN_PINS,
        *(path for path, _, _ in parent_pins.values()),
        *historical.AUXILIARY_EXCERPT_PATHS.values(),
    ]
    for path in paths:
        destination = tmp_path / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        copyfile(ROOT / path, destination)
    return tmp_path


@pytest.mark.historical_provenance
@pytest.mark.parametrize("target", ["parent", "excerpt"])
def test_finish_line_a_one_byte_tamper(frozen_package, target):
    v2_path = frozen_package / historical.V2
    v2 = v2_path.read_bytes()
    first_excerpt = v2.index(b"~~~text\n") + len(b"~~~text\n")
    if target == "parent":
        relative, _, _ = historical.parse_parent_pins(v2.decode("utf-8"))["HVL v3"]
        path = frozen_package / relative
        offset = sum(map(len, path.read_bytes().splitlines(keepends=True)[:71]))
    else:
        path, offset = v2_path, first_excerpt
    data = bytearray(path.read_bytes())
    assert data[offset] == ord("*")
    data[offset] ^= 1
    path.write_bytes(data)

    with pytest.raises(historical.VerificationError, match="SHA-256 mismatch"):
        historical.verify_finish_line_a_pins(frozen_package)
    with pytest.raises(historical.VerificationError, match="verbatim excerpt mismatch: HVL v3 L72"):
        historical.verify_parent_excerpts(frozen_package, v2_path.read_bytes())
    receipt = historical.verify_records(["finish-line-a"], root=frozen_package)
    assert receipt["status"] == "FAIL"
    assert [check["status"] for check in receipt["claims"][0]["checks"][:2]] == ["FAIL", "FAIL"]


@pytest.mark.historical_provenance
def test_predecessor_table_rejects_injected_backward_edge(tmp_path):
    path = tmp_path / "V2.md"
    data = (ROOT / historical.V2).read_text(encoding="utf-8")
    lines = data.splitlines(keepends=True)
    row = next(i for i, line in enumerate(lines) if line.startswith("| 7a |") and line.endswith("3, 5, 6 |\n"))
    lines[row] = lines[row].removesuffix(" |\n") + ", 7b |\n"
    path.write_text("".join(lines), encoding="utf-8")
    with pytest.raises(historical.VerificationError, match="cycle in V2 predecessor table"):
        historical.verify_predecessor_table(path.read_text(encoding="utf-8"))


@pytest.fixture
def lean_audit():
    return {
        "status": "PASS",
        "declaration_count": 2,
        "owned_declaration_count": 1,
        "imported_declaration_count": 1,
        "declarations": ["SixBirdsBH.example", "SixBirds.example"],
        "axioms": ["Classical.choice", "propext", "Quot.sound"],
    }


def test_lean_audit_parser(lean_audit):
    parsed = verify.parse_lean_axiom_audit("AxiomAudit.lean:4:0: info: BH_AXIOM_AUDIT:" + json.dumps(lean_audit))
    assert parsed["declaration_count"] == 2
    assert parsed["axioms"] == sorted(lean_audit["axioms"])
    assert parsed["sorryAx"] == parsed["custom_axioms"] == 0


@pytest.mark.parametrize("axiom", ["sorryAx", "custom_axiom"])
def test_lean_audit_rejects_nonstandard_axiom(lean_audit, axiom):
    lean_audit["axioms"].append(axiom)
    with pytest.raises(verify.VerificationError, match=f"unexpected Lean axioms: {axiom}"):
        verify.parse_lean_axiom_audit("BH_AXIOM_AUDIT:" + json.dumps(lean_audit))


@pytest.mark.historical_provenance
def test_external_clone_checks_registry_before_skipping_strict_audit(monkeypatch):
    registry = verify.load_json(ROOT / historical.REGISTRY)
    transcript = ROOT / registry["coordinator_transcript_path"]
    is_file = Path.is_file
    monkeypatch.setattr(Path, "is_file", lambda path: path != transcript and is_file(path))
    result = historical.verify_governance(ROOT)
    assert result["registry_bound_files"] >= 12
    assert result["strict_audit"] == historical.STRICT_SKIP
    registry["leaves"][0]["attempts"][0]["artifact_sha256"] = "0" * 64
    monkeypatch.setattr(historical, "load_json", lambda path: registry)
    with pytest.raises(historical.VerificationError, match="SHA-256 mismatch"):
        historical.verify_governance(ROOT)


def test_matched_readout_typed_derivation_and_controls():
    import scripts.check_matched_readout_execution as mre

    res = mre.check()
    assert res["N"] == 163448
    assert res["bell"]["receipt"] == 11894
    assert res["bare_cuts"] == 45
    assert res["bare_total"] == 151554
    assert res["bare"]["4.1"] == 3593
    assert res["common_rows"] == 3469
    assert res["common_prefix_charge"] == 3456
    assert res["shared_prefix_certs_verified"] is True
    assert res["structural_word_splits_verified"] is True
    assert res["correlated_two_open_verified"] is True
    assert res["raw_512_record_support_verified"] is True
    assert res["interpreted_bell_kraus_entries"] == 4096
    assert res["histories"] == 512
    assert res["handler_columns"] == 128
    assert res["typed_derivation_verified"] is True
    for key in (
        "no_source_rejected",
        "omitted_idle_rejected",
        "overwritten_arrival_rejected",
        "exchanged_selector_slots_rejected",
        "wrong_selector_seed_rejected",
        "refreshed_passive_duration_rejected",
        "swapped_raw_order_rejected",
        "changed_terminal_or_omitted_cut_rejected",
        "altered_charge_or_normal_price_rejected",
        "wrong_choose_flip_rejected",
        "wrong_choose_action_rejected",
        "broken_clean_chain_rejected",
        "mutated_continuation_rejected",
        "wrong_reindex_perm_rejected",
        "wrong_lean_rule_rejected",
        "two_row_clean_teleport_rejected",
        "forged_labs_seed_rejected",
        "reordered_cz_tour_rejected",
        "wrong_cz_pair_charge_compensated_rejected",
        "changed_fullspace_extension_rejected",
        "omitted_or_swapped_exterior_pullback_rejected",
        "mutated_hidden_delta_or_term_reindex_rejected",
        "repeated_bare_cut_index_rejected",
        "reassigned_normal_price_occurrence_rejected",
        "ideal_offdiag_coherence_mismatch_rejected",
        "orbital_shift_identity_ideal_rejected",
        "tagged_exchange_identity_ideal_rejected",
        "selector_x_double_counted_or_omitted_rejected",
        "correlated_two_open_product_state_rejected",
        "inserted_inverse_pair_around_mark_rejected",
        "reassigned_word_normal_occurrence_rejected",
        "forged_deployed_on_acoustic_rejected",
        "forged_deployed_on_blank_rejected",
        "forged_deployed_on_tagged_rejected",
        "uncontrolled_acoustic_inactive_orbital_rejected",
        "uncontrolled_acoustic_cube_coherence_rejected",
        "unequal_marginal_wrong_factor_trace_rejected",
        "mutated_interpreted_bell_circuit_rejected",
        "swapped_bell_unload_wires_rejected",
        "mutated_handler_t_gate_rejected",
        "broken_bare_admit_rejected",
        "corrupted_bare_handoff_rejected",
        "deleted_bare_send_write_rejected",
        "bell_hidden_leak_rejected",
        "a_producer_hidden_leak_rejected",
        "dropped_bell_twirl_rejected",
        "flipped_history_a_rejected",
        "flipped_history_b_rejected",
        "flipped_a_flag_rejected",
        "flipped_raw_b_flag_rejected",
        "flipped_bell_offdiag_phase_rejected",
        "swapped_history_ab_rejected",
        "cnot_history_a_by_b_rejected",
    ):
        assert res[key] is True, key
    assert res["missing_handoffs_rejected"] == 2

