"""Reproduce the scientific parts of the tests with private provenance inputs."""

import hashlib
from pathlib import Path
import sys

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_counting_core as counting
import check_decoding_certificates as decoding
import check_finite_certificates as finite
import check_partial_cut_decoder_core as partial_cut
import check_synthesis_oracle_core as oracle
import check_t8_sweep_core as sweep
import check_two_coordinate_core as two_coordinate
from six_birds_bh.interior import build_models as build_interior
from six_birds_bh.singularity import build_models as build_singularity


def certificate(folder):
    return oracle.read_json(ROOT / "certificates" / folder / "models.json")


@pytest.mark.parametrize(
    ("claim", "field", "expected"),
    [
        ("counting", "basis_labels", 8),
        ("synthesis", "actual_projection_source_responses", 192),
        ("sweep", "stability_checks", 116),
        ("statuses", "scientific_corruptions", 16),
        ("partial-cut", "scientific_corruptions", 37),
        ("two-coordinate", "scientific_corruptions", 45),
    ],
)
def test_public_decoder_replay(claim, field, expected, monkeypatch):
    real_open = Path.open

    def public_open(path, *args, **kwargs):
        relative = path.resolve().relative_to(ROOT)
        assert relative.parts[0] in {"certificates", "src", "scripts", "lean"}, relative
        return real_open(path, *args, **kwargs)

    folder, audit = decoding.CHECKS[claim]
    monkeypatch.setattr(Path, "open", public_open)
    assert audit(certificate(folder))[field] == expected


def test_public_counting_corruptions(monkeypatch):
    model = certificate("counting_v1")["counted_family"]
    expected = decoding.counting_payload() | {"proof_source_sha256": model["proof_source_sha256"]}
    monkeypatch.setattr(counting, "expected_payload", lambda: expected)
    assert len(set(counting.mutation_checks(model))) == 47


def test_public_oracle_corruptions_and_parser(monkeypatch):
    data = certificate("synthesis_oracle_v1")
    decoding.check_synthesis(data)
    model = data["oracle_family"]
    # These archived identifiers are reference fixtures for the metadata
    # corruption tests. The scientific fields are rebuilt independently.
    expected = decoding.synthesis_payload() | {key: model[key] for key in ("model_phase", "metadata")}
    monkeypatch.setattr(oracle, "expected", lambda: expected)
    assert len(oracle.mutation_checks(model)) == 40
    assert len(oracle.parser_and_baseline_controls(model)) == 9


def test_public_memory_and_sweep_corruptions(monkeypatch):
    model = certificate("t8_sweep_v1")["closed_decoder"]
    expected = decoding.sweep_payload() | {"proof_source_sha256": model["proof_source_sha256"]}
    monkeypatch.setattr(sweep, "_EXPECTED", expected)
    sweep.audit(model)
    assert len(sweep.mutation_checks(model)) >= 35


def test_public_status_rejects_bad_baseline_and_wrong_types():
    data = certificate("statuses_v1")
    data["status_family"]["metadata"]["producer_sha256"] = "0"*64
    with pytest.raises(ValueError, match="status producer SHA"):
        decoding.check_statuses(data)

    for path, replacement in (
        (("sources", 0, "qubits"), True),
        (("x_decoder", "measurement_effects", 0, 0, 0, 0), "2/4"),
        (("scope", "zero_instruction_free_handler_can_read_quantum_density_description"), True),
    ):
        data = certificate("statuses_v1")
        partial_cut.set_path(data["status_family"], path, replacement)
        with pytest.raises(ValueError, match=str(path[-1]) if isinstance(path[-1], str) else "measurement_effects"):
            decoding.check_statuses(data)


def test_public_partial_cut_parser_and_corruptions(monkeypatch):
    model = certificate("partial_cut_decoders_v1")["decoder_family"]
    # The original in-memory checks use the same arithmetic as the public
    # replay. Only their separately tested archival preflight is bypassed.
    monkeypatch.setattr(partial_cut, "source_protocol", lambda: None)
    assert len(partial_cut.mutation_checks(model)) == 37
    assert len(partial_cut.parser_and_baseline_guards(model)) == 9


def test_public_two_coordinate_parser_and_corruptions(monkeypatch):
    model = certificate("two_coordinate_v1")["two_coordinate_family"]
    producer = ROOT / "src/six_birds_bh/two_coordinate_repair.py"
    expected = decoding.two_coordinate_payload() | {
        "conventions": model["conventions"],
        "metadata": model["metadata"] | {"producer_sha256": hashlib.sha256(producer.read_bytes()).hexdigest()},
    }
    monkeypatch.setattr(two_coordinate, "expected", lambda: expected)
    monkeypatch.setattr(two_coordinate, "source_protocol", lambda: None)
    assert len(two_coordinate.mutation_checks(model)) == 45
    assert len(two_coordinate.parser_and_baseline_guards(model)) == 10


@pytest.mark.parametrize("claim", finite.REPLAYS)
def test_public_finite_model_replay(claim):
    folder, audit = finite.REPLAYS[claim]
    data = certificate(folder)
    assert audit(data)
    if claim == "interior":
        assert build_interior() == data
    elif claim == "singularity":
        assert build_singularity() == data
