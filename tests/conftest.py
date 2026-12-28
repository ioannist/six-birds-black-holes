"""Support the private provenance tests and public science in either tree."""

from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]

# These frozen tests read private promotion artefacts directly, or combine a
# scientific assertion with a private manifest assertion. The latter have
# public counterparts in test_public_certificate_replay.py. Other tests from
# the same files still run in either checkout.
PRIVATE_INPUT_TESTS = {
    "test_counting_models": (
        "test_actual_owned_payload_and_source_manifest", "test_all_independent_corruption_controls",
        "test_manifest_cannot_drop_either_proof_carrier", "test_exact_manifest_and_digest_contract",
        "test_exact_sixty_source_protocol_contains_all_fourteen_pairs",
        "test_exact_proof_relocation_and_numerical_provenance",
    ),
    "test_synthesis_oracle_models": (
        "test_actual_sources_oracle_and_sharp_protocols", "test_complete_source_artifact_manifest",
        "test_actual_proof_relocation_and_numerical_provenance",
        "test_valid_baseline_before_all_scientific_corruptions", "test_mutation_API_refuses_stale_baseline",
        "test_any_necessary_source_omission_is_rejected", "test_altered_source_digest_rejected",
        "test_extra_source_not_accepted_as_metadata", "test_wrong_artifact_protocol_rejected",
        "test_noncanonical_rational_source_entry_rejected", "test_producer_reads_only_frozen_local_files",
    ),
    "test_status_models": (
        "test_actual_status_source_channel_returns", "test_complete_source_and_artifact_manifest",
        "test_exact_owned_proof_relocations_and_numerical_provenance",
        "test_valid_baseline_then_scientific_corruptions",
        "test_mutation_api_rejects_corrupt_baseline_before_testing_variants",
        "test_required_source_cannot_be_omitted", "test_manifest_hash_corruption_rejected",
        "test_manifest_extra_source_rejected", "test_exact_rational_and_boolean_types",
        "test_no_quantum_density_description_read_access",
    ),
    "test_partial_cut_decoder_models": (
        "test_owned_numerical_payload_and_frozen_science", "test_byte_engine_and_all_original_function_bodies",
        "test_all_41_source_relocations_without_build_or_private_exports",
        "test_original_scientific_corruptions_and_parser_baseline_guards",
        "test_public_mutation_api_rejects_bad_baseline_before_experiments",
        "test_source_validation_reopens_no_private_or_sibling_data", "test_final_owned_build_source_and_exact_manifest",
        "test_final_missing_necessary_source_rejected", "test_final_changed_bound_source_digest_rejected",
        "test_final_unknown_source_or_missing_artifact_rejected",
    ),
    "test_two_coordinate_models": (
        "test_owned_payload_preserves_frozen_sources_science_and_controls",
        "test_exact_five_proof_owners_and_actual_proper_terminals",
        "test_original_scientific_function_bodies_and_independent_engine",
        "test_all_45_scientific_corruptions_and_10_parser_baseline_guards",
        "test_public_mutation_api_checks_supplied_baseline_before_experiments",
        "test_source_validation_needs_no_private_exports_or_sibling_paths", "test_manifest_full_source_and_artifact_bindings",
        "test_manifest_missing_necessary_source_rejected",
        "test_manifest_changed_digest_unknown_source_or_missing_artifact_rejected",
    ),
    "test_t8_sweep_models": (
        "test_exact_quantum_source_memory_and_sweep_return", "test_actual_source_channel_and_resource_corruptions_are_rejected",
        "test_actual_proof_and_independent_arithmetic_sources_required", "test_altered_proof_digest_rejected",
    ),
    "test_horizon_protocol": ("test_complete_source_and_artifact_provenance",),
    "test_horizon_receipts": ("test_provenance_binds_raw_receipt_sources_checker_producer_and_artifact",),
    "test_page_cut": ("test_manifest_binds_actual_complete_sources_and_artifact", "test_manifest_corruptions_rejected"),
    "test_thermal_packaging": (
        "test_manifest_binds_complete_actual_sources_proofs_and_artifact", "test_manifest_corruptions_rejected",
    ),
    "test_primary_clifford_models": (
        "test_arithmetic_body_ownership_matches_frozen_origins", "test_historical_metadata_adapter_changes_only_metadata",
        "test_historical_adapter_does_not_hide_expanded_scope",
    ),
    "test_interior": ("test_exact_reproduction_and_independent_checker",),
    "test_singularity": ("test_exact_reproduction_and_independent_algorithms",),
    "test_t5_models": ("test_current_certificate_and_complete_manifest",),
}


def pytest_configure(config):
    config.addinivalue_line(
        "markers",
        "historical_provenance: tests of the original private promotion files and process records",
    )


def pytest_collection_modifyitems(items):
    if (ROOT / "review").is_dir():
        return
    unavailable = pytest.mark.skip(reason="historical promotion and process inputs are excluded from the public tree")
    for item in items:
        private_tests = PRIVATE_INPUT_TESTS.get(item.path.stem, ())
        if item.get_closest_marker("historical_provenance") or getattr(item, "originalname", None) in private_tests:
            item.add_marker(unavailable)


@pytest.fixture(scope="module", autouse=True)
def kill_contract_location(request):
    # This file is part of the original execution freeze. Keep the tests
    # themselves byte-identical while giving them the relocated input.
    if request.path != ROOT / "tests/test_kill_tests.py":
        yield
        return
    import run_kill_tests as runner
    from check_kill_public import PUBLIC_CONTRACT

    original_contract = runner.CONTRACT
    if (ROOT / original_contract).is_file():
        yield
        return

    public_contract = PUBLIC_CONTRACT.as_posix()
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(runner, "CONTRACT", public_contract)
        patch.setattr(runner, "REQUIRED_SOURCES", (runner.REQUIRED_SOURCES - {original_contract}) | {public_contract})
        # The two original guard tests create a synthetic freeze under tmp_path.
        patch.setattr(runner, "FREEZE", (PUBLIC_CONTRACT.parent / "test_execution_freeze.json").as_posix())
        yield
