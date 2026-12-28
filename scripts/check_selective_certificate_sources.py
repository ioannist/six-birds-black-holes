#!/usr/bin/env python3
"""SOURCE-ONLY P281 candidate. Canonical location scripts/check_selective_certificate_sources.py.

Repository sources/data receipts only. No raw helper/guard chain/compiler/member,
private export, sibling source or current cache is executed/read as authority.
The current full proof chain/numerical gate/global Theory audit stay separate.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
SELECTION='docs/sources/P281_SELECTIVE_CERTIFICATE_SOURCE_SELECTION_v02.json'
SELECTION_SHA='afc4d4a1fab73b4175c69414d4e3d1117ecb968e1c8173a2aed059c6f1341ba2'
PROMOTION='docs/sources/P281_SELECTIVE_CERTIFICATE_RECOVERY_PROMOTION.json'
BUILD='review/execution/P281_RECOVERY_OWNED_BUILD_CHECK.json'
STAGE='review/execution/P281_RECOVERY_STAGE_v01.py'
SELF='scripts/check_selective_certificate_sources.py'
SUPPLEMENT='docs/sources/P281_VENDOR_SOURCE_SUPPLEMENT.json'
AUDIT='review/execution/P281_VENDOR_AXIOM_AUDIT.lean'
SERIAL='review/execution/P281_SOURCE_CANDIDATE_v01/SERIAL_BUILD_MECHANISM.json'
PROPOSAL='review/execution/POST_P272_OWNERSHIP_PROPOSAL_v03.json'
PROPOSAL_SHA='48c2fe6bb9304c893fd2c0028f7a65ef3d6b577d6ff2dea7db00d403aa2dbaa0'
MAPPING='review/execution/POST_P272_ROOT_VIRTUAL_MAPPING_ACCEPTANCE_v01.json'
MAPPING_SHA='83f66a76ab0c7563954b2eb502c421b78dd063f66cf03b1d411900c561d51758'
BASE_GUARD='scripts/check_runtime_native_sources.py'
BASE_GUARD_SHA='5cc5d9bb811a3854676cee877e6f76b9f07820d7ee53bb529640a52a571a44a7'
MONITOR='review/execution/P71_STAGE.py'
MONITOR_SHA='2378fcc2b762185fe849d1cf39c654941652e7c08c8a999cbb7dbf6427099862'
SOFTWARE_PROPOSAL='review/execution/P265_RUNTIME_OWNERSHIP_PROPOSAL_v02.json'
SOFTWARE_PROPOSAL_SHA='1f81090a384a6437882ff6f96b1555258d962eca26639057f3fefdad7854ae4e'
JOINT='scripts/check_joint_proof_chain.py'
JOINT_SHA='928b7e8af967b0408cde631ce038b8fdfd94980ac5c1cda9ad590a0482105b2b'
ALLOWED={'propext','Classical.choice','Quot.sound'}
LIVE={'lean/SixBirdsBH/Theory.lean','scripts/check_sources.py','scripts/check_theory_integration.py','scripts/audit_lean.py','Makefile','docs/STATE.md','docs/plans/THEORY_BACKLOG.json'}
OWN={'P268_SELECTIVE_TOMOGRAPHY_AFTER': 'SixBirdsBH.Architecture.SelectiveTomography.After', 'P268_SELECTIVE_TOMOGRAPHY_BILL': 'SixBirdsBH.Architecture.SelectiveTomography.Bill', 'P268_SELECTIVE_TOMOGRAPHY_HOLE': 'SixBirdsBH.Architecture.SelectiveTomography.Hole', 'P268_SELECTIVE_TOMOGRAPHY_JOINT': 'SixBirdsBH.Architecture.SelectiveTomography.Joint', 'P268_SELECTIVE_TOMOGRAPHY_OPERATOR': 'SixBirdsBH.Architecture.SelectiveTomography.Operator', 'P268_SELECTIVE_TOMOGRAPHY_PROGRAM': 'SixBirdsBH.Architecture.SelectiveTomography.Program', 'P268_SELECTIVE_TOMOGRAPHY_REFERENCE': 'SixBirdsBH.Architecture.SelectiveTomography.Reference', 'P273_SELECTIVE_RETENTION_DEPHASE': 'SixBirdsBH.Examples.SelectiveRetention.Dephase', 'P273_SELECTIVE_RETENTION_ORIGINAL': 'SixBirdsBH.Examples.SelectiveRetention.Original', 'P273_SELECTIVE_RETENTION_RETURN': 'SixBirdsBH.Examples.SelectiveRetention.Return', 'P274_SELECTED_LAW_LAW': 'SixBirdsBH.Architecture.SelectiveLaw.Law', 'P274_SELECTED_LAW_SATURATION': 'SixBirdsBH.Architecture.SelectiveLaw.Saturation', 'P275_LITERAL_MATRIX_FIRSTCOL': 'SixBirdsBH.Certificates.NativeVacuum.FirstColumn', 'P275_LITERAL_MATRIX_NUMERIC': 'SixBirdsBH.Certificates.NativeVacuum.Numeric', 'P276_CONDITIONED_NUMERIC_CDF': 'SixBirdsBH.Decoding.ConditionedNumeric.Classical', 'P276_CONDITIONED_NUMERIC_QF': 'SixBirdsBH.Decoding.ConditionedNumeric.Quantum', 'P277_NATIVE_MATRIX_COEFFICIENT': 'SixBirdsBH.Certificates.ExactNativeMatrix.Coefficient', 'P277_NATIVE_MATRIX_SPARSE': 'SixBirdsBH.Certificates.ExactNativeMatrix.Sparse', 'P277_NATIVE_MATRIX_VACUUM': 'SixBirdsBH.Certificates.ExactNativeMatrix.Vacuum', 'P279_TAGGED_ENTROPY_PULL': 'SixBirdsBH.Evaporation.TaggedEntropy.Pull', 'P279_TAGGED_ENTROPY_SOURCE': 'SixBirdsBH.Evaporation.TaggedEntropy.Source'}
NS={'SixBirdsBH.Research.ConditionedNumeric': 'SixBirdsBH.Decoding.ConditionedNumeric', 'SixBirdsBH.Research.ExactNativeMatrix': 'SixBirdsBH.Certificates.ExactNativeMatrix', 'SixBirdsBH.Research.LiteralMatrix': 'SixBirdsBH.Certificates.NativeVacuum', 'SixBirdsBH.Research.SelectiveLawSaturation': 'SixBirdsBH.Architecture.SelectiveLaw', 'SixBirdsBH.Research.SelectiveRetention': 'SixBirdsBH.Examples.SelectiveRetention', 'SixBirdsBH.Research.SelectiveTomography': 'SixBirdsBH.Architecture.SelectiveTomography', 'SixBirdsBH.Research.TaggedEntropy': 'SixBirdsBH.Evaporation.TaggedEntropy'}
NS_ORDER=['SixBirdsBH.Research.SelectiveLawSaturation', 'SixBirdsBH.Research.SelectiveTomography', 'SixBirdsBH.Research.SelectiveRetention', 'SixBirdsBH.Research.ConditionedNumeric', 'SixBirdsBH.Research.ExactNativeMatrix', 'SixBirdsBH.Research.LiteralMatrix', 'SixBirdsBH.Research.TaggedEntropy']
VENDOR=[{'module': 'SixBirdsQGGR.Certificates.ExactMatrix', 'namespace_or_body_changes': False, 'sha256': '78fa9def29dd75ca99743b4a39baf5b1341debeb622249aff9f15fc66d9a0670', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Certificates/ExactMatrix.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Certificates/ExactMatrix.lean'}, {'module': 'SixBirdsQGGR.Certificates.ExactScalar', 'namespace_or_body_changes': False, 'sha256': 'cffec9333725dfad8984d3fa474bab31689d99d74f19314e68b1a1467d5867a4', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Certificates/ExactScalar.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Certificates/ExactScalar.lean'}, {'module': 'SixBirdsQGGR.Certificates.SparseMatrix', 'namespace_or_body_changes': False, 'sha256': '450e8cc0f0631b6a2e2a5bd11debb99dbd73b00699f99215833d682f0642dd8a', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Certificates/SparseMatrix.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Certificates/SparseMatrix.lean'}, {'module': 'SixBirdsQGGR.Parsing.FractionUnicodeData', 'namespace_or_body_changes': False, 'sha256': '155676aecef192e64840198bb589ace239fb90238bafa48a2dd908357ac97b05', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/FractionUnicodeData.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/FractionUnicodeData.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalCharacters', 'namespace_or_body_changes': False, 'sha256': '0f55cea7e7299cf31728a5709cc803d4e601d140cbae6ed2aa907a797d844159', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalCharacters.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalCharacters.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalDigits', 'namespace_or_body_changes': False, 'sha256': '5cc37261587ca51a29ada504f0e069a8f37990d590db3b022b6dbc0e4e208275', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalDigits.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalDigits.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalParser', 'namespace_or_body_changes': False, 'sha256': '8d55fc7482ed051c47432558c56ccfe116343a5ba09c635f20f704d0aa6ca38a', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalParser.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalParser.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalParserComplete', 'namespace_or_body_changes': False, 'sha256': '410b48e332a54a6d92408213147a2b4d1506ae9abefd110e117e5ddd77e058ed', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalParserComplete.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalParserComplete.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalSyntax', 'namespace_or_body_changes': False, 'sha256': 'da9a3a982b2f3850a1cff6ade6be614ed64a8ed07db4fee8ca5b026bc624c0c9', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalSyntax.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalSyntax.lean'}, {'module': 'SixBirdsQGGR.Parsing.RationalText', 'namespace_or_body_changes': False, 'sha256': 'dc0cad171976d3a65a9147d9a9eec84f12f753e26aa95fadb8e6730bcb25a1cf', 'source': 'review/exploration/P277_VENDOR_COPY/SixBirdsQGGR/Parsing/RationalText.lean', 'target': 'lean/vendor/qggr/SixBirdsQGGR/Parsing/RationalText.lean'}]
VENDOR_ORDER=['SixBirdsQGGR.Parsing.RationalDigits', 'SixBirdsQGGR.Parsing.FractionUnicodeData', 'SixBirdsQGGR.Parsing.RationalCharacters', 'SixBirdsQGGR.Parsing.RationalSyntax', 'SixBirdsQGGR.Parsing.RationalParser', 'SixBirdsQGGR.Parsing.RationalParserComplete', 'SixBirdsQGGR.Parsing.RationalText', 'SixBirdsQGGR.Certificates.ExactScalar', 'SixBirdsQGGR.Certificates.SparseMatrix', 'SixBirdsQGGR.Certificates.ExactMatrix']
ROWS=[('P268_SELECTIVE_TOMOGRAPHY_OPERATOR', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_OPERATOR_v03.json'), ('P268_SELECTIVE_TOMOGRAPHY_PROGRAM', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_PROGRAM_v02.json'), ('P268_SELECTIVE_TOMOGRAPHY_REFERENCE', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_REFERENCE_v04.json'), ('P268_SELECTIVE_TOMOGRAPHY_BILL', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_BILL_v01.json'), ('P268_SELECTIVE_TOMOGRAPHY_JOINT', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_JOINT_v03.json'), ('P268_SELECTIVE_TOMOGRAPHY_HOLE', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_HOLE_v02.json'), ('P268_SELECTIVE_TOMOGRAPHY_AFTER', 'review/exploration/P268_SELECTIVE_TOMOGRAPHY_AFTER_v01.json'), ('P273_SELECTIVE_RETENTION_DEPHASE', 'review/exploration/P273_SELECTIVE_RETENTION_DEPHASE_v03.json'), ('P273_SELECTIVE_RETENTION_ORIGINAL', 'review/exploration/P273_SELECTIVE_RETENTION_ORIGINAL_v02.json'), ('P273_SELECTIVE_RETENTION_RETURN', 'review/exploration/P273_SELECTIVE_RETENTION_RETURN_v03.json'), ('P274_SELECTED_LAW_LAW', 'review/exploration/P274_SELECTED_LAW_LAW_v01.json'), ('P274_SELECTED_LAW_SATURATION', 'review/exploration/P274_SELECTED_LAW_SATURATION_v03.json'), ('P275_LITERAL_MATRIX_FIRSTCOL', 'review/exploration/P275_LITERAL_MATRIX_FIRSTCOL_v03.json'), ('P275_LITERAL_MATRIX_NUMERIC', 'review/exploration/P275_LITERAL_MATRIX_NUMERIC_v02.json'), ('P276_CONDITIONED_NUMERIC_CDF', 'review/exploration/P276_CONDITIONED_NUMERIC_CDF_v02.json'), ('P276_CONDITIONED_NUMERIC_QF', 'review/exploration/P276_CONDITIONED_NUMERIC_QF_v02.json'), ('P277_NATIVE_MATRIX_COEFFICIENT', 'review/exploration/P277_NATIVE_MATRIX_COEFFICIENT_v02.json'), ('P277_NATIVE_MATRIX_VACUUM', 'review/exploration/P277_NATIVE_MATRIX_VACUUM_v01.json'), ('P277_NATIVE_MATRIX_SPARSE', 'review/exploration/P277_NATIVE_MATRIX_SPARSE_v01.json'), ('P279_TAGGED_ENTROPY_PULL', 'review/exploration/P279_TAGGED_ENTROPY_PULL_v02.json'), ('P279_TAGGED_ENTROPY_SOURCE', 'review/exploration/P279_TAGGED_ENTROPY_SOURCE_v02.json')]
PROTOCOLS={'P268': {'schema': 'p268-selective-tomography-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P273': {'schema': 'p273-selective-tomography-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P274': {'schema': 'p274-selective-tomography-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P275': {'schema': 'p275-selective-tomography-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P276': {'schema': 'p276-conditioned-numeric-focused-check-v1', 'keys': ['actual_Lean_source_graph', 'bindings_stable', 'child_terminal', 'child_terminal_sha256', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'descriptor_or_member_or_renderer_or_witness_calls', 'elapsed_nanoseconds', 'expected_roots', 'export', 'export_sha256', 'full_P5_complete', 'known_f_no_channel_inferred_from_family_absence', 'local_numeric_table_certificates', 'log', 'log_sha256', 'maximum_owned_compilers_observed', 'maximum_repo_compilers_observed', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P277': {'schema': 'p277-exact-native-matrix-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'private_vendor_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}, 'P279': {'schema': 'p279-selective-tomography-focused-kernel-check-v1', 'keys': ['P9_LAYER_complete', 'actual_Lean_source_graph', 'actual_raw_dependency_modules', 'bindings_stable', 'command', 'compiler_samples', 'controller_snapshot', 'controller_snapshot_sha256', 'controller_source', 'elapsed_seconds', 'environment_overrides', 'expected_roots', 'export', 'export_sha256', 'full_goal_complete', 'literal_native_packet_complete', 'log', 'log_sha256', 'maximum_descendant_compilers_observed', 'maximum_repo_compilers_observed', 'member_factory_or_numerical_evaluation', 'monitor_errors', 'private_dependencies', 'queried_root_count', 'queried_roots', 'schema', 'size5_members_evaluated', 'snapshot', 'snapshot_sha256', 'source', 'source_bindings', 'source_sha256', 'status', 'terminal_exit_code']}}
VENDOR_QUERIES=['SixBirdsQGGR.Certificate.ExactScalar.value_add', 'SixBirdsQGGR.Certificate.ExactScalar.value_neg', 'SixBirdsQGGR.Certificate.ExactScalar.value_conj', 'SixBirdsQGGR.Certificate.ExactScalar.value_mul', 'SixBirdsQGGR.Certificate.entryLookup_missing', 'SixBirdsQGGR.Certificate.entryLookup_value_sum', 'SixBirdsQGGR.Certificate.SparseData.matrix_missing', 'SixBirdsQGGR.Certificate.SparseData.matrix_stored', 'SixBirdsQGGR.Certificate.SparseData.exact_value', 'SixBirdsQGGR.Certificate.ExactMatrix.equal_sound', 'SixBirdsQGGR.Certificate.ExactMatrix.isometry_sound', 'SixBirdsQGGR.Certificate.ExactMatrix.intertwines_sound']
RAW_ACCEPTANCES={'P268': {'path': 'review/P268_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '859b4fb54daa8d03bd0133e5aa5b09d6c2940c7c5e5546cefac40b3e8600e448', 'status': 'ROOT_ACCEPTED_RAW_SELECTIVE_NATIVE_REFERENCE_HOLE_RETURN_WITH_BILL_OWNER_GAP'}, 'P273': {'path': 'review/P273_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '036d6365f7a9c6187bb676f1dac5a50bbe5dd9d06dd381e6de7b0259900d68de', 'status': 'ROOT_ACCEPTED_RAW_ORIGINAL_SOURCE_SELECTIVE_RETENTION_DISCRIMINATOR'}, 'P274': {'path': 'review/P274_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '08a0046630cfdcf9d427e2ec69cae211aed653bca6a4c456690de1f08264301e', 'status': 'ROOT_ACCEPTED_RAW_ACTUAL_SELECTED_NATIVE_EXACT_LAW_SATURATION'}, 'P275': {'path': 'review/P275_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '863eb5e09b9fe777b015e2ec3095ee2f2e318ea9fc62d0966425acf3ba5ee7ff', 'status': 'ROOT_ACCEPTED_INDEPENDENTLY_REVIEWED_RAW_ACTUAL_NUMERIC_VACUUM_MATRIX_FORMULAS'}, 'P276': {'path': 'review/P276_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '28cec4fba682900005d78c564af19f6da3e9eefbf632afada76b4e318b7f7a73', 'status': 'ROOT_ACCEPTED_RAW_ACTUAL_CONDITIONED_NUMERIC_CLASSICAL_AND_QUANTUM_SOURCE_RETURN'}, 'P277': {'path': 'review/P277_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '45c85dbf9e785324b9dbdc80652df0be4fc034a5427ac20aeec645c7344e1e66', 'status': 'ROOT_ACCEPTED_REVIEWED_RAW_MATHEMATICS'}, 'P279': {'path': 'review/P279_ROOT_RAW_ACCEPTANCE_v01.json', 'sha256': '19120d3c508caa8b908fdc368d02cc063877ca213050d27a53476312ada77488', 'status': 'ROOT_ACCEPTED_REVIEWED_RAW_MATHEMATICS'}}

def need(v,msg):
 if not v:raise ValueError(msg)
def safe(n,exists=True):
 need(type(n)is str and n and not Path(n).is_absolute() and str(Path(n))==n and '..'not in Path(n).parts and '.lake'not in Path(n).parts,'repository path')
 need(n not in LIVE and (n in {'review/execution/P248_FORMAL_INTEGRATED.json','review/execution/P248_v01_RESULT.json'}or not n.startswith(('review/execution/P231_','review/P233_','review/execution/P248_','review/P251_','review/execution/P272_','review/P272_'))),'no live registration/execution authority')
 p=ROOT/n;need(p.resolve()==p and (not exists or p.is_file()),'exact local file '+n);return p
def sha(n):return hashlib.sha256(safe(n).read_bytes()).hexdigest()
def pairs(xs):
 d={}
 for k,v in xs:need(k not in d,'duplicate JSON key');d[k]=v
 return d
def read(n):return json.loads(safe(n).read_text(),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite evidence '+x)))
def check(n,h):
 if n=='review/execution/P248_v01_RESULT.json':need(h=='1b6d5253487e5cac5340fa921860b5a399eccded611e30fa1c5e99c5143dbd85','immutable historical P248 result hash only')
 if n=='review/execution/P248_FORMAL_INTEGRATED.json':need(h=='71e318bf8a46c9759f1f00b93d735036536ffd6809caeb72e0acb9be4f49135a','immutable historical P248 hash only')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)and sha(n)==h,'source binding '+n);return safe(n)
def verify(d):
 need(type(d)is dict,'source binding map')
 for n,h in d.items():check(n,h)
def typed_equal(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return set(a)==set(b)and all(typed_equal(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(typed_equal(x,y)for x,y in zip(a,b))
 return a==b
def axes(d,nonempty=True):
 need(type(d)is dict and (d or not nonempty),'root map')
 for n,a in d.items():need(type(n)is str and n.startswith(('SixBirdsBH.','SixBirdsQGGR.')) and type(a)is list and len(a)==len(set(a))and set(a)<=ALLOWED,'qualified standard roots')
 return {n:set(a)for n,a in d.items()}
def printed(text,nonempty=True):
 need(not re.search(r'error(?:\([^\n]*\))?:|sorryAx|Lean\.ofReduceBool',text),'clean successful Lean log')
 d={}
 for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S):
  vals=[x.strip()for x in a.split(',')if x.strip()];need(n not in d or set(d[n])==set(vals),'consistent log query replay');d[n]=vals
 for n in re.findall(r"'([^']+)' does not depend on any axioms",text):need(n not in d or not d[n],'consistent empty axioms');d[n]=[]
 axes(d,nonempty);return d

def qualified_queries(text):
 namespace='';stack=[];out=[]
 for line in text.splitlines():
  begin=re.fullmatch(r'(namespace|section)(?:[ \t]+([\w.]+))?[ \t]*',line)
  if begin:
   kind,label=begin.groups();need(kind=='section'or label,'named namespace')
   stack.append((kind,label,namespace))
   if kind=='namespace':namespace=(namespace+'.'if namespace else'')+label
   continue
  end=re.fullmatch(r'end(?:[ \t]+([\w.]+))?[ \t]*',line)
  if end:
   need(stack,'balanced namespace/section end');kind,label,previous=stack.pop()
   need(end[1]is None or end[1]==label,'exact declared namespace/section end')
   namespace=previous;continue
  query=re.fullmatch(r'#print axioms[ \t]+([\w.]+)[ \t]*',line)
  if query:
   n=query[1];need(n.startswith(('SixBirdsBH.','SixBirdsQGGR.'))or namespace,'qualified raw print query')
   out.append(n if n.startswith(('SixBirdsBH.','SixBirdsQGGR.'))else namespace+'.'+n)
 need(not stack and not namespace,'closed namespace/section source')
 return out

def imports(text):return re.findall(r'^import[ \t]+([\w.]+)[ \t]*$',text,re.M)
def relocate(text):
 for a in NS_ORDER:text=text.replace(a,NS[a])
 return re.sub(r'^import[ \t]+([\w.]+)[ \t]*$',lambda m:'import '+OWN.get(m[1],m[1]),text,flags=re.M)
def mapped(n):
 for a in NS_ORDER:
  if n.startswith(a+'.'):return NS[a]+n[len(a):]
 raise ValueError('unmapped queried raw declaration '+n)
def graph(starts,virtual=None):
 virtual=virtual or {};g={};h={};todo=list(starts);vendors={r['module']:r for r in VENDOR}
 while todo:
  n=todo.pop()
  if n in g:continue
  text=virtual[n]if n in virtual else safe(n).read_text();g[n]=imports(text);h[n]=hashlib.sha256(text.encode()).hexdigest()
  for mod in g[n]:
   if mod in vendors:
    r=vendors[mod];todo.append(r['target']if r['target']in virtual else r['source']);continue
   tail=mod.replace('.','/')+'.lean';cs=['lean/'+tail,'review/exploration/'+tail]+[str(p.relative_to(ROOT))+'/'+tail for p in sorted((ROOT/'lean/vendor').iterdir())if p.is_dir()]
   found=[v for v in cs if v in virtual or safe(v,False).is_file()];need(len(found)<=1,'unique current import '+mod)
   if found:todo+=found
   else:need(mod in {'Mathlib','Lean','Init','Std'}or mod.startswith(('Mathlib.','Lean.','Init.','Std.')),'unresolved actual import '+mod)
 return dict(sorted(g.items())),dict(sorted(h.items()))
def joint_module():
 check(JOINT,JOINT_SHA);spec=importlib.util.spec_from_file_location('p281_data_only_union',safe(JOINT));j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j);return j
def base_union():
 check(BASE_GUARD,BASE_GUARD_SHA);spec=importlib.util.spec_from_file_location('p281_data_only_prior',safe(BASE_GUARD));g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 u,pins=g.qualified_union();need(joint_module().count(u)=={'modules':196,'roots':1192,'documentary_artifacts':980},'actual accepted proper base');verify(pins);return u,pins

def historical_vendor_builds(pins):
 """Authenticate the31 already observed dependency builds, never private exports."""
 exports={}
 for name,count,schema in [('review/exploration/P277_VENDOR_BUILD_v02.json',11,'p277-unchanged-raw-vendor-private-build-v1'),('review/exploration/P277_PACKAGE_OVERLAY_BUILD_v01.json',20,'p277-existing-local-package-overlay-private-build-v1')]:
  r=read(name);need(r['schema']==schema and r['status']=='PASS'and r['sources_stable']is True and r['errors']==[],'actual P277 dependency build report')
  need(type(r['actual_module_count'])is int and r['actual_module_count']==count==len(r['modules']),'actual unchanged dependency count')
  need(all(r[k]is False for k in ['canonical_vendor_or_global_edits','sibling_cache_or_helper_or_build_used','upstream_module_bytes_edited','full_goal_complete']),'historical raw dependency scope')
  verify(r['source_sha256']);verify(r['before_run_snapshots']);pins.update(r['source_sha256']);pins.update(r['before_run_snapshots']);pins[name]=sha(name)
  for row in r['modules']:
   need(type(row['actual_exit_code'])is int and row['actual_exit_code']==0 and row['monitor_errors']==[],'historical dependency actual child zero')
   check(row['source'],row['source_captured_pre_sha256']);need(row['source_current_sha256']==row['source_captured_pre_sha256'],'unchanged raw dependency source')
   check(row['log'],row['log_sha256']);check(row['child_terminal'],row['child_terminal_sha256']);child=read(row['child_terminal'])
   need(type(child['actual_exit_code'])is int and child['actual_exit_code']==0,'historical dependency child wait zero')
   need(row['export'].startswith('/tmp/')and re.fullmatch('[0-9a-f]{64}',row['export_sha256']),'historical private export metadata only')
   need(row['module']not in exports,'unique31 dependency modules');exports[row['module']]=(row['export'],row['export_sha256'])
   for n,h in [(row['log'],row['log_sha256']),(row['child_terminal'],row['child_terminal_sha256'])]:pins[n]=h
 need(len(exports)==31,'exact10new+21existing historical dependency scope')
 return exports

def raw_rows():
 check(PROPOSAL,PROPOSAL_SHA);check(MAPPING,MAPPING_SHA);p=read(PROPOSAL);accept=read(MAPPING)
 need(accept['status']=='PASS_ROOT_VIRTUAL_NAMESPACE_IMPORT_AND_VENDOR_SOURCE_MAPPING'and accept['proposal']==PROPOSAL and accept['proposal_sha256']==PROPOSAL_SHA,'root exact virtual mapping acceptance')
 need(p['own_import_module_map']==OWN and p['namespace_map']==NS and p['namespace_replacement_order']==NS_ORDER,'literal approved maps')
 need(p['module_count']==21 and p['curated_root_count']==118 and p['new_vendor_module_count']==10,'approved exact scope')
 verify(p['frozen_evidence']);pins=dict(p['frozen_evidence']);pins.update({PROPOSAL:PROPOSAL_SHA,MAPPING:MAPPING_SHA})
 need(len(p['leaves'])==21 and [(r['raw_module'],r['receipt'])for r in p['leaves']]==ROWS,'exact approved raw leaf order/receipts')
 receipts={mod:read(rp)for mod,rp in ROWS};rows=[];allroots={};vendor_exports=historical_vendor_builds(pins)
 for proposed,(mod,rp)in zip(p['leaves'],ROWS):
  r=receipts[mod];cohort=proposed['cohort'];protocol=PROTOCOLS[cohort]
  check(rp,proposed['receipt_sha256']);need(set(r)==set(protocol['keys'])and r['schema']==protocol['schema'],'explicit exact raw receipt protocol '+mod)
  need(r['status']=='PASS'and type(r['terminal_exit_code'])is int and r['terminal_exit_code']==0 and r['bindings_stable']is True,'actual raw compiler success')
  if cohort=='P276':
   need(type(r['descriptor_or_member_or_renderer_or_witness_calls'])is int and r['descriptor_or_member_or_renderer_or_witness_calls']==0 and r['known_f_no_channel_inferred_from_family_absence']is False and type(r['local_numeric_table_certificates'])is int and r['local_numeric_table_certificates']==0 and r['full_P5_complete']is False,'P276 exact source scope')
   ownkey='maximum_owned_compilers_observed';check(r['child_terminal'],r['child_terminal_sha256']);child=read(r['child_terminal']);need(type(child['actual_child_exit_code'])is int and child['actual_child_exit_code']==0,'P276 actual child wait')
   pins[r['child_terminal']]=r['child_terminal_sha256']
  else:
   ownkey='maximum_descendant_compilers_observed'
   for flag in ['P9_LAYER_complete','full_goal_complete','literal_native_packet_complete','member_factory_or_numerical_evaluation']:need(r[flag]is False,'exact raw scope flag '+flag)
   need(type(r['size5_members_evaluated'])is int and r['size5_members_evaluated']==0,'zero member evaluations')
  need(type(r[ownkey])is int and 0<=r[ownkey]<=1 and type(r['maximum_repo_compilers_observed'])is int and 0<=r['maximum_repo_compilers_observed']<=2 and r['monitor_errors']==[],'actual raw compiler counts')
  need(r['compiler_samples']and all(x['LEAN_NUM_THREADS']=='1'for x in r['compiler_samples']),'raw thread1 samples')
  need('-j1'in' '.join(r['command'])and r['command'][-2]=='../'+r['source']and r['command'][-1]==r['export'],'actual ordinary raw command')
  src='review/exploration/'+mod+'.lean';need(r['source']==proposed['source']==src,'exact raw source path');check(src,proposed['source_sha256'])
  need(r['source_sha256']==r['snapshot_sha256']==proposed['source_sha256'],'source/snapshot exact hash')
  need(check(r['snapshot'],r['snapshot_sha256']).read_bytes()==safe(src).read_bytes(),'selected snapshot bytes')
  need(r['snapshot']==proposed['raw_snapshot']and r['log']==proposed['raw_log']and r['controller_source']==proposed['raw_controller_source']and r['controller_snapshot']==proposed['raw_controller_snapshot'],'approved source roles')
  check(r['controller_snapshot'],r['controller_snapshot_sha256']);need(safe(r['controller_snapshot']).read_bytes()==safe(r['controller_source']).read_bytes(),'raw controller source/snapshot')
  actual=printed(check(r['log'],r['log_sha256']).read_text());qs=qualified_queries(safe(src).read_text())
  need(qs==r['expected_roots']and set(qs)==set(actual)and axes(actual)==axes(r['queried_roots'])==axes(proposed['raw_queried_roots']),'exact raw source/log/receipt roots')
  need(type(r['queried_root_count'])is int and r['queried_root_count']==len(actual),'actual raw count')
  verify(r['source_bindings']);pins.update(r['source_bindings'])
  rg,rh=graph([src]);need(rg==r['actual_Lean_source_graph'],'actual reached raw graph '+mod)
  deps={d for imps in rg.values()for d in imps if d in OWN};need({Path(n).stem for n in r['private_dependencies']}==deps,'historical private raw edge coverage')
  if cohort!='P276':need(set(r['actual_raw_dependency_modules'])==deps,'actual declared raw dependency graph')
  for n,h in r['private_dependencies'].items():
   dep=receipts[Path(n).stem];need(n==dep['export']and h==dep['export_sha256'],'historical selected raw export join only')
  if cohort=='P277':
   need(len(r['private_vendor_dependencies'])==31,'historical full31 dependency edge metadata')
   for n,h in r['private_vendor_dependencies'].items():need((n,h)in vendor_exports.values(),'accepted historical vendor export metadata')
  terminal=proposed['observed_terminal_or_gap'];t=read(terminal);pins[terminal]=sha(terminal)
  if proposed['observation_role']=='CHILD_WAIT_ZERO_OWNER_TOOL_TERMINAL_UNKNOWN_PRESERVED':
   need(mod=='P268_SELECTIVE_TOMOGRAPHY_BILL'and t['owner_tool_terminal_recovered']is False and t['rerun_performed']is False and type(t['controller_observed_child_wait_exit'])is int and t['controller_observed_child_wait_exit']==0,'preserved one Bill outer gap')
   need(t['receipt']==rp and t['receipt_sha256']==sha(rp)and t['log_sha256']==r['log_sha256'],'Bill gap source/child evidence')
  elif cohort=='P276':
   need(t['schema']=='p276-owner-observed-terminal-v1'and type(t['actual_tool_session_id'])is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0 and t['actual_terminal_chunk']and t['receipt']==rp and t['receipt_sha256']==sha(rp),'P276 observed outer protocol')
  elif mod=='P279_TAGGED_ENTROPY_SOURCE':
   need(set(t)=={'session_id','actual_exit_code','actual_chunk_id','owner'}and type(t['session_id'])is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0 and t['actual_chunk_id']and t['owner']=='root','literal four-key P279 observed source protocol')
  else:
   need(type(t['session_id'])is int and type(t['actual_exit_code'])is int and t['actual_exit_code']==0 and type(t['actual_terminal_chunk'])is str and t['actual_terminal_chunk']and t['receipt']==rp and t['receipt_sha256']==sha(rp),'actual observed selected outer terminal')
  text=relocate(safe(src).read_text());target='lean/'+OWN[mod].replace('.','/')+'.lean';roots={mapped(n):v for n,v in actual.items()}
  need(target==proposed['target']and hashlib.sha256(text.encode()).hexdigest()==proposed['owned_source_sha256'],'exact approved whole target')
  need(imports(safe(src).read_text())==proposed['raw_imports']and imports(text)==proposed['owned_imports']and axes(roots)==axes(proposed['owned_queried_roots']),'exact approved imports/queries')
  need(not set(allroots)&set(roots),'distinct qualified own roots');allroots.update(roots)
  row=dict(proposed);row.update(target_sha256=proposed['owned_source_sha256'],source_receipt=rp,source_receipt_sha256=proposed['receipt_sha256'],raw_queried_roots=r['queried_roots'],raw_log_queried_roots=actual,owned_queried_roots=roots)
  rows.append(row);pins.update({n:sha(n)for n in[src,rp,r['snapshot'],r['log'],r['controller_source'],r['controller_snapshot']]})
 for cohort,authority in RAW_ACCEPTANCES.items():
  need(authority==p['root_raw_acceptances'][cohort],'literal seven root acceptance pins');check(authority['path'],authority['sha256']);r=read(authority['path']);need(r['status']==authority['status'],'exact root raw acceptance status')
  verify(r['source_sha256']);pins.update(r['source_sha256']);pins[authority['path']]=authority['sha256']
  if 'queried_roots'in r:
   expected={n:v for row in rows if row['cohort']==cohort for n,v in row['raw_queried_roots'].items()};need(axes(r['queried_roots'])==axes(expected),'root raw accepted exact cohort roots')
 need(len(rows)==21 and len(allroots)==118,'actual own scope')
 return rows,allroots,pins
def expected_supplement(p):
 d=dict(p['new_vendor_source_supplement']);d.update(schema='p281-additive-unchanged-vendor-source-provenance-v1',mapping_acceptance=MAPPING,mapping_acceptance_sha256=MAPPING_SHA,proposal=PROPOSAL,proposal_sha256=PROPOSAL_SHA,existing_selected_vendor_manifest_not_modified=True,ten_new_dependency_modules_not_curated_owners=True,dependency_documentary_keys_separate_count=50);return d

def vendor_rows(pins):
 p=read(PROPOSAL);need(read(SUPPLEMENT)==expected_supplement(p),'exact additive provenance supplement, no old manifest rewrite');pins[SUPPLEMENT]=sha(SUPPLEMENT)
 v=p['new_vendor_source_supplement'];need(v['new_modules']==VENDOR and v['new_namespace_roots_unchanged']is True and v['no_existing_vendor_or_manifest_or_lakefile_changes']is True,'ten exact unchanged modules')
 check(v['old_manifest'],v['old_manifest_sha256']);check(v['old_vendor_checker'],v['old_vendor_checker_sha256']);check('lean/lakefile.toml',v['old_lakefile_sha256'])
 pins[v['old_manifest']]=v['old_manifest_sha256'];pins[v['old_vendor_checker']]=v['old_vendor_checker_sha256']
 q=v['reused_local_Quantum'];check(q['target'],q['sha256']);pins[q['target']]=q['sha256']
 for row in v['provenance_files'].values():check(row['target'],row['sha256']);pins[row['target']]=row['sha256']
 provenance='review/exploration/P277_VENDOR_COPY/SOURCE_PROVENANCE.json';check(provenance,'65492e734ba4b1329a04345288d784a61ec968ac98cc137b68824ec4b79f836d');pr=read(provenance)
 need(pr['no_upstream_project_license_terms_invented']is True and pr['canonical_vendor_or_manifests_changed']is False,'honest upstream notices and historical source-only role')
 pins[provenance]=sha(provenance)
 serial=read(SERIAL);need(serial['lean_toolchain']=='leanprover/lean4:v4.28.0'and serial['no_jobs_flag_or_environment_variable_invented']is True and serial['dependency_freshness_check_is_no_compile_and_fail_closed']is True,'real ordinary serial mechanism')
 for source in serial['installed_Lake_source_snapshots'].values():check(source['source_snapshot'],source['sha256']);pins[source['source_snapshot']]=source['sha256']
 pins[SERIAL]=sha(SERIAL);pins[AUDIT]=sha(AUDIT)
 need(imports(safe(AUDIT).read_text())==VENDOR_ORDER and re.findall(r'^#print axioms (\S+)$',safe(AUDIT).read_text(),re.M)==VENDOR_QUERIES,'separate actual relevant vendor audit program')
 by={r['module']:r for r in VENDOR};done=set();out=[]
 for mod in VENDOR_ORDER:
  r=by[mod];check(r['source'],r['sha256']);need(r['target']=='lean/vendor/qggr/'+mod.replace('.','/')+'.lean'and r['namespace_or_body_changes']is False,'unchanged original vendor roots')
  imps=imports(safe(r['source']).read_text());need(all(x not in by or x in done for x in imps),'strict vendor topological order');done.add(mod)
  out.append(dict(r,imports=imps,target_sha256=r['sha256']));pins[r['source']]=r['sha256']
 need(len(done)==10,'all10new vendor source files covered')
 return out

def derive_selection(archive,prior=None):
 rows,roots,pins=raw_rows();base,bp=base_union();pins.update(bp);vendors=vendor_rows(pins);p=read(PROPOSAL)
 virtual={r['target']:relocate(safe(r['source']).read_text())for r in rows};virtual.update({r['target']:safe(r['source']).read_text()for r in vendors})
 rg,rh=graph([r['source']for r in rows]);og,oh=graph([r['target']for r in rows],virtual)
 need(rg==p['raw_Lean_source_graph']and rh==p['raw_Lean_source_sha256']and og==p['virtual_owned_Lean_source_graph']and oh==p['virtual_owned_Lean_source_sha256'],'independent actual raw/virtual dependency graph reconstruction')
 need([len(rh),len(oh),len(set(rh)|set(oh))]==[395,395,426],'actual graph scopes')
 need(not any(n.startswith('review/exploration/')for n in oh),'proper closure contains no executable raw imports')
 prior=p['prior_owned_math_body_sha256']if prior is None else prior
 need(prior==p['prior_owned_math_body_sha256']and len(prior)==711,'complete exact approved old711 mathematical bodies');verify(prior);verify(archive)
 check(SOFTWARE_PROPOSAL,SOFTWARE_PROPOSAL_SHA);software=read(SOFTWARE_PROPOSAL)['frozen_experiment_source_sha256'];need(len(software)==659,'complete unchanged software659');verify(software);pins.update(software);pins[SOFTWARE_PROPOSAL]=SOFTWARE_PROPOSAL_SHA
 pins.update(prior);pins.update(archive);pins.update(rh);pins[MONITOR]=MONITOR_SHA;check(MONITOR,MONITOR_SHA)
 by={r['owned_module']:r for r in rows};ordered=[by[m]for m in p['ordinary_serial_new_owner_build_order']]
 done=set()
 for r in ordered:need(all(i not in by or i in done for i in imports(relocate(safe(r['source']).read_text()))),'strict owner topological build order');done.add(r['owned_module'])
 return dict(schema='p281-reviewed-selective-certificate-selection-v1',status='FROZEN_SOURCE_SELECTION_PROPER_PENDING',module_count=21,curated_root_count=118,vendor_dependency_module_count=10,vendor_dependency_documentary_count=50,vendor_axiom_queries=VENDOR_QUERIES,leaves=ordered,vendor_dependencies=vendors,own_import_module_map=OWN,foreign_import_module_map={},namespace_map=NS,namespace_replacement_order=NS_ORDER,raw_Lean_source_graph=rg,raw_Lean_source_closure=rh,owned_Lean_source_graph=og,owned_Lean_source_closure=oh,raw_source_count=len(rh),owned_source_count=len(oh),raw_and_owned_union_source_count=len(set(rh)|set(oh)),frozen_evidence=pins,prior_owned_math_source_sha256=prior,historical_registration_evidence=archive,historical_registration_current_path_not_required=True,software_preservation_role='EXECUTION_SOURCE_STABILITY_NOT_THEOREM_PREMISE',historical_software_source_sha256=software,base_counts={'modules':len(base['owners']),'roots':len(base['roots']),'documentary_artifacts':len(base['documentary'])},new_root_names=sorted(roots),existing_owned_files_modified=[],old_vendor_manifest_modified=False,mathematical_body_changes=False,private_exports_or_caches_as_current_authority=False,proper_build_complete=False,full_checkpoint_complete=False,original_rows_promoted=False,full_goal_complete=False)

def validate_selection():
 check(SELECTION,SELECTION_SHA);s=read(SELECTION);need(s==derive_selection(s['historical_registration_evidence'],s['prior_owned_math_source_sha256']),'complete actual immutable selection replay');return s


FAST_MONITOR='review/execution/P281_RECOVERY_MONITOR_v01.py'
RECOVERY_CONTRACT='review/execution/P281_RECOVERY_SOURCE_CONTRACT_v01.json'
RECOVERY_SCHEMA='review/execution/P281_RECOVERY_SCHEMA_v01.json'
RECOVERY_CHECKPOINT='review/execution/P281_RECOVERY_SOURCE_READY_v01.json'
DESIGN_CONTRACT='review/P281_FAILED_BUILD_CONTINUATION_INPUT_CONTRACT_v01.json'
DESIGN_CONTRACT_SHA='7e9909c2a679f5b9aed2e2f3750aca9d54c18f616f6c29481b9f5ebd519b5de1'
DESIGN_FREEZE='review/P281_FAILED_BUILD_CONTINUATION_DESIGN_FREEZE_v01.json'
DESIGN_FREEZE_SHA='862e38fefcbef1329f5c06e66a358786bca2d3068d47d11c468ac988d19acde1'
OLD_GUARD_SHA='dc8a6fd3c349060085cc4875d062530840dd410c076186e8140d7f724658c743'
OLD_GUARD_SNAPSHOT='review/execution/P281_GUARD_v01_snapshot.py'

def resolved_historical_bindings(bindings):
 out={}
 for name,value in bindings.items():
  need(type(name)is str and type(value)is str and re.fullmatch('[0-9a-f]{64}',value),'typed historical source pin')
  if name==SELF:
   need(value==OLD_GUARD_SHA,'sole finite old-live authority substitution')
   name=OLD_GUARD_SNAPSHOT
  need(name not in out or out[name]==value,'no historical source hash collision');out[name]=value
 verify(out);return out

def fixed_prefix():
 """Authenticate two exact OLD child zeros. Never repair an old row or sample."""
 check(DESIGN_CONTRACT,DESIGN_CONTRACT_SHA);c=read(DESIGN_CONTRACT)
 need(c['schema']=='p281-fixed-two-vendor-prefix-continuation-source-contract-v1','native fixed-prefix design')
 f=c['initial_failed_attempt'];check(f['report'],f['report_sha256']);old=read(f['report'])
 need(old['schema']=='p281-vendor-first-proper-build-v1'and old['status']=='FAIL'
      and old['exception']=="ValueError('actual single-thread worker sample')"
      and old['source_edits_during_build']is False and old['stability_errors']==[],'exact preserved failed batch')
 need(type(old['queried_root_count'])is int and old['queried_root_count']==0 and old['modules']==[]
      and old['vendor_axiom_audit']is None and old['actual_compiler_target_order']==VENDOR_ORDER[:2]
      and len(old['vendor_dependency_builds'])==2,'exact two-child prefix, zero accepted curated roots')
 check(f['observed_terminal'],f['observed_terminal_sha256']);outer=read(f['observed_terminal'])
 need(outer['owner']=='root'and type(outer['session_id'])is int and outer['session_id']==22052
      and type(outer['actual_exit_code'])is int and outer['actual_exit_code']==1
      and outer['actual_terminal_chunk']=='452194'and outer['report']==f['report']
      and outer['report_sha256']==f['report_sha256'],'observed OLD outer failure, never relabeled zero')
 need(typed_equal(old['before_run_snapshots'],f['original_before_run_snapshots'])
      and typed_equal(old['captured_prebuild_authority_sha256'],f['original_captured_authorities']),
      'exact original seven snapshots and eight control authorities')
 pins=resolved_historical_bindings(old['frozen_source_bindings'])
 pins.update(resolved_historical_bindings(old['captured_prebuild_authority_sha256']))
 verify(old['before_run_snapshots']);pins.update(old['before_run_snapshots'])
 roles={'STAGE':'review/execution/P281_STAGE.py','SELECTION':SELECTION,
        'PROMOTION':'docs/sources/P281_SELECTIVE_CERTIFICATE_PROMOTION.json','GUARD':OLD_GUARD_SNAPSHOT,
        'SUPPLEMENT':SUPPLEMENT,'AUDIT':AUDIT,'SERIAL':SERIAL}
 for role,source in roles.items():
  paths=[n for n in old['before_run_snapshots']if Path(n).name=='P281_'+role+'_v01_snapshot'+Path(source).suffix]
  need(len(paths)==1 and safe(paths[0]).read_bytes()==safe(source).read_bytes(),'whole original authority snapshot '+role)
 for i,(row,declared)in enumerate(zip(old['vendor_dependency_builds'],c['fixed_prefix'],strict=True)):
  need(type(declared['literal_index'])is int and declared['literal_index']==i and row['module']==VENDOR_ORDER[i]==declared['module'],
       'fixed prefix order')
  need(row['source']==declared['source']and row['source_sha256']==declared['source_sha256']
       and row['snapshot']==declared['original_snapshot']and row['snapshot_sha256']==declared['original_snapshot_sha256']
       and row['log']==declared['original_log']and row['log_sha256']==declared['original_log_sha256']
       and row['actual_child_terminal_record']==declared['original_child_terminal']
       and row['actual_child_terminal_record_sha256']==declared['original_child_terminal_sha256'],'all literal historical roles')
  need(row['command']==['lake','build','+'+declared['module']]and type(row['exit_code'])is int and row['exit_code']==0
       and row['monitor_exception']is None and row['environment_overrides']=={'LEAN_NUM_THREADS':'1'},'actual old ordinary child zero')
  need(type(row['maximum_descendant_compilers_observed'])is int and row['maximum_descendant_compilers_observed']==declared['original_observed_max_own']
       and type(row['maximum_repo_compilers_observed'])is int and 0<=row['maximum_repo_compilers_observed']<=2
       and typed_equal(row['compiler_samples'],declared['original_observed_samples']),'unchanged actual old observations')
  for path,h in [(row['source'],row['source_sha256']),(row['snapshot'],row['snapshot_sha256']),
                 (row['log'],row['log_sha256']),(row['actual_child_terminal_record'],row['actual_child_terminal_record_sha256'])]:
   check(path,h);pins[path]=h
  need(safe(row['source']).read_bytes()==safe(row['snapshot']).read_bytes(),'actual prefix source snapshot')
  child=read(row['actual_child_terminal_record'])
  need(child['schema']=='p281-observed-proper-child-terminal-v1','original immediate child protocol')
  for key in ['module','source','command','exit_code','monitor_exception','compiler_samples','maximum_descendant_compilers_observed',
              'maximum_repo_compilers_observed','environment_overrides','log','snapshot','elapsed_seconds']:
   need(typed_equal(child[key],row[key]),'exact old immediate child join '+key)
  need(all(child[k]is None for k in ['source_sha256','snapshot_sha256','log_sha256']),'old immediate hashes remain null')
  if i==0:
   need(row['compiler_samples']and all(w['LEAN_NUM_THREADS']=='1'for w in row['compiler_samples'])
        and typed_equal(row['lake_artifacts'],declared['original_artifacts'])and row['queried_roots']=={},'genuine sampled Digits and original five artifacts')
   pre=row['dependency_freshness_check'];need(pre['command']==['lake','--no-build','build']+['+'+m for m in imports(safe(row['source']).read_text())]
        and type(pre['actual_exit_code'])is int and pre['actual_exit_code']==0 and pre['compiler_samples']==[]
        and type(pre['maximum_descendant_compilers_observed'])is int and pre['maximum_descendant_compilers_observed']==0
        and pre['monitor_exception']is None,'actual old Digits freshness')
   for n,h in [(pre['log'],pre['log_sha256']),(pre['actual_child_terminal_record'],pre['actual_child_terminal_record_sha256'])]:check(n,h);pins[n]=h
   wait=read(pre['actual_child_terminal_record'])
   for key in ['command','actual_exit_code','elapsed_seconds','maximum_descendant_compilers_observed',
               'maximum_repo_compilers_observed','compiler_samples','monitor_exception','environment_overrides','log']:
    need(typed_equal(wait[key],pre[key]),'old import wait '+key)
   need(wait['log_sha256']is None,'old freshness receipt predates hashing')
  else:
   need(row['module']=='SixBirdsQGGR.Parsing.FractionUnicodeData'
        and row['source_sha256']=='155676aecef192e64840198bb589ace239fb90238bafa48a2dd908357ac97b05'
        and imports(safe(row['source']).read_text())==[]and qualified_queries(safe(row['source']).read_text())==[]
        and row['compiler_samples']==[]and row['maximum_descendant_compilers_observed']==0
        and 'queried_roots'not in row and 'lake_artifacts'not in row,'ONLY exact unsampled zero-import Unicode constant source')
   need(row['dependency_freshness_check']=={'status':'NO_EXPLICIT_IMPORTS_NO_PREFLIGHT_CHILD','command':None,
        'actual_exit_code':None,'actual_child_terminal_record':None,'maximum_descendant_compilers_observed':None,'monitor_exception':None},
        'original Unicode has no invented preflight')
 for name in [f['report'],f['observed_terminal'],DESIGN_CONTRACT,DESIGN_FREEZE]:pins[name]=sha(name)
 check(DESIGN_FREEZE,DESIGN_FREEZE_SHA);design=read(DESIGN_FREEZE)
 pins.update(resolved_historical_bindings(design['source_sha256']))
 return old,c,pins

def control_sources():
 return [SELF,STAGE,FAST_MONITOR,RECOVERY_CONTRACT,RECOVERY_SCHEMA,DESIGN_CONTRACT,DESIGN_FREEZE,
         SELECTION,MONITOR,SUPPLEMENT,AUDIT,SERIAL]

def expected_manifest(s):
 # The mathematical selection is untouched. New control authority is explicit.
 old,c,pins=fixed_prefix();d=dict(s);d['files']=d.pop('leaves')
 consumed=dict(s['frozen_evidence']);consumed.update(pins)
 for name in control_sources():consumed[name]=sha(name)
 d.update(schema='p281-preserved-prefix-recovery-promotion-v1',status='STAGED_EXACT_BODY_BYTES_RECOVERY_PROPER_PENDING',
  frozen_evidence=consumed,source_selection=SELECTION,source_selection_sha256=SELECTION_SHA,
  staging_script=STAGE,staging_script_sha256=sha(STAGE),source_guard=SELF,source_guard_sha256=sha(SELF),
  process_monitor=FAST_MONITOR,process_monitor_sha256=sha(FAST_MONITOR),
  raw_and_owned_Lean_source_closure=dict(s['raw_Lean_source_closure'],**s['owned_Lean_source_closure']),
  recovery_contract=RECOVERY_CONTRACT,recovery_contract_sha256=sha(RECOVERY_CONTRACT),
  historical_prefix_report=c['initial_failed_attempt']['report'],historical_prefix_report_sha256=c['initial_failed_attempt']['report_sha256'],
  historical_authority_resolution={SELF:{'historical_sha256':OLD_GUARD_SHA,'historical_snapshot':OLD_GUARD_SNAPSHOT}},
  new_compiler_target_order=c['remaining_vendor_targets']+[c['supplementary_vendor_audit']['module_label']]+c['remaining_owner_targets'],
  preserved_prefix_target_order=VENDOR_ORDER[:2],prefix_revalidation_command=c['required_new_revalidation']['command'])
 return d

def artifact_keys(mod):
 tail=mod.replace('.','/');return {f'lean/.lake/build/lib/lean/{tail}{x}'for x in['.olean','.ilean','.trace']}|{f'lean/.lake/build/ir/{tail}{x}'for x in['.c','.setup.json']}

def validate_monitor(telemetry,allow_compiler,expected_source_count):
 need(set(telemetry)=={'schema','requested_sample_interval_ns','requested_source_interval_ns','ready_before_child',
      'ready_ns','child_pid_published_ns','child_pid','sample_count','process_snapshots','actual_sample_gaps_ns',
      'maximum_actual_sample_gap_ns','maximum_descendant_compilers_observed','maximum_repo_compilers_observed',
      'compiler_samples','sampler_errors','source_watcher_errors','source_walks','source_file_count','source_stat_checks',
      'process_sampler_joined','source_watcher_joined','join_completed_ns','source_sampling_decoupled',
      'unobserved_worker_coverage_claimed'},'closed actual monitor protocol')
 need(telemetry['schema']=='p281-independent-process-and-source-monitor-v1'and telemetry['ready_before_child']is True
      and telemetry['source_sampling_decoupled']is True and telemetry['unobserved_worker_coverage_claimed']is False,
      'actual independent ready sampler, no complete-coverage claim')
 need(telemetry['requested_sample_interval_ns']==20_000_000 and type(telemetry['requested_sample_interval_ns'])is int
      and telemetry['requested_source_interval_ns']==100_000_000 and type(telemetry['requested_source_interval_ns'])is int,'literal sampler cadence')
 rows=telemetry['process_snapshots'];need(type(rows)is list and rows and type(telemetry['sample_count'])is int
      and telemetry['sample_count']==len(rows),'actual process sampling ledger')
 starts=[];workers={};own=repo=0
 for row in rows:
  need(set(row)=={'begin_ns','end_ns','ancestor_pid','owned_pids','repository_pids','worker_samples'},'closed process snapshot')
  need(type(row['begin_ns'])is int and type(row['end_ns'])is int and 0<=row['begin_ns']<=row['end_ns'],'actual monotonic sample stamps')
  need(row['ancestor_pid']is None or type(row['ancestor_pid'])is int and row['ancestor_pid']==telemetry['child_pid'],
       'only actual published descendant anchor')
  need(all(type(v)is int and v>0 for k in ['owned_pids','repository_pids']for v in row[k]),'typed actual PIDs')
  need(len(row['owned_pids'])==len(set(row['owned_pids']))and len(row['repository_pids'])==len(set(row['repository_pids']))
       and set(row['owned_pids'])<=set(row['repository_pids'])and (row['ancestor_pid']is not None or row['owned_pids']==[]),
       'unique real repository/descendant sets, no descendants before publication')
  need(len(row['worker_samples'])==len(row['owned_pids'])
       and {w['pid']for w in row['worker_samples']}==set(row['owned_pids']),'one actual environment observation per owned process')
  own=max(own,len(row['owned_pids']));repo=max(repo,len(row['repository_pids']));starts.append(row['begin_ns'])
  for worker in row['worker_samples']:
   need(set(worker)=={'pid','command','LEAN_NUM_THREADS'},'closed sampled worker record')
   need(type(worker['pid'])is int and worker['pid']in row['owned_pids']and type(worker['command'])is str
        and worker['command'].split()and Path(worker['command'].split()[0]).name=='lean'and'--server'not in worker['command']
        and worker['LEAN_NUM_THREADS']in{'1','process exited before environment sample'},'actual sampled non-server Lean worker')
   workers.setdefault(worker['pid'],worker)
 need(starts==sorted(starts),'chronological process samples')
 gaps=[b-a for a,b in zip(starts,starts[1:])]
 need(typed_equal(telemetry['actual_sample_gaps_ns'],gaps)and type(telemetry['maximum_actual_sample_gap_ns'])is int
      and telemetry['maximum_actual_sample_gap_ns']==max(gaps,default=0),'derived actual cadence/gaps')
 need(type(telemetry['maximum_descendant_compilers_observed'])is int and telemetry['maximum_descendant_compilers_observed']==own
      and own<=(1 if allow_compiler else 0)and type(telemetry['maximum_repo_compilers_observed'])is int
      and telemetry['maximum_repo_compilers_observed']==repo and repo<=2,'actual compiler caps')
 need(typed_equal(list(workers.values()),telemetry['compiler_samples'])and telemetry['sampler_errors']==[]
      and telemetry['source_watcher_errors']==[]and telemetry['process_sampler_joined']is True
      and telemetry['source_watcher_joined']is True,'no watcher or joining failure')
 need(type(telemetry['ready_ns'])is int and telemetry['ready_ns']==rows[0]['end_ns']and rows[0]['ancestor_pid']is None
      and type(telemetry['child_pid_published_ns'])is int and type(telemetry['join_completed_ns'])is int
      and telemetry['ready_ns']<=telemetry['child_pid_published_ns']<=telemetry['join_completed_ns']
      and type(telemetry['child_pid'])is int and telemetry['child_pid']>0,'actual child publication and readiness')
 need(type(expected_source_count)is int and expected_source_count>0 and type(telemetry['source_file_count'])is int
      and telemetry['source_file_count']==expected_source_count and telemetry['source_walks'],
      'nonempty full source walk bound to every actual frozen input')
 for walk in telemetry['source_walks']:
  need(set(walk)=={'begin_ns','end_ns','files_checked'}and type(walk['begin_ns'])is int and type(walk['end_ns'])is int
       and 0<walk['begin_ns']<=walk['end_ns']and type(walk['files_checked'])is int
       and walk['files_checked']==expected_source_count,'typed complete actual source walk')
 need(telemetry['join_completed_ns']>=max(r['end_ns']for r in rows)
      and telemetry['join_completed_ns']>=max(w['end_ns']for w in telemetry['source_walks']),
      'actual join after every sampler/source-watcher operation')
 need(type(telemetry['source_stat_checks'])is int and telemetry['source_stat_checks']==sum(w['files_checked']for w in telemetry['source_walks']),
      'actual independent source-walk accounting')
 if allow_compiler:need(workers,'future proof/vendor/audit child requires an actual sampled worker')
 else:need(not workers and own==0,'no-build command observed zero owned compilers')

def validate_new_wait(row,command,allow_compiler,expected_source_count):
 need(row['command']==command and type(row['exit_code'])is int and row['exit_code']==0 and row['monitor_exception']is None
      and row['environment_overrides']=={'LEAN_NUM_THREADS':'1'},'actual NEW ordinary child zero')
 need(type(row['elapsed_nanoseconds'])is int and row['elapsed_nanoseconds']>0
      and type(row['elapsed_seconds'])in{int,float}and row['elapsed_seconds']>=0,'typed actual timing metadata')
 validate_monitor(row['monitor_telemetry'],allow_compiler,expected_source_count)
 for key in ['compiler_samples','maximum_descendant_compilers_observed','maximum_repo_compilers_observed']:
  need(typed_equal(row[key],row['monitor_telemetry'][key]),'row to actual monitor '+key)
 check(row['actual_child_terminal_record'],row['actual_child_terminal_record_sha256']);child=read(row['actual_child_terminal_record'])
 keys={'schema','command','exit_code','actual_child_pid','actual_wait_monotonic_ns','elapsed_nanoseconds','elapsed_seconds',
       'log','log_sha256','maximum_descendant_compilers_observed','maximum_repo_compilers_observed',
       'compiler_samples','monitor_exception','monitor_telemetry','environment_overrides'}
 if allow_compiler:keys|={'module','source','source_sha256','snapshot','snapshot_sha256'}
 need(set(child)==keys,'closed FULL mandatory immediate child record, never schema-only acceptance')
 need(child['schema']=='p281-recovery-immediate-child-terminal-v1','new versioned immediate wait protocol')
 for key,value in child.items():
  if key=='schema':continue
  if key in ['source_sha256','snapshot_sha256','log_sha256']:need(value is None,'immediate child record predates hashing')
  else:need(key in row and typed_equal(value,row[key]),'exact new immediate wait join '+key)
 need(type(row['actual_wait_monotonic_ns'])is int and type(row['actual_child_pid'])is int
      and row['actual_child_pid']==row['monitor_telemetry']['child_pid']
      and row['monitor_telemetry']['child_pid_published_ns']<=row['actual_wait_monotonic_ns']<=row['monitor_telemetry']['join_completed_ns'],
      'actual wait captured before joins and every posthash')
 check(row['log'],row['log_sha256'])

def validate_new_build(row,mod,target,roots,expected_source_count,is_audit=False):
 need(row['module']==mod and row['source']==target,'literal new compiler target/source')
 command=['lake','env','lean','-j1','../'+AUDIT]if is_audit else['lake','build','+'+mod]
 validate_new_wait(row,command,True,expected_source_count);check(target,row['source_sha256'])
 need(check(row['snapshot'],row['snapshot_sha256']).read_bytes()==safe(target).read_bytes(),'source-equal NEW snapshot')
 actual=printed(safe(row['log']).read_text(),False)
 need(axes(row['queried_roots'],False)==axes(roots,False)and all(n in actual and set(actual[n])==set(v)for n,v in roots.items()),
      'actual relevant new standard-axiom query roots')
 need(row['lake_artifacts']=={}if is_audit else set(row['lake_artifacts'])==artifact_keys(mod)
      and all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for h in row['lake_artifacts'].values()),'documentary artifacts, no cache reads')
 if not is_audit:
  pre=row['dependency_freshness_check'];imps=imports(safe(target).read_text())
  if not imps:
   need(pre=={'status':'NO_EXPLICIT_IMPORTS_NO_PREFLIGHT_CHILD','command':None,'actual_exit_code':None,
        'actual_child_terminal_record':None,'maximum_descendant_compilers_observed':None,'monitor_exception':None},'honest no-import/no-command role')
  else:validate_new_wait(pre,['lake','--no-build','build']+['+'+m for m in imps],False,expected_source_count)

def validate_proper(m):
 b=read(BUILD);need(set(b)==set(read(RECOVERY_SCHEMA)['proper_report_keys']),'closed full continuation report protocol')
 need(b['schema']=='p281-preserved-prefix-continuation-proper-build-v1'and b['status']=='PASS'
      and b['exception']is None and b['stability_errors']==[]and b['source_edits_during_build']is False,'whole new continuation success')
 old,c,oldpins=fixed_prefix()
 need(typed_equal(b['reused_prefix_rows'],old['vendor_dependency_builds'])and b['historical_failed_report']==c['initial_failed_attempt']['report']
      and b['historical_failed_report_sha256']==c['initial_failed_attempt']['report_sha256']
      and b['historical_outer_exit_code']==1 and type(b['historical_outer_exit_code'])is int,'exact unchanged prefix and preserved outer failure')
 need(type(b['new_compiler_invocation_count'])is int and b['new_compiler_invocation_count']==30
      and type(b['reused_compiler_invocation_count'])is int and b['reused_compiler_invocation_count']==2
      and len(b['new_vendor_dependency_builds'])==8 and len(b['modules'])==21 and b['module_count']==21
      and type(b['module_count'])is int and b['queried_root_count']==118 and type(b['queried_root_count'])is int,'exact full distinct attempt counts')
 need(all(b[k]is False for k in ['full_checkpoint_complete','original_rows_promoted','full_goal_complete'])
      and b['historical_unicode_worker_sampling_incomplete']is True,'scope and unfilled historical sampling gap')
 authority={n:sha(n)for n in control_sources()+[PROMOTION,RECOVERY_CHECKPOINT]}
 need(typed_equal(b['captured_prebuild_authority_sha256'],authority)and b['report_authority_hash_role']=='CAPTURED_BEFORE_CONTINUATION',
      'current controls are separately captured, never old hashes under live current names')
 need(b['promotion_manifest']==PROMOTION and b['promotion_manifest_sha256']==sha(PROMOTION)
      and b['staging_script_sha256']==m['staging_script_sha256']==sha(STAGE),'current continuation promotion/controller')
 required=dict(m['frozen_evidence']);required.update(m['raw_and_owned_Lean_source_closure']);required.update(authority)
 required.update({r['target']:r['sha256']for r in m['vendor_dependencies']})
 required.update(read(RECOVERY_CHECKPOINT)['source_sha256'])
 need(all(b['frozen_source_bindings'].get(n)==h for n,h in required.items()),'complete current consumed authority/source coverage')
 verify(b['frozen_source_bindings']);verify(b['before_run_snapshots'])
 need(len(b['before_run_snapshots'])==len(authority),'snapshot EVERY consumed current control authority')
 for source,h in authority.items():
  need(set(b['before_run_snapshot_roles'])==set(authority),'every exact authority snapshot role')
  name=b['before_run_snapshot_roles'][source]
  need(b['before_run_snapshots'].get(name)==h and safe(name).read_bytes()==safe(source).read_bytes(),
       'actual source-equal before snapshot '+source)
 check(b['execution_approval'],b['execution_approval_sha256']);approval=read(b['execution_approval'])
 need(approval['schema']=='p281-root-preserved-prefix-continuation-go-v1'
      and approval['status']=='ROOT_AUTHORIZED_PRESERVED_PREFIX_CONTINUATION'
      and approval['controller_source_sha256']==sha(STAGE)and approval['guard_source_sha256']==sha(SELF)
      and approval['source_checkpoint_sha256']==sha(RECOVERY_CHECKPOINT)
      and typed_equal(approval['source_sha256'],read(RECOVERY_CHECKPOINT)['source_sha256'])
      and approval['scoring_authorized']is False and approval['member_or_factory_calls_authorized']is False,
      'actual external approval matches complete reviewed source candidate')
 need(b['frozen_source_bindings'].get(b['execution_approval'])==b['execution_approval_sha256'],'actual approval is a frozen consumed authority')
 validate_new_wait(b['prefix_revalidation'],c['required_new_revalidation']['command'],False,len(b['frozen_source_bindings']))
 check(b['post_revalidation_artifact_record'],b['post_revalidation_artifact_record_sha256'])
 observed_record=read(b['post_revalidation_artifact_record'])
 need(typed_equal(observed_record,{'schema':'p281-post-revalidation-prefix-artifacts-v1','phase':'POST_REVALIDATION',
      'observations':b['post_revalidation_artifact_observations']}),'separate exact LATER observation record')
 observations=b['post_revalidation_artifact_observations'];need(len(observations)==2,'two later prefix observations')
 for i,(observation,declared)in enumerate(zip(observations,c['fixed_prefix'],strict=True)):
  need(observation['phase']=='POST_REVALIDATION'and observation['module']==VENDOR_ORDER[i]
       and observation['historical_build_artifacts_claimed']is False and type(observation['observed_monotonic_ns'])is int
       and observation['observed_monotonic_ns']>=b['prefix_revalidation']['monitor_telemetry']['join_completed_ns']
       and set(observation['artifacts'])==set(declared['post_revalidation_artifact_keys'])
       and all(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)for h in observation['artifacts'].values()),'actual LATER five documentary observations')
  need(observation['source_sha256']==declared['source_sha256']and observation['source_bindings']==b['frozen_source_bindings'],
       'later observation source context')
  if i==0:need(observation['artifacts']==declared['original_artifacts'],'Digits five must equal actual old five')
 suffix=[r['module']for r in b['new_vendor_dependency_builds']]+['P281_VENDOR_AXIOM_AUDIT']+[r['module']for r in b['modules']]
 expected=c['remaining_vendor_targets']+['P281_VENDOR_AXIOM_AUDIT']+c['remaining_owner_targets']
 need(suffix==b['actual_new_compiler_target_order']==expected and b['logical_compiler_target_order']==VENDOR_ORDER[:2]+expected,
      'per-attempt actual order and derived logical coverage, never one 32-child attempt')
 need(typed_equal(b['actual_new_child_launches'],[{'module':r['module'],'actual_child_pid':r['actual_child_pid'],
      'actual_child_exit_code':r['exit_code']}for r in b['new_vendor_dependency_builds']+[b['vendor_axiom_audit']]+b['modules']]),
      'actual thirty Popen/wait triples match every ordered NEW child row')
 need(typed_equal(b['per_attempt_target_orders'],[{'attempt':'P281_OWNED_BUILD_v01','actual_outer_exit_code':1,'targets':VENDOR_ORDER[:2]},
      {'attempt':b['attempt_label'],'actual_outer_exit_code':None,'targets':suffix}]),
      'new outer exit is supplied only by later external owner receipt')
 for row,item in zip(b['new_vendor_dependency_builds'],m['vendor_dependencies'][2:],strict=True):
  validate_new_build(row,item['module'],item['target'],{},len(b['frozen_source_bindings']))
 audit=b['vendor_axiom_audit'];need(set(audit['queried_roots'])==set(VENDOR_QUERIES),'twelve separate supplementary roots')
 validate_new_build(audit,'P281_VENDOR_AXIOM_AUDIT',AUDIT,audit['queried_roots'],len(b['frozen_source_bindings']),True)
 for row,item in zip(b['modules'],m['files'],strict=True):
  validate_new_build(row,item['owned_module'],item['target'],item['owned_queried_roots'],len(b['frozen_source_bindings']))
 need(b['dependency_preflights']==[r['dependency_freshness_check']for r in b['new_vendor_dependency_builds']+b['modules']
      if imports(safe(r['source']).read_text())],'complete NEW immediate-import preflight ledger')
 receipt=read(b['observed_outer_terminal_record'])
 need(receipt['schema']=='p281-recovery-owner-observed-terminal-v1'and receipt['owner']=='root'
      and type(receipt['session_id'])is int and receipt['session_id']>0 and type(receipt['actual_exit_code'])is int
      and receipt['actual_exit_code']==0 and type(receipt['actual_terminal_chunk'])is str and receipt['actual_terminal_chunk']
      and receipt['report']==b['versioned_report']and receipt['report_sha256']==sha(BUILD)==sha(b['versioned_report'])
      and receipt['controller_source_sha256']==sha(STAGE),'actual new observed owner terminal required before proper acceptance')
 return b

def packet_data(require_proper):
 s=validate_selection();m=read(PROMOTION);need(m==expected_manifest(s),'exact current recovery promotion replay')
 for row in m['files']:need(safe(row['target']).read_text()==relocate(safe(row['source']).read_text()),'whole exact source relocation')
 for row in m['vendor_dependencies']:need(check(row['target'],row['sha256']).read_bytes()==safe(row['source']).read_bytes(),
      'all ten unchanged canonical vendor bodies')
 base,pins=base_union();pins.update(m['frozen_evidence']);pins.update(m['owned_Lean_source_closure'])
 pins.update({n:sha(n)for n in control_sources()+[PROMOTION,RECOVERY_CHECKPOINT]})
 union=None;dependency_documentary={}
 if require_proper:
  b=validate_proper(m);pins.update(b['frozen_source_bindings']);pins.update(b['before_run_snapshots']);pins[BUILD]=sha(BUILD)
  pins[b['versioned_report']]=sha(b['versioned_report'])
  pins[b['observed_outer_terminal_record']]=sha(b['observed_outer_terminal_record'])
  pins[b['execution_approval']]=b['execution_approval_sha256']
  for row in b['modules']+b['new_vendor_dependency_builds']+[b['vendor_axiom_audit'],b['prefix_revalidation']]:
   for name,h in [(row['log'],row['log_sha256']),(row['actual_child_terminal_record'],row['actual_child_terminal_record_sha256'])]:pins[name]=h
   if 'snapshot'in row:pins[row['snapshot']]=row['snapshot_sha256']
   if 'dependency_freshness_check'in row:
    pre=row['dependency_freshness_check']
    if pre['command']is not None:
     pins[pre['log']]=pre['log_sha256'];pins[pre['actual_child_terminal_record']]=pre['actual_child_terminal_record_sha256']
  pins[b['post_revalidation_artifact_record']]=b['post_revalidation_artifact_record_sha256']
  for observation in b['post_revalidation_artifact_observations']:
   need(not set(dependency_documentary)&set(observation['artifacts']),'unique later prefix artifact metadata')
   dependency_documentary.update(observation['artifacts'])
  for row in b['new_vendor_dependency_builds']:
   need(not set(dependency_documentary)&set(row['lake_artifacts']),'unique new dependency artifact metadata')
   dependency_documentary.update(row['lake_artifacts'])
  need(len(dependency_documentary)==50,'fifty dependency documentary keys, separate from owned union')
  j=joint_module();new=j.packet(j.own_descriptor(PROMOTION,BUILD,SELECTION,21,118),pins)
  need(not set(base['owners'])&set(new['owners'])and not set(base['roots'])&set(new['roots']),'new qualified owner/root disjointness')
  union=j.combine([base,new]);need(j.count(union)=={'modules':217,'roots':1310,'documentary_artifacts':1085},
       'actual full qualified owner union excludes supplementary vendor queries/artifacts')
 verify(pins);return s,union,dict(sorted(pins.items())),dependency_documentary

def check_sources(require_proper=True):
 need(type(require_proper)is bool,'literal proper requirement');s,u,pins,dep=packet_data(require_proper)
 return dict(schema='p281-preserved-prefix-selective-certificate-source-check-v2',
  status='PASS_OWNED_SELECTIVE_CERTIFICATE_SOURCES'if require_proper else'PASS_SELECTIVE_CERTIFICATE_SOURCES_PROPER_PENDING',
  module_count=21,curated_root_count=118,vendor_dependency_module_count=10,
  vendor_dependency_documentary_count=len(dep)if require_proper else None,proper_checked=require_proper,
  combined_counts=joint_module().count(u)if u else None,source_sha256=pins,
  preserved_actual_old_prefix_children=2,new_actual_compiler_children=30 if require_proper else None,
  historical_unicode_worker_sampling_incomplete=True,full_checkpoint_complete=False,
  original_rows_promoted=False,full_goal_complete=False)

def qualified_union():
 s,u,pins,dep=packet_data(True);return u,pins

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--sources-only',action='store_true');p.add_argument('--check-config',action='store_true')
 a=p.parse_args();result=validate_selection()if a.check_config else check_sources(not a.sources_only)
 print(json.dumps(result,indent=2,sort_keys=True))
