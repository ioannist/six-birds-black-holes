#!/usr/bin/env python3
"""Independent exact audit of one NEW two-wire native coherent-depth pair.

The producer owns its matrix loops. This auditor instead uses P51 amplitude
propagation, matrix arithmetic, and discarded-coordinate partial trace, plus
native_grid's exact real order. No old fixture/check/model entry point runs.
The owner Root performs the first execution and certificate generation.
"""
import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from six_birds_bh import native_depth as producer
from six_birds_bh import native_grid as grid
import check_status_core as exact

SCHEMA = "native-coherent-depth-paired-exact-v1"
SOURCES = ("src/six_birds_bh/native_depth.py", "scripts/check_native_depth.py",
           "src/six_birds_bh/native_grid.py", "scripts/check_status_core.py")
LANGUAGE_SOURCES = ("lean/SixBirdsBH/Decoding/Language.lean",
                    "lean/SixBirdsBH/Decoding/LocalLayers.lean",
                    "lean/SixBirdsBH/Decoding/CoherentCircuit.lean")
NAMES = ("h", "s", "sdg", "x", "z", "t", "tdg")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def same(got, wanted, label):
    """Closed, type-sensitive structural equality, including bool/int separation."""
    need(type(got) is type(wanted), label + ": exact type")
    if isinstance(wanted, dict):
        need(set(got) == set(wanted), label + ": closed keys")
        for key in wanted:
            same(got[key], wanted[key], label + "." + key)
    elif isinstance(wanted, list):
        need(len(got) == len(wanted), label + ": length")
        for index, (left, right) in enumerate(zip(got, wanted)):
            same(left, right, label + "[" + str(index) + "]")
    else:
        need(got == wanted, label + ": value")


def keys(record, expected, label):
    need(type(record) is dict and set(record) == set(expected), label + ": closed record")


def matrix(got, wanted, label):
    same(got, exact.enc(wanted), label)


def scalar(got, wanted, label):
    same(got, exact.es(wanted), label)


def expected_layers():
    # Deliberately not the producer's subset enumeration: independent product
    # construction gives 14 singletons,49 two-single layers,2 CX layers.
    singletons = [((name, wire),) for wire in (0, 1) for name in NAMES]
    doubles = [((left, 0), (right, 1)) for left in NAMES for right in NAMES]
    return singletons + doubles + [(("cx", 0, 1),), (("cx", 1, 0),)]


def word_key(layers):
    need(type(layers) is list, "literal list of gate layers")
    result = []
    allowed = set(NAMES) | {"cx"}
    for layer in layers:
        need(type(layer) is list and 1 <= len(layer) <= 2, "nonempty two-wire layer")
        support = set()
        tokens = []
        for token in layer:
            need(type(token) is list and len(token) in (2, 3), "literal primitive token")
            need(type(token[0]) is str and token[0] in allowed, "original primitive alphabet")
            need(len(token) == (3 if token[0] == "cx" else 2), "primitive arity")
            need(all(type(w) is int and w in (0, 1) for w in token[1:]), "literal physical endpoints")
            need(len(set(token[1:])) == len(token)-1, "distinct CX endpoints")
            need(not (support & set(token[1:])), "disjoint layer supports")
            support |= set(token[1:])
            tokens.append(tuple(token))
        result.append(tuple(sorted(tokens)))
    return tuple(result)


def flatten(layers):
    return [token[:] for layer in layers for token in layer]


def ref_lift_tokens(tokens):
    return [[token[0], *(wire+1 for wire in token[1:])] for token in tokens]


def bell():
    vector = [[exact.q(0, Fraction(1, 2)) if i in (0, 3) else exact.Z] for i in range(4)]
    return exact.pure(vector)


def source_checks(records):
    keys(records, ("T_then_CX", "CX_only"), "source pair")
    initial = [[exact.q(0, Fraction(1, 2)) if i in (0, 6) else exact.Z] for i in range(8)]
    omega = exact.q(0, Fraction(1, 2), 0, Fraction(1, 2))
    result = {}
    for name, tokens, phase in (
        ("T_then_CX", [["t", 0], ["cx", 0, 1]], omega),
        ("CX_only", [["cx", 0, 1]], exact.O),
    ):
        record = records[name]
        keys(record, ("native_word", "unitary", "all_phase_fixed_columns", "initial_Ref_D_Z_ket",
                      "encoded_Ref_D_Z_ket", "encoded_Ref_D_Z_density"), "physical source")
        same(record["native_word"], tokens, "literal native positive word")
        unitary = exact.propagate(2, tokens)
        literal = [[exact.O, exact.Z, exact.Z, exact.Z],
                   [exact.Z, exact.O, exact.Z, exact.Z],
                   [exact.Z, exact.Z, exact.Z, phase],
                   [exact.Z, exact.Z, phase, exact.Z]]
        need(unitary == literal, "all source columns, including unused columns and phases")
        matrix(record["unitary"], literal, "literal complete source matrix")
        same(record["all_phase_fixed_columns"], [exact.enc(exact.col(literal, j)) for j in range(4)],
             "all phase-fixed source columns")
        need(exact.mm(exact.dag(unitary), unitary) == exact.eye(4), "source is unitary")
        matrix(record["initial_Ref_D_Z_ket"], initial, "actual Bell Ref,D and pure-zero Z input")
        ket = exact.mm(exact.propagate(3, ref_lift_tokens(tokens)), initial)
        closed = [[exact.Z] for _ in range(8)]
        closed[0][0] = exact.q(0, Fraction(1, 2))
        closed[7][0] = exact.mul(phase, exact.q(0, Fraction(1, 2)))
        need(ket == closed, "literal GHZ phase and external reference convention")
        matrix(record["encoded_Ref_D_Z_ket"], closed, "encoded complete Ref ket")
        density = exact.pure(ket)
        matrix(record["encoded_Ref_D_Z_density"], density, "encoded complete Ref density")
        result[name] = unitary, density, ket
    return result


def independent_kraus(unitary, output):
    result = []
    for discarded_value in range(2):
        operator = exact.zeros(2, 4)
        for physical_row in range(4):
            if exact.bit(physical_row, 2, 1-output) == discarded_value:
                operator[exact.bit(physical_row, 2, output)] = unitary[physical_row][:]
        result.append(operator)
    return result


def pulled_effect(operators):
    projector = [[exact.O, exact.Z], [exact.Z, exact.Z]]
    result = exact.zeros(4)
    for operator in operators:
        result = exact.ma(result, exact.mm(exact.mm(exact.dag(operator), projector), operator))
    return result


def responses(effect, unitary):
    pulled = exact.mm(exact.mm(exact.dag(unitary), effect), unitary)
    result = [pulled[column][column] for column in (0, 2)]
    for value in result:
        need(grid.compare_real(value, 0) >= 0 and grid.compare_real(value, 1) <= 0,
             "actual effect response is an exact probability")
    return result


def polynomial(values):
    return exact.add(exact.sub(exact.O, values[0]), values[1])


def check_code(record, sources, label):
    keys(record, ("layers", "depth", "output", "ancillas", "measurements", "classical_stage", "unitary",
                  "channel_kraus", "output_zero_effect", "properness", "sources"), label)
    key = word_key(record["layers"])
    same(record["depth"], len(key), label + " gate-layer depth")
    same(record["ancillas"], 0, label + " ancillary charge")
    same(record["measurements"], 0, label + " measurement charge")
    same(record["classical_stage"], False, label + " no classical stage")
    output = record["output"]
    need(type(output) is int and output in (0, 1), "one selected physical output")
    tokens = flatten(record["layers"])
    unitary = exact.propagate(2, tokens)
    matrix(record["unitary"], unitary, label + " independently propagated decoder")
    need(exact.mm(exact.dag(unitary), unitary) == exact.eye(4), "decoder isometry")
    operators = independent_kraus(unitary, output)
    same(record["channel_kraus"], [exact.enc(k) for k in operators], label + " actual discarded-wire Kraus")
    need(exact.gram(operators) == exact.eye(4), "actual decoder channel is complete")
    effect = pulled_effect(operators)
    matrix(record["output_zero_effect"], effect, label + " pulled-back actual output effect")
    need(effect == exact.dag(effect), "pulled effect is Hermitian")
    # Literal native H,S,S,H acts as X on physical diary, including phases.
    diary_x = exact.propagate(2, [["h", 0], ["s", 0], ["s", 0], ["h", 0]])
    literal_x = [[exact.O if row == (col ^ 2) else exact.Z for col in range(4)] for row in range(4)]
    need(diary_x == literal_x, "native HSSH is the exact full diary-X matrix")
    keys(record["properness"], ("identity", "native_HSSH_diary_X", "sum"), "properness record")
    polys = []
    for point, matrix_u in (("identity", exact.eye(4)), ("native_HSSH_diary_X", diary_x)):
        values = responses(effect, matrix_u)
        value = polynomial(values)
        same(record["properness"][point], dict(responses=[exact.es(x) for x in values], p_E=exact.es(value)),
             label + " quadratic response at " + point)
        polys.append(value)
    need(exact.add(*polys) == exact.q(2), "every fixed decoder polynomial is proper: p(I)+p(X)=2")
    scalar(record["properness"]["sum"], exact.q(2), label + " exact properness sum")
    need(any(grid.compare_real(value, 1) >= 0 for value in polys), "a concrete nonzero properness point")
    keys(record["sources"], sources, "unchanged decoder on the same two source states")
    returned = {}
    joint_decoder = exact.propagate(3, ref_lift_tokens(tokens))
    for source, (source_u, _source_density, source_ket) in sources.items():
        values = responses(effect, source_u)
        # The producer propagates the full density; independently propagate
        # this already checked pure joint ket, then trace the discarded bit.
        decoded_ket = exact.mm(joint_decoder, source_ket)
        density = exact.partial(exact.pure(decoded_ket), 3, (0, output+1))
        fidelity = exact.tr(exact.mm(bell(), density))
        exact_success = density == bell()
        need((fidelity == exact.O) == exact_success, "unit pure fidelity agrees with exact Bell equality")
        same(record["sources"][source], dict(reference_output=exact.enc(density), fidelity=exact.es(fidelity),
             exact_success=exact_success, output_zero_probabilities=[exact.es(x) for x in values],
             p_E=exact.es(polynomial(values))), label + " actual source return " + source)
        # Compare the quadratic response to actual basis evolution and physical output trace.
        encoded = exact.mm(unitary, source_u)
        for i, column in enumerate((0, 2)):
            basis_output = exact.partial(exact.pure(exact.col(encoded, column)), 2, (output,))
            need(values[i] == basis_output[0][0], "quadratic r_E equals actual output probability")
        if exact_success:
            need(polynomial(values) == exact.Z, "coherent success implies the necessary polynomial zero")
        returned[source] = fidelity
    return key, output, returned


def audit_model(model):
    keys(model, ("schema", "physical", "language", "sources", "codes", "exact_envelopes", "depth_two_witness",
                 "matched_depth_one_witness", "tolerance_control", "scope"), "new paired fixture")
    same(model["schema"], SCHEMA, "schema")
    same(model["physical"], dict(N=2, m=1, k=0, diary=0, blank=1, full_radiation_clock=2,
         reference_is_external=True, basis_order="Ref,D,Z big endian"), "original source scope")
    same(model["language"], dict(one_gates=list(NAMES), CX_directions=[[0, 1], [1, 0]], ancilla_cap=0,
         output_choices=[0, 1], nonempty_disjoint_layers=True, depth_le_one_words=66, legal_layers=65,
         literal_codes=132), "complete actual finite code language")
    sources = source_checks(model["sources"])
    expected = {((), output) for output in (0, 1)}
    for layer in expected_layers():
        for output in (0, 1):
            expected.add(((tuple(sorted(layer)),), output))
    need(len(expected_layers()) == 65 and len(expected) == 132, "independent exact grammar cardinalities")
    need(type(model["codes"]) is list and len(model["codes"]) == 132, "all132 actual codes required")
    actual, fidelities = set(), []
    for index, row in enumerate(model["codes"]):
        word, output, values = check_code(row, sources, "code" + str(index))
        key = word, output
        need(key in expected and key not in actual, "every code is legal and appears exactly once")
        actual.add(key)
        fidelities.append(values)
    need(actual == expected, "exhaustive depth<=1 coverage including both output choices")
    keys(model["exact_envelopes"], sources, "source envelopes")
    for source in sources:
        keys(model["exact_envelopes"][source], ("0", "1"), "budget envelopes")
        for budget in (0, 1):
            eligible = [i for i, row in enumerate(model["codes"]) if row["depth"] <= budget]
            best = exact.Z
            for i in eligible:
                if grid.compare_real(fidelities[i][source], best) > 0:
                    best = fidelities[i][source]
            wanted = exact.q(Fraction(1, 2)) if budget == 0 else (
                exact.q(Fraction(1, 2), Fraction(1, 4)) if source == "T_then_CX" else exact.O)
            need(best == wanted, "exact all-code fidelity envelope")
            need(all(grid.compare_real(fidelities[i][source], best) <= 0 for i in eligible),
                 "all literal candidates bounded in exact quadratic real order")
            same(model["exact_envelopes"][source][str(budget)], dict(fidelity=exact.es(best),
                 maximizers=[i for i in eligible if fidelities[i][source] == best],
                 exact_successes=[i for i in eligible if fidelities[i][source] == exact.O]), "envelope with witnesses")
    word, output, values = check_code(model["depth_two_witness"], sources, "depth-two existence witness")
    need(word == ((("cx", 0, 1),), (("tdg", 0),)) and output == 0, "literal CX then Tdg, original outputD")
    need(values["T_then_CX"] == exact.O, "positive source exact depth-two radiation-only recovery")
    need(exact.mm(exact.propagate(2, flatten(model["depth_two_witness"]["layers"])),
                  sources["T_then_CX"][0]) == exact.eye(4), "positive witness is the full physical inverse")
    word, output, values = check_code(model["matched_depth_one_witness"], sources, "matched depth-one witness")
    need(word == ((("cx", 0, 1),),) and output == 0 and values["CX_only"] == exact.O,
         "matched no-T source has an exact one-CX recovery")
    need(exact.mm(exact.propagate(2, flatten(model["matched_depth_one_witness"]["layers"])),
                  sources["CX_only"][0]) == exact.eye(4), "matched witness is the full physical inverse")
    same(model["tolerance_control"], dict(error="3/20", required_fidelity="17/20",
         exact_lower_bound_transferred_to_positive_error=False), "positive-tolerance predicate")
    threshold = exact.q(Fraction(17, 20))
    approximate = [i for i, row in enumerate(model["codes"]) if
                   grid.compare_real(fidelities[i]["T_then_CX"], threshold) >= 0]
    need(approximate and all(model["codes"][i]["depth"] == 1 for i in approximate),
         "tolerance3/20 succeeds at depth1 while every depth0 code fails")
    need(all(fidelities[i]["T_then_CX"] != exact.O for i in range(132)),
         "positive-tolerance success does not become exact success")
    classical = next(row for row in model["codes"] if row["depth"] == 0 and row["output"] == 0)
    for source in sources:
        same(classical["sources"][source]["output_zero_probabilities"], [exact.es(exact.O), exact.es(exact.Z)],
             "depth-zero original classical diary readout remains correct")
    need(classical["sources"]["T_then_CX"]["p_E"] == exact.es(exact.Z) and
         not classical["sources"]["T_then_CX"]["exact_success"],
         "necessary polynomial zero is explicitly not a coherent converse")
    same(model["scope"], dict(exact_arithmetic="P51 Fraction Q(sqrt(2),i)", real_order="native_grid.compare_real",
         depth_two_pool_enumerated=False, finite_control_only=True, asymptotic_or_iid_claim=False,
         necessary_polynomial_condition_is_not_a_coherent_converse=True, old_fixtures_rerun=False,
         classical_depth_zero_readout_wire=0), "scope nonclaims")
    return dict(legal_layers=65, depth_le_one_words=66, exhaustive_codes=132,
                exact_positive_minimum_depth=2, exact_matched_minimum_depth=1,
                positive_optimum_depth0=exact.es(exact.q(Fraction(1, 2))),
                positive_optimum_depth1=exact.es(exact.q(Fraction(1, 2), Fraction(1, 4))),
                proper_polynomial_checks=132, native_diary_X_word=[["h", 0], ["s", 0], ["s", 0], ["h", 0]],
                tolerance_error="3/20", tolerance_minimum_depth=1, approximate_success_codes=approximate,
                classical_depth_zero_readout_correct=True, old_fixtures_rerun=False)


def rejection_checks(model):
    """Fresh corruptions only; Root's first execution exercises these checks."""
    mutations = (
        ("missing_literal_code", lambda x: x["codes"].pop()),
        ("duplicate_literal_code", lambda x: x["codes"].__setitem__(1, copy.deepcopy(x["codes"][0]))),
        ("unknown_output", lambda x: x["codes"][0].__setitem__("output", 2)),
        ("boolean_depth", lambda x: x["codes"][0].__setitem__("depth", False)),
        ("hidden_classical_stage", lambda x: x["codes"][0].__setitem__("classical_stage", True)),
        ("source_phase", lambda x: x["sources"]["T_then_CX"]["unitary"][3].__setitem__(2, exact.es(exact.O))),
        ("source_CX_direction", lambda x: x["sources"]["T_then_CX"]["native_word"].__setitem__(1, ["cx", 1, 0])),
        ("effect_entry", lambda x: x["codes"][0]["output_zero_effect"][0].__setitem__(0, exact.es(exact.Z))),
        ("properness_sum", lambda x: x["codes"][0]["properness"].__setitem__("sum", exact.es(exact.O))),
        ("false_exact_success", lambda x: x["codes"][0]["sources"]["T_then_CX"].__setitem__("exact_success", True)),
        ("wrong_optimum", lambda x: x["exact_envelopes"]["T_then_CX"]["1"].__setitem__("fidelity", exact.es(exact.O))),
        ("wrong_witness_phase_gate", lambda x: x["depth_two_witness"]["layers"][1].__setitem__(0, ["t", 0])),
        ("positive_tolerance_transfer", lambda x: x["tolerance_control"].__setitem__("exact_lower_bound_transferred_to_positive_error", True)),
    )
    rejected = []
    for name, mutate in mutations:
        bad = copy.deepcopy(model)
        mutate(bad)
        try:
            audit_model(bad)
        except (ValueError, TypeError, KeyError, IndexError, ZeroDivisionError):
            rejected.append(name)
        else:
            raise ValueError("corrupt fresh depth model accepted: " + name)
    for name, call in (
        ("overlapping_layer", lambda: producer.validate_layer((("h", 0), ("t", 0)))),
        ("empty_charged_layer", lambda: producer.validate_layer(())),
        ("same_CX_endpoints", lambda: producer.gate_matrix(("cx", 0, 0))),
        ("boolean_wire", lambda: producer.gate_matrix(("h", True))),
        ("unknown_gate", lambda: producer.gate_matrix(("identity", 0))),
    ):
        try:
            call()
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError("invalid literal new depth input accepted: " + name)
    return rejected


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run_checks(model=None):
    if model is None:
        model = producer.build_fixture()
    audit = audit_model(model)
    rejections = rejection_checks(model)
    return dict(schema=SCHEMA + "-audit", status="PASS", sources={name: sha(ROOT/name) for name in SOURCES},
                original_language_sources={name: sha(ROOT/name) for name in LANGUAGE_SOURCES},
                fixture=model, independent_audit=audit, rejected_corruptions_and_inputs=rejections,
                scope=dict(new_paired_fixtures_only=True, exact_scalar_arithmetic="Q(sqrt(2),i) Fraction tuples",
                    producer_matrix_arithmetic="new owned matrix/tensor/trace loops",
                    checker_matrix_arithmetic="independent P51 propagation/matrix/partial-trace routines",
                    floating_comparison=False, older_model_or_fixture_execution=False,
                    large_N_or_depth_two_enumeration=False, sampled_or_asymptotic_claim=False,
                    Lean_or_compiler_execution=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--model", type=Path, help="audit a supplied fresh producer fixture")
    args = parser.parse_args()
    model = None if args.model is None else json.loads(args.model.read_text())
    text = json.dumps(run_checks(model), sort_keys=True, indent=2) + "\n"
    if args.check is not None:
        need(args.check.read_text() == text, "new native depth certificate/source bindings differ")
    if args.output is None:
        print(text, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)


if __name__ == "__main__":
    main()
