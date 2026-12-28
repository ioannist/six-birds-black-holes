"""One new exact coherent-depth pair on two fully emitted physical wires.

The positive native source executes T_D then CX(D->Z); its matched source
executes only CX(D->Z). The model exhausts every original cap-zero depth<=1
gate-only code, including both selected one-wire outputs. No large-depth
enumeration, old fixture, asymptotic sample, or classical-processing stage is
used. Matrix routines below are owned by this producer; only P51 scalar
Q(sqrt(2),i) arithmetic and native_grid's real-order routine are reused.
"""
from fractions import Fraction
from itertools import combinations

from . import native_grid as grid

SCHEMA = "native-coherent-depth-paired-exact-v1"
ONE_GATES = ("h", "s", "sdg", "x", "z", "t", "tdg")


def _field():
    return grid._engine()  # Scalar arithmetic only; no prior fixture entry point.


def _sum(values):
    e = _field()
    result = e.Z
    for value in values:
        result = e.add(result, value)
    return result


def _zero(rows, cols):
    return [[_field().Z for _ in range(cols)] for _ in range(rows)]


def _identity(size):
    return [[_field().O if i == j else _field().Z for j in range(size)]
            for i in range(size)]


def _multiply(left, right):
    if not left or not right or len(left[0]) != len(right):
        raise ValueError("incompatible exact matrix dimensions")
    e = _field()
    return [[_sum(e.mul(left[i][k], right[k][j]) for k in range(len(right))
                  if left[i][k] != e.Z and right[k][j] != e.Z)
             for j in range(len(right[0]))] for i in range(len(left))]


def _adjoint(matrix):
    return [[_field().conj(matrix[i][j]) for i in range(len(matrix))]
            for j in range(len(matrix[0]))]


def _tensor(left, right):
    e = _field()
    return [[e.mul(left[i][j], right[r][s])
             for j in range(len(left[0])) for s in range(len(right[0]))]
            for i in range(len(left)) for r in range(len(right))]


def _pure(vector):
    return _multiply(vector, _adjoint(vector))


def _encode_scalar(value):
    return [str(coefficient) for coefficient in value]


def _encode(matrix):
    return [[_encode_scalar(value) for value in row] for row in matrix]


def _single_matrix(name):
    e = _field()
    z, o, i, root_half = e.Z, e.O, e.J, e.q(0, Fraction(1, 2))
    omega = e.q(0, Fraction(1, 2), 0, Fraction(1, 2))
    table = {
        "h": [[root_half, root_half], [root_half, e.neg(root_half)]],
        "s": [[o, z], [z, i]], "sdg": [[o, z], [z, e.neg(i)]],
        "x": [[z, o], [o, z]], "z": [[o, z], [z, e.neg(o)]],
        "t": [[o, z], [z, omega]],
        "tdg": [[o, z], [z, e.conj(omega)]],
    }
    if name not in table:
        raise ValueError("unknown original one-qubit gate")
    return table[name]


def _token(token):
    if type(token) not in (tuple, list) or not token or type(token[0]) is not str:
        raise ValueError("a literal gate token is required")
    name, wires = token[0], token[1:]
    width = 2 if name == "cx" else 1
    if name not in ONE_GATES + ("cx",) or len(wires) != width:
        raise ValueError("gate outside the original finite alphabet")
    if any(type(w) is not int or w not in (0, 1) for w in wires):
        raise ValueError("physical wires must be exact integers 0 or 1")
    if len(set(wires)) != len(wires):
        raise ValueError("CX endpoints must differ")
    return tuple(token)


def gate_matrix(token):
    """Literal physical four-column action; big endian D=0, Z=1."""
    token = _token(token)
    e = _field()
    if token[0] != "cx":
        one = _single_matrix(token[0])
        return _tensor(one, _identity(2)) if token[1] == 0 else _tensor(_identity(2), one)
    control, target = token[1:]
    result = _zero(4, 4)
    for column in range(4):
        bits = [column // 2, column % 2]
        bits[target] ^= bits[control]
        result[2*bits[0]+bits[1]][column] = e.O
    return result


def validate_layer(layer):
    if type(layer) not in (tuple, list) or not layer:
        raise ValueError("charged gate layers must be nonempty")
    tokens = tuple(_token(token) for token in layer)
    used = set()
    for token in tokens:
        support = set(token[1:])
        if used & support:
            raise ValueError("gates in one layer must have disjoint supports")
        used |= support
    return tokens


def legal_layers():
    """All nonempty disjoint subsets of the literal two-wire alphabet."""
    primitives = tuple((name, wire) for name in ONE_GATES for wire in (0, 1)) + (
        ("cx", 0, 1), ("cx", 1, 0))
    layers = []
    for count in (1, 2):
        for candidate in combinations(primitives, count):
            supports = [set(token[1:]) for token in candidate]
            if all(not (supports[i] & supports[j]) for i in range(count) for j in range(i)):
                layers.append(candidate)
    return tuple(layers)


def decoder_matrix(word):
    result = _identity(4)
    for layer in word:
        for token in validate_layer(layer):
            result = _multiply(gate_matrix(token), result)
    return result


def _output_index(output, kept_bit, lost_bit):
    if type(output) is not int or output not in (0, 1):
        raise ValueError("select exactly one actual physical output wire")
    return 2*kept_bit+lost_bit if output == 0 else 2*lost_bit+kept_bit


def _kraus(unitary, output):
    return [[[unitary[_output_index(output, bit, env)][column] for column in range(4)]
             for bit in range(2)] for env in range(2)]


def _effect(kraus):
    e = _field()
    return [[_sum(e.mul(e.conj(k[0][i]), k[0][j]) for k in kraus)
             for j in range(4)] for i in range(4)]


def quadratic_response(effect, unitary, column):
    """r_E(U,x)=sum conj(U_ix)*E_ij*U_jx; degree two in U entries."""
    if type(column) is not int or column not in range(4):
        raise ValueError("physical input basis column outside 0..3")
    e = _field()
    return _sum(e.mul(e.conj(unitary[i][column]), e.mul(effect[i][j], unitary[j][column]))
                for i in range(4) for j in range(4))


def _joint_output(density, decoder, output):
    """Apply I_Ref tensor decoder, then the actual discarded-wire partial trace."""
    lifted = _tensor(_identity(2), decoder)
    full = _multiply(_multiply(lifted, density), _adjoint(lifted))
    return [[_sum(full[4*r+_output_index(output, bit, env)]
                      [4*s+_output_index(output, other, env)] for env in range(2))
             for s in range(2) for other in range(2)]
            for r in range(2) for bit in range(2)]


def _bell():
    e = _field()
    vector = [[e.q(0, Fraction(1, 2)) if i in (0, 3) else e.Z] for i in range(4)]
    return _pure(vector)


def _fidelity(density):
    e = _field()
    return e.scale(_sum(density[i][j] for i in (0, 3) for j in (0, 3)), Fraction(1, 2))


def _source(word):
    e = _field()
    unitary = decoder_matrix(tuple((token,) for token in word))
    initial = [[e.q(0, Fraction(1, 2)) if i in (0, 6) else e.Z] for i in range(8)]
    ket = _multiply(_tensor(_identity(2), unitary), initial)
    return unitary, _pure(ket), dict(
        native_word=[list(token) for token in word], unitary=_encode(unitary),
        all_phase_fixed_columns=[_encode([[row[column]] for row in unitary]) for column in range(4)],
        initial_Ref_D_Z_ket=_encode(initial), encoded_Ref_D_Z_ket=_encode(ket),
        encoded_Ref_D_Z_density=_encode(_pure(ket)))


def _row(word, output, sources):
    e = _field()
    unitary = decoder_matrix(word)
    kraus = _kraus(unitary, output)
    effect = _effect(kraus)  # Depends on decoder alone, not either source word.
    identity = _identity(4)
    diary_x = decoder_matrix(((("h", 0),), (("s", 0),), (("s", 0),), (("h", 0),)))
    proper = {}
    values = []
    for name, source in (("identity", identity), ("native_HSSH_diary_X", diary_x)):
        responses = [quadratic_response(effect, source, column) for column in (0, 2)]
        polynomial = e.add(e.sub(e.O, responses[0]), responses[1])
        proper[name] = dict(responses=[_encode_scalar(value) for value in responses],
                           p_E=_encode_scalar(polynomial))
        values.append(polynomial)
    proper["sum"] = _encode_scalar(e.add(*values))
    returns = {}
    for name, (source_unitary, source_density, _) in sources.items():
        returned = _joint_output(source_density, unitary, output)
        responses = [quadratic_response(effect, source_unitary, column) for column in (0, 2)]
        returns[name] = dict(reference_output=_encode(returned), fidelity=_encode_scalar(_fidelity(returned)),
                             exact_success=returned == _bell(),
                             output_zero_probabilities=[_encode_scalar(value) for value in responses],
                             p_E=_encode_scalar(e.add(e.sub(e.O, responses[0]), responses[1])))
    return dict(layers=[[list(token) for token in layer] for layer in word], depth=len(word),
                output=output, ancillas=0, measurements=0, classical_stage=False,
                unitary=_encode(unitary), channel_kraus=[_encode(k) for k in kraus],
                output_zero_effect=_encode(effect), properness=proper, sources=returns)


def build_fixture():
    """Produce only this new paired exact model; no historical fixture is run."""
    sources = {"T_then_CX": _source((("t", 0), ("cx", 0, 1))),
               "CX_only": _source((("cx", 0, 1),))}
    layers = legal_layers()
    words = ((),) + tuple((layer,) for layer in layers)
    codes = [_row(word, output, sources) for word in words for output in (0, 1)]
    maxima = {}
    for source in sources:
        maxima[source] = {}
        for budget in (0, 1):
            eligible = [row for row in codes if row["depth"] <= budget]
            best = grid.exact_real(0)
            for row in eligible:
                value = tuple(Fraction(x) for x in row["sources"][source]["fidelity"])
                if grid.compare_real(value, best) > 0:
                    best = value
            maxima[source][str(budget)] = dict(fidelity=_encode_scalar(best),
                maximizers=[i for i, row in enumerate(codes) if row["depth"] <= budget and
                    tuple(Fraction(x) for x in row["sources"][source]["fidelity"]) == best],
                exact_successes=[i for i, row in enumerate(codes) if row["depth"] <= budget and
                    row["sources"][source]["exact_success"]])
    witness = _row(((("cx", 0, 1),), (("tdg", 0),)), 0, sources)
    control = _row(((("cx", 0, 1),),), 0, sources)
    return dict(schema=SCHEMA, physical=dict(N=2, m=1, k=0, diary=0, blank=1,
                full_radiation_clock=2, reference_is_external=True, basis_order="Ref,D,Z big endian"),
                language=dict(one_gates=list(ONE_GATES), CX_directions=[[0, 1], [1, 0]],
                ancilla_cap=0, output_choices=[0, 1], nonempty_disjoint_layers=True,
                depth_le_one_words=len(words), legal_layers=len(layers), literal_codes=len(codes)),
                sources={name: data[2] for name, data in sources.items()}, codes=codes,
                exact_envelopes=maxima, depth_two_witness=witness, matched_depth_one_witness=control,
                tolerance_control=dict(error="3/20", required_fidelity="17/20",
                    exact_lower_bound_transferred_to_positive_error=False),
                scope=dict(exact_arithmetic="P51 Fraction Q(sqrt(2),i)",
                    real_order="native_grid.compare_real", depth_two_pool_enumerated=False,
                    finite_control_only=True, asymptotic_or_iid_claim=False,
                    necessary_polynomial_condition_is_not_a_coherent_converse=True,
                    old_fixtures_rerun=False, classical_depth_zero_readout_wire=0))
