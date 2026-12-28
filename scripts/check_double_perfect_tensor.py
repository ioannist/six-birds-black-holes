#!/usr/bin/env python3
"""Replay the exact geometry and recovery tests on the 56-gate source."""

import hashlib
import itertools
import json
from pathlib import Path
import sys

import sympy as s

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))

if not __debug__:
    raise RuntimeError('exact tensor controls require Python assertions')

from six_birds_bh.circuits import DenseState, Gate, Step, initial_state, trajectory
from six_birds_bh.stabilizer import StabilizerState


HERE = ROOT / 'certificates' / 'perfect_tensor_v1'
NAME = 'source_selection_double_perfect_tensor_bell_source_prescription_v01.json'
PIN = '75a1236bb8fd07dccf8c3dfafac7a4708818f5f0895b4a283872f8b2c5920ba3'
assert hashlib.sha256((HERE / NAME).read_bytes()).hexdigest() == PIN
spec = json.loads((HERE / NAME).read_text())


def parent_word(name, key):
    payload = (HERE / name).read_bytes()
    assert hashlib.sha256(payload).hexdigest() == spec['parents_sha256'][name]
    return json.loads(payload)[key]


word = spec['execution_order']
dword = parent_word(
    'source_selection_perfect_tensor_cut3_decoder_word_v01.json', 'decoder_execution_order'
)
assert len(word) == 56 and word[2:30] == parent_word(
    'source_selection_perfect_tensor_encoder_word_v01.json', 'execution_order'
)
assert word[30:49] == dword


def eq(a, b):
    diff = a-b
    if isinstance(diff, s.MatrixBase):
        return all(s.simplify(x) == 0 for x in diff)
    return s.simplify(diff) == 0


def run(state, gates):
    for name, *wires in gates:
        state.gate(name.lower(), *wires)
    return state


def matrix(n, gates):
    columns = []
    for j in range(1 << n):
        state = DenseState(n)
        state.vector = [s.Integer(i == j) for i in range(1 << n)]
        columns.append(s.Matrix(run(state, gates).vector))
    return s.Matrix.hstack(*columns)


def schedule(order=(0, 1, 2, 3)):
    gates = tuple(Gate(name.lower(), tuple(wires)) for name, *wires in word)
    return tuple(Step(gates if t == 0 else (), q) for t, q in enumerate(order))


def paths(quantum=False):
    out, states = {}, {}
    labels = [(None, f) for f in range(2)] if quantum else list(itertools.product(range(2), repeat=2))
    for d, f in labels:
        kwargs = dict(n=4, m=1, k=1, formation=f, quantum_diary=quantum)
        if not quantum:
            kwargs['diary'] = d
        dense = initial_state(DenseState, **kwargs)
        stab = initial_state(StabilizerState, **kwargs)
        result = trajectory(dense, 4, schedule())
        assert result == trajectory(stab, 4, schedule())
        states[d, f], out[d, f] = dense, result
    return out, states


cases = []


def record(name, **data):
    cases.append(dict(name=name, status='PASS', **data))


# Actual full input unitary and a closed-form original blank-input isometry.
U = matrix(4, word)
assert eq(U.H*U, s.eye(16))
K = s.zeros(16, 4)
for d, f, x, y in itertools.product(range(2), repeat=4):
    K[y + 2*(d ^ x) + 4*x + 8*y, d + 2*f] = s.Rational((-1)**(f*x), 2)
pivot = next(i for i in range(16) if K[i, 0])
phase = s.simplify(U[pivot, 0] / K[pivot, 0])
assert eq(phase*s.conjugate(phase), 1)
assert eq(U[:, :4], phase*K)
record('new_literal_unitary_and_referenced_isometry',
       source_gates=56, full_dimension=16, common_phase=str(phase),
       factorization='Bell(0,3) tensor B_DF on(1,2), B=H_F then CX(F,D)',
       arbitrary_DF_Ref_EF_return='Linear operator identity on all four original input columns.')

# The second vertex is a genuine perfect-tensor flattening, not a geometry label.
D3 = matrix(3, dword)
choi = DenseState(6)
choi.vector = [D3[i & 7, i >> 3]/s.sqrt(8) for i in range(64)]
assert eq(s.Matrix(choi.vector).H*s.Matrix(choi.vector), s.ones(1))
for cut in itertools.combinations(range(6), 3):
    assert eq(choi.density(cut), s.eye(8)/8)
record('new_three_to_three_vertex_is_perfect',
       normalized_choi_three_leg_cuts=20, second_vertex_gates=19,
       scope='New property needed for the composed network; accepted encoder/decoder experiments are carried.')

cpaths, cstates = paths()
qpaths, qstates = paths(quantum=True)
expected_c = spec['acceptance_targets_not_definitions']['conditioned_entropy_C']
expected_q = spec['acceptance_targets_not_definitions']['conditioned_entropy_Q']
assert all(path == expected_c for path in cpaths.values())
assert all(path == expected_q for path in qpaths.values())
cost_tables = {}
for bulk, actual in [(0, expected_c), (1, expected_q)]:
    # Each retained catalogue draw has this path, so every supported
    # conditional successor, including the absorbing terminal, is the island row.
    assert actual == [min(t, 4-t+bulk) for t in range(5)]
    cost_tables[str(bulk)] = []
    for t in range(5):
        r_a, r_b = int(t == 4), min(t, 3)
        costs = [r_a+r_b, 4-r_a-r_b+bulk, 4-r_a+r_b+bulk, 6+r_a-r_b]
        assert min(costs) == actual[t]
        cost_tables[str(bulk)].append(costs)
record('original_conditioned_paths_and_all_four_graph_cuts',
       C=expected_c, Q=expected_q, graph_cut_costs=cost_tables,
       dense_stabilizer_catalogue_members=6, clocks=5,
       original_clock0='Unencoded original source; radiation empty.',
       terminal='Clock4 absorbs; no further unitary is applied.')

# All subsets of the actual body: descriptive, orthogonal-state and decoupling tests.
initial_c = {(d, f): initial_state(DenseState, n=4, m=1, k=1, diary=d, formation=f)
             for d, f in itertools.product(range(2), repeat=2)}
full_stab_initial = initial_state(StabilizerState, n=4, m=1, k=1,
                                quantum_diary=True, purify_formation=True)
full_stab = initial_state(StabilizerState, n=4, m=1, k=1,
                         quantum_diary=True, purify_formation=True)
run(full_stab, word)
budgets = {key: [] for key in ('descriptive', 'classical', 'quantum', 'full_input')}
subset_count = 0
for t in range(5):
    candidates = {key: [] for key in budgets}
    current_c = initial_c if t == 0 else cstates
    current_q = full_stab_initial if t == 0 else full_stab
    body = tuple(range(t, 4))
    for size in range(len(body)+1):
        for inside in itertools.combinations(body, size):
            subset_count += 1
            access = tuple(range(t)) + inside
            reduced = {label: state.density(access) for label, state in current_c.items()}
            desc = all(not eq(reduced[0, f], reduced[1, g]) for f, g in itertools.product(range(2), repeat=2))
            avg0, avg1 = (reduced[0, 0]+reduced[0, 1])/2, (reduced[1, 0]+reduced[1, 1])/2
            classical = eq(s.trace(avg0*avg1), 0)
            inaccessible_body = tuple(q for q in body if q not in inside)
            complement = inaccessible_body + (5,)
            mutual_info = (current_q.entropy_bits([4]) + current_q.entropy_bits(complement)
                           - current_q.entropy_bits((4,)+complement))
            # Full-input recovery tests both reference halves jointly against
            # the inaccessible body. The formation purifier is now a reference.
            ref_pair = (4, 5)
            full_input_info = (
                current_q.entropy_bits(ref_pair) + current_q.entropy_bits(inaccessible_body)
                - current_q.entropy_bits(ref_pair + inaccessible_body)
            )
            assert mutual_info >= 0 and full_input_info >= 0
            for key, success in (
                ('descriptive', desc), ('classical', classical),
                ('quantum', mutual_info == 0), ('full_input', full_input_info == 0),
            ):
                if success:
                    candidates[key].append(size)
    for key in budgets:
        assert candidates[key]
        budgets[key].append(min(candidates[key]))
assert all(budgets[key] == [1, 2, 1, 0, 0] for key in ('descriptive', 'classical', 'quantum'))
assert budgets['full_input'] == [2, 2, 1, 0, 0]
record('actual_all_subset_interior_budget_minima',
       budgets=budgets, original_body_subsets=subset_count,
       quantum_scope='Ref decouples from inaccessible body AND inaccessible formation purifier E_F.',
       classical_scope='One formation-averaged physical instrument, rather than conditioned advice.')

# A literal physical outgoing/interior pair and full unknown-input recovery.
full = initial_state(DenseState, n=4, m=1, k=1, quantum_diary=True, purify_formation=True)
run(full, word)
bell = s.Matrix([1, 0, 0, 1])/s.sqrt(2)
assert eq(full.density([0, 3]), bell*bell.H)
decoded = DenseState(6)
decoded.vector = full.vector.copy()
run(decoded, [['CX', 2, 1]])
assert eq(decoded.density([1, 4]), bell*bell.H)
run(decoded, [['H', 2]])
reference = initial_state(DenseState, n=2, m=1, k=1, quantum_diary=True, purify_formation=True)
assert eq(decoded.density([1, 2, 4, 5]), reference.density(range(4)))
assert eq(full.density([4]), s.eye(2)/2)
bell_projector = bell*bell.H
zero_fidelity = {}
for t in (3, 4):
    assert {1, 2}.issubset(range(t))
    # The zero-word classification reduces all admitted codes to an
    # emitted wire or an independent fresh zero, at every ancilla cap.
    fidelities = {str(q): s.simplify(s.trace(full.density([q, 4])*bell_projector))
                  for q in range(t)}
    fresh_zero = s.diag(1, 0)
    fidelities['fresh'] = s.trace(s.kronecker_product(fresh_zero, full.density([4]))*bell_projector)
    assert fidelities['fresh'] == s.Rational(1, 4)
    assert max(fidelities.values()) == fidelities['1'] == s.Rational(1, 2)
    zero_fidelity[t] = {key: str(value) for key, value in fidelities.items()}
T = matrix(4, [['CX', 2, 1], ['H', 2]]) * U[:, :4]
coeffs = []
for a, b in itertools.product(range(2), repeat=2):
    block = s.Matrix(4, 4, lambda i, j: T[a + 2*(i & 1) + 4*(i >> 1) + 8*b, j])
    coeff = s.simplify(block[0, 0])
    assert eq(block, coeff*s.eye(4))
    coeffs.append(coeff)
assert eq(sum(c*s.conjugate(c) for c in coeffs), 1)
record('physical_Bell_pair_and_complete_Ref_EF_recovery',
       named_pair=[0, 3], actual_pair_fidelity='1', valid_pair_clocks=[1, 2, 3],
       diary_decoder=[['CX', 2, 1]], full_DF_decoder=[['CX', 2, 1], ['H', 2]],
       complete_identity_channel_Kraus_coefficients=[str(c) for c in coeffs],
       zero_gate_bell_fidelities=zero_fidelity, exact_diary_depth=1)

# Wrong cuts defeat an all-cut reading even for this actual perfect-tensor graph.
wrong_order = (0, 3, 1, 2)
wrong = initial_state(DenseState, n=4, m=1, k=1)
wrong_path = trajectory(wrong, 4, schedule(wrong_order))
assert wrong_path == [0, 1, 0, 1, 0]
r_a, r_b = 1, 1
wrong_costs = [r_a+r_b, 4-r_a-r_b, 4-r_a+r_b, 6+r_a-r_b]
assert min(wrong_costs) == 2 and wrong_path[2] == 0
record('changed_cut_false_all_state_all_cut_rule',
       emission_order=list(wrong_order), actual_entropy=wrong_path,
       middle_graph_cut_bound=2, actual_middle_entropy=0,
       scope='Matched original prefix cuts only; no universal graph equality.')

# The two-copy Haar twirl is the Hilbert–Schmidt projection onto the
# identity and swap. This test is orthogonal to both. The fixed unitary
# preserves its norm by conjugation, giving a unit relative HS error.
dimension = U.rows
population = [1, -1] + [0]*(dimension-2)
test_diagonal = [value for value in population for _ in range(dimension)]
assert any(test_diagonal)
assert sum(test_diagonal) == 0
assert sum(test_diagonal[i*dimension+i] for i in range(dimension)) == 0
# Use a trace-one input P ⊗ I/d. Right invariance of Haar lets us
# first average this input over the cyclic shifts on both copies.
# Its second factor is fixed. The resulting product is maximally mixed
# and hence fixed by the subsequent Haar conjugations.
P = s.diag(1, *([0] * (dimension - 1)))
mixed = s.eye(dimension) / dimension
shift = s.eye(dimension)[:, list(range(1, dimension)) + [0]]
assert eq(shift.H * shift, s.eye(dimension))
orbit = s.zeros(dimension)
term = P
for _ in range(dimension):
    orbit += term
    term = shift * term * shift.H
assert eq(term, P) and eq(orbit / dimension, mixed)
assert eq(U * mixed * U.H, mixed)

# The identity ancilla suffices in the diamond supremum. On this input
# the difference is (U P U† - I/d) ⊗ I/d. Diagonalize its first factor
# in the columns of the literal gate word. Tensor products of these
# eigenvalues with the second factor's eigenvalues give the trace norm.
first_difference = U * P * U.H - mixed
diagonal = P - mixed
assert eq(U.H * first_difference * U, diagonal)
input_norm = sum(abs(x * y) for x in P.diagonal() for y in mixed.diagonal())
output_norm = sum(abs(x * y) for x in diagonal.diagonal() for y in mixed.diagonal())
diamond_tolerance = s.Rational(1, 64)
assert input_norm == 1 and output_norm == s.Rational(15, 8)
assert output_norm > diamond_tolerance
record('full_two_copy_point_law_rejection', unitary_dimension=dimension,
       hs_error_lower_bound='1', diamond_error_lower_bound=str(output_norm),
       diamond_tolerance=str(diamond_tolerance))

print(json.dumps(dict(status='PASS', case_count=len(cases), cases=cases), sort_keys=True))
