#!/usr/bin/env python3
"""Exact new holographic-code experiment on the ORIGINAL four-wire host.

The tensor, bulk/boundary chart, source states, clock and countercontrol
were frozen before evaluation. Generic accepted circuit/stabilizer classes
are reused on this NEW source; no old experiment/producer is executed.
"""

from collections import Counter
from fractions import Fraction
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

from six_birds_bh.circuits import DenseState, Gate, Step, initial_state, trajectory, mismatch_sets
from six_birds_bh.stabilizer import StabilizerState


HERE = ROOT / 'certificates' / 'perfect_tensor_v1'
FROZEN = {
    "source_selection_perfect_tensor_original_source_prescription_v01.json":
        "29da28d549da205ca6cc842668e79dfd8f4f00b1ae1cb21017a676ae6c78cde0",
    "source_selection_perfect_tensor_encoder_word_v01.json":
        "eb66743835f0228e40e8efa5ddfc1d0ee90e22d36c05dcef58e9d5955752dc1b",
    "source_selection_perfect_tensor_cut3_decoder_word_v01.json":
        "80e38351d7d6348f5154ecae7f17fffb1d10263e514774970c44b8cd6587fabb",
}
for name, expected in FROZEN.items():
    assert hashlib.sha256((HERE/name).read_bytes()).hexdigest() == expected
prescription = json.loads((HERE/list(FROZEN)[0]).read_text())
encoder = json.loads((HERE/list(FROZEN)[1]).read_text())
decoder = json.loads((HERE/list(FROZEN)[2]).read_text())
word, dword = encoder["execution_order"], decoder["decoder_execution_order"]
generators = prescription["source_tensor"]["stabilizers"]


def eq(a, b):
    d = a-b
    if isinstance(d, s.MatrixBase):
        return all(s.simplify(v) == 0 for v in d)
    return s.simplify(d) == 0


def apply_pauli(text, vector):
    out = [s.S.Zero]*len(vector)
    for index, value in enumerate(vector):
        dest, phase = index, s.S.One
        for q, axis in enumerate(text):
            if axis in "ZY" and (index >> q) & 1:
                phase = -phase
            if axis in "XY":
                dest ^= 1 << q
            if axis == "Y":
                phase *= s.I
        out[dest] += phase*value
    return s.Matrix(out)


def pauli_matrix(text):
    sign = -1 if text.startswith("-") else 1
    text = text.lstrip("+-")
    n = 1 << len(text)
    return sign*s.Matrix.hstack(*[
        apply_pauli(text, s.eye(n)[:, j]) for j in range(n)
    ])


def signed_bits(text):
    phase = text.count("Y") % 4
    x = sum((axis in "XY") << q for q, axis in enumerate(text))
    z = sum((axis in "ZY") << q for q, axis in enumerate(text))
    return phase, x, z


def pmul(a, b):
    p, x, z = a
    r, u, v = b
    return (p+r+2*(z & u).bit_count()) % 4, x ^ u, z ^ v


def run_word(state, gates):
    for name, *wires in gates:
        state.gate(name.lower(), *wires)
    return state


def word_matrix(n, gates):
    cols = []
    for index in range(1 << n):
        state = DenseState(n)
        state.vector = [s.Integer(j == index) for j in range(1 << n)]
        cols.append(s.Matrix(run_word(state, gates).vector))
    return s.Matrix.hstack(*cols)


def state_from_vector(vector):
    state = DenseState(len(vector).bit_length()-1)
    state.vector = list(vector)
    return state


def schedule(order):
    gates = tuple(Gate(name.lower(), tuple(wires)) for name, *wires in word)
    return tuple(Step(gates if t == 0 else (), emitted) for t, emitted in enumerate(order))


def spectra(state, order=(0, 1, 2, 3)):
    out = []
    for t in range(5):
        rho = state.density(order[:t])
        purity = s.simplify(s.trace(rho*rho))
        rank = s.simplify(1/purity)
        assert rank.is_Integer and rank > 0
        assert eq(rho*rho, rho/rank)
        bits = next(k for k in range(5) if rank == 1 << k)
        out.append({"rho": rho, "rank": int(rank), "bits": bits, "purity": purity})
    return out


cases = []


def record(name, **data):
    cases.append({"name": name, "status": "PASS", **data})


# Construct the independent tensor directly from its six stabilizers.
psi = s.eye(64)[:, 0]
group = [(0, 0, 0)]
for text in generators:
    g = signed_bits(text)
    assert all(pmul(g, old) == pmul(old, g) for old in group)
    group += [pmul(old, g) for old in group]
    psi = (psi + apply_pauli(text, psi))/2
assert len(set(group)) == len({(x,z) for _,x,z in group}) == 64
assert (2, 0, 0) not in group
weights = Counter((x | z).bit_count() for _,x,z in group)
assert weights == {0: 1, 4: 45, 6: 18}
psi /= s.sqrt((psi.H*psi)[0])
assert eq((psi.H*psi)[0], 1)
for text in generators:
    assert eq(apply_pauli(text, psi), psi)
tensor_state = state_from_vector(psi)
for cut in itertools.combinations(range(6), 3):
    assert eq(tensor_state.density(cut), s.eye(8)/8)
W = s.Matrix(16, 4, lambda row,col: 2*psi[(row << 1) | (col & 1) | ((col >> 1) << 5)])
assert eq(W.H*W, s.eye(4))
record("perfect_six_tensor_and_two_bulk_isometry", stabilizer_group_size=64,
       weight_enumerator={str(k):v for k,v in weights.items()}, maximally_mixed_three_leg_cuts=20)

# Check the literal original-host encoder, including relative input phases.
U = word_matrix(4, word)
assert eq(U.H*U, s.eye(16))
pivot = next(i for i in range(16) if W[i,0] != 0)
phase = s.simplify(U[pivot,0]/W[pivot,0])
assert eq(phase*s.conjugate(phase), 1)
assert eq(U[:, :4], phase*W)
for name, image in encoder["conjugation_frame_wire_order_0_to_3"].items():
    source = ["I"]*4
    source[int(name[1])] = name[0]
    assert eq(U*pauli_matrix("".join(source))*U.H, pauli_matrix(image))
record("literal_original_encoder_common_phase_and_full_frame", gates=len(word),
       common_phase=str(phase), full_signed_Pauli_images=8, encoded_columns=4)

source_rows = {}
classical = {}
for d,f in itertools.product(range(2), repeat=2):
    state = initial_state(DenseState,n=4,m=1,k=1,diary=d,formation=f)
    path = trajectory(state,4,schedule([0,1,2,3]))
    stab = initial_state(StabilizerState,n=4,m=1,k=1,diary=d,formation=f)
    assert trajectory(stab,4,schedule([0,1,2,3])) == path
    assert eq(s.Matrix(state.vector), phase*W[:,d+2*f])
    rows = spectra(state)
    assert path == [r["bits"] for r in rows] == [0,1,2,1,0]
    assert path == [min(t,4-t) for t in range(5)]
    classical[d,f] = rows
    source_rows[f"C{d}{f}"] = path
record("original_classical_catalogue_and_selected_geometric_cuts", catalogue_size=4,
       clocks=5, entropy=[0,1,2,1,0], bulk_entropy_bits=0,
       dense_and_stabilizer_agree=True, source_draw_retained=True)

quantum = {}
for f in range(2):
    state = initial_state(DenseState,n=4,m=1,k=1,formation=f,quantum_diary=True)
    path = trajectory(state,4,schedule([0,1,2,3]))
    stab = initial_state(StabilizerState,n=4,m=1,k=1,formation=f,quantum_diary=True)
    assert trajectory(stab,4,schedule([0,1,2,3])) == path
    rows = spectra(state)
    assert path == [r["bits"] for r in rows] == [0,1,2,2,1]
    assert path == [min(t,4-t+1) for t in range(5)]
    quantum[f] = rows
    source_rows[f"Q{f}"] = path
record("original_quantum_conditioned_catalogue_and_bulk_entropy", catalogue_size=2,
       clocks=5, entropy=[0,1,2,2,1], bulk_entropy_bits=1,
       dense_and_stabilizer_agree=True)

# SAME-catalogue replica products and actual joint rows, including terminal.
replica_checks = 0
joint_rows = {}
for kind, table, shift in [("C",classical,0),("Q",quantum,1)]:
    count = len(table)
    rows_out = []
    for t in range(5):
        nxt = min(t+1,4)
        joint = Counter()
        for entries in table.values():
            joint[(entries[t]["bits"],entries[nxt]["bits"])] += 1
        assert len(joint) == 1
        (a,b), mult = next(iter(joint.items()))
        assert mult == count
        assert b == (min(t+1,4-t-1+shift) if t < 4 else a)
        rows_out.append({"clock":t,"current":a,"successor":b,
                         "joint_probability":"1","supported_row_probability":"1"})
        for r,k in itertools.product([2,3],repeat=2):
            actual = sum(s.trace(e[t]["rho"]**r)*s.trace(e[nxt]["rho"]**k)
                         for e in table.values())/count
            assert eq(actual,s.Rational(2)**((1-r)*a+(1-k)*b))
            replica_checks += 1
    joint_rows[kind] = rows_out
    path = [e["bits"] for e in next(iter(table.values()))]
    assert mismatch_sets(path,4,shift)["island"] == []
    assert mismatch_sets(path,4,shift)["hawking"] == [2,3]
record("same_source_replica_joint_laws_and_supported_original_rows", replica_products=replica_checks,
       rows=joint_rows, absorbing_terminal_included=True,
       annealed_quenched_gap="0 at each represented replica moment; flat spectra",
       catalogue_entropy_variance="0", Hawking_mismatches=[2,3], island_mismatches=[])

# Each unnormalized table J at a tagged clock maps to V J V^T, where
# V[r, i] = (2^(-i))^r. An exact two-sided inverse works for arbitrary
# clock/catalogue correlations, even if an entire clock has zero mass.
purity_grid = [s.Rational(1, 2**i) for i in range(5)]
moment_matrix = s.Matrix(5, 5, lambda order, entropy: purity_grid[entropy]**order)
inverse = moment_matrix.inv()
assert inverse*moment_matrix == moment_matrix*inverse == s.eye(5)
assert sum(abs(entry) for entry in inverse) == 3401

for catalogue in (classical, quantum):
    tags = list(catalogue)
    weights = s.symbols(f"w:{5*len(tags)}")
    for clock in range(5):
        joint = s.zeros(5)
        moments = s.zeros(5)
        successor = min(clock+1, 4)
        for label, weight in zip(tags, weights[clock*len(tags):(clock+1)*len(tags)]):
            entries = catalogue[label]
            i, j = entries[clock]["bits"], entries[successor]["bits"]
            joint[i, j] += weight
            moments += weight * moment_matrix[:, i] * moment_matrix[:, j].T
        assert eq(inverse*moments*inverse.T, joint)
        assert eq(moments[0, 0], sum(joint))
        if clock == 4:
            assert joint.is_diagonal()

# The p=1 or q=1 margins cannot distinguish these two same-catalogue
# correlations, but the first truly mixed moment distinguishes them.
same = s.zeros(5)
crossed = s.zeros(5)
same[0, 0] = same[1, 1] = crossed[0, 1] = crossed[1, 0] = s.Rational(1, 2)
same_moments, crossed_moments = (
    moment_matrix * table * moment_matrix.T for table in (same, crossed)
)
assert same_moments[0, :] == crossed_moments[0, :]
assert same_moments[:, 0] == crossed_moments[:, 0]
assert same_moments[1, 1] == s.Rational(5, 8)
assert crossed_moments[1, 1] == s.Rational(1, 2)
record("replica_exposure_for_every_joint_prior", moments_per_catalogue=125,
       grid=[str(value) for value in purity_grid], inverse_check_entries=25,
       per_clock_joint_l1_moment_error_multiplier=3401**2,
       same_marginal_mixed_moments=["5/8", "1/2"])

# Full Ref/E_F return and a complete physical radiation-only decoder.
full = initial_state(DenseState,n=4,m=1,k=1,quantum_diary=True,purify_formation=True)
run_word(full,word)
expected_full = s.Matrix(64,1,lambda index,_:
    phase*psi[((index & 15) << 1) | ((index >> 4) & 1) | (((index >> 5) & 1) << 5)])
assert eq(s.Matrix(full.vector),expected_full)
decoupling = []
for t in range(5):
    complement = list(range(t,4))+[5]
    joint = full.density([4]+complement)
    product = s.kronecker_product(full.density(complement),full.density([4]))
    decoupling.append(eq(joint,product))
assert decoupling == [False,False,False,True,True]
D3 = word_matrix(3,dword)
assert eq(D3.H*D3,s.eye(8))
T = s.kronecker_product(s.eye(2),D3)*W
coefficients = []
for gauge,erased in itertools.product(range(2),repeat=2):
    block = s.Matrix(4,4,lambda i,j:T[i+4*gauge+8*erased,j])
    coefficient = s.simplify(block[0,0])
    assert eq(block,coefficient*s.eye(4))
    coefficients.append(coefficient)
assert eq(sum(c*s.conjugate(c) for c in coefficients),1)
decoded = state_from_vector(full.vector)
run_word(decoded,dword)
reference = initial_state(DenseState,n=2,m=1,k=1,quantum_diary=True,purify_formation=True)
assert eq(decoded.density([0,1,4,5]),reference.density(range(4)))
record("complete_cut3_recovery_with_unknown_DF_Ref_and_EF", decoder_gates=len(dword),
       access=[0,1,2], outputs=[0,1], discarded_gauge=2, erased_wire=3,
       Kraus_blocks="Each literal block is a common scalar times I4; squared scalars sum1",
       scalar_coefficients=[str(c) for c in coefficients],
       quantum_diary_decoupling_by_clock=decoupling, no_postselection=True,
       entire_referenced_identity_channel=True, minimum_depth_claim=False)

# A change in the actual clock/cut defeats the unqualified geometric rule.
wrong_order = prescription["frozen_false_target_controls"]["changed_emission_order"]
wrong_paths = []
for d,f in itertools.product(range(2),repeat=2):
    state = initial_state(DenseState,n=4,m=1,k=1,diary=d,formation=f)
    path = trajectory(state,4,schedule(wrong_order))
    assert path == [0,1,1,1,0]
    assert path[2] != min(2,4-2)
    assert mismatch_sets(path,4)["island"] == [1]
    wrong_paths.append(path)
record("changed_physical_emission_order_false_QES_control", order=wrong_order,
       entropy=wrong_paths[0], classical_middle_value=1, unqualified_star_mincut=2,
       original_island_mismatches=[1], scope="This changed clock/cut only; no all-code no-go.")

# Purification/averaging agrees with its OWN state, not conditioned spectra.
purified_rows = spectra(full)
purified_path = [e["bits"] for e in purified_rows]
assert purified_path == [0,1,2,3,2]
for t in range(5):
    rho_avg = sum((quantum[f][t]["rho"] for f in range(2)),
                  s.zeros(1 << t))/2
    assert eq(rho_avg,purified_rows[t]["rho"])
assert purified_path != [e["bits"] for e in quantum[0]]
classical_formation_purified = initial_state(DenseState,n=4,m=1,k=1,diary=0,purify_formation=True)
run_word(classical_formation_purified,word)
cp = spectra(classical_formation_purified)
assert [e["bits"] for e in cp] == [0,1,2,2,1]
for t in range(5):
    rho_avg = (classical[0,0][t]["rho"]+classical[0,1][t]["rho"])/2
    assert eq(rho_avg,cp[t]["rho"])
record("formation_conditioning_averaging_and_purification_are_distinct",
       quantum_conditioned=[0,1,2,2,1], quantum_averaged_or_purified=purified_path,
       classical_conditioned=[0,1,2,1,0], classical_formation_averaged=[0,1,2,2,1],
       exact_density_averages_checked=True, wrong_state_variant_substitution_rejected=True)

print(json.dumps(dict(status='PASS', case_count=len(cases), cases=cases), sort_keys=True))
