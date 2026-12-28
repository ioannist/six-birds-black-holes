import itertools
import sympy as sp
import pytest

from six_birds_bh.circuits import DenseState, Gate, Step, initial_state, trajectory, mismatch_sets
from six_birds_bh.stabilizer import Pauli, StabilizerState


def pauli_matrix(p, n):
    # Independent direct action of i^r X^x Z^z on computational basis.
    out = sp.zeros(1 << n)
    for j in range(1 << n):
        out[j ^ p.x, j] = sp.I ** p.phase * (-1) ** ((p.z & j).bit_count())
    return out


def test_all_two_wire_pauli_conjugations_against_dense_gates():
    for name, wires in [(g, (q,)) for g in ['h', 's', 'sdg', 'x', 'z'] for q in range(2)] + [
            ('cx', (0, 1)), ('cx', (1, 0))]:
        cols = []
        for j in range(4):
            s = DenseState(2)
            s.vector = [sp.Integer(i == j) for i in range(4)]
            s.gate(name, *wires)
            cols.append(sp.Matrix(s.vector))
        unitary = sp.Matrix.hstack(*cols)
        for x, z, phase in itertools.product(range(4), range(4), range(4)):
            p = Pauli(x, z, phase)
            lhs = (unitary * pauli_matrix(p, 2) * unitary.conjugate().T).applyfunc(sp.simplify)
            assert lhs == pauli_matrix(p.conjugate(name, wires), 2)


def test_conditioned_catalog_spectral_invariance_and_dense_agreement():
    schedule = (Step((Gate('h', (0,)), Gate('cx', (0, 2)), Gate('s', (1,)),
                      Gate('cx', (1, 2))), 2), Step((Gate('h', (0,)), Gate('cx', (0, 1))), 1),
                Step((Gate('sdg', (0,)),), 0))
    for quantum in [False, True]:
        histories = []
        for d in range(1 if quantum else 2):
            for f in range(2):
                args = dict(n=3, m=1, k=1, diary=d, formation=f, quantum_diary=quantum)
                dense = initial_state(DenseState, **args)
                stab = initial_state(StabilizerState, **args)
                a = trajectory(dense, 3, schedule)
                b = trajectory(stab, 3, schedule)
                assert a == b
                assert a[-1] == int(quantum)
                histories.append(a)
        assert all(h == histories[0] for h in histories)


def test_formation_purification_returns_average_and_changes_entropy_endpoint():
    args = dict(n=2, m=1, k=1, quantum_diary=True)
    purified = initial_state(DenseState, **args, purify_formation=True)
    averaged = sum((initial_state(DenseState, **args, formation=f).density([0, 1, 2])
                    for f in range(2)), sp.zeros(8)) / 2
    assert purified.density([0, 1, 2]) == averaged
    assert purified.stabilizer_entropy_bits([0, 1]) == 2
    assert initial_state(DenseState, **args).stabilizer_entropy_bits([0, 1]) == 1


@pytest.mark.parametrize('quantum,diary', [(False, 0), (False, 1), (True, 0)])
def test_complete_formation_average_after_physical_evolution(quantum, diary):
    # A fixed zero spectator and nonzero classical diary exercise the register
    # permutation. T is allowed: this trace/endpoint law requires no Clifford
    # recognition or integral spectrum at intermediate radiation cuts.
    args = dict(n=3, m=1, k=1, diary=diary, quantum_diary=quantum)
    purified = initial_state(DenseState, **args, purify_formation=True)
    catalog = [initial_state(DenseState, **args, formation=f) for f in range(2)]
    physical_word = [('h', (2,)), ('cx', (1, 2)), ('t', (2,)),
                     ('h', (0,)), ('cx', (0, 1)), ('s', (1,))]
    retained = tuple(range(3 + int(quantum)))
    for name, wires in physical_word:
        purified.gate(name, *wires)
        for state in catalog:
            state.gate(name, *wires)
    average = sum((state.density(retained) for state in catalog),
                  sp.zeros(1 << len(retained))) / 2
    assert purified.density(retained) == average
    assert purified.purity(range(3)) == sp.Rational(1, 1 << (1 + int(quantum)))
    assert all(state.purity(range(3)) == sp.Rational(1, 1 << int(quantum))
               for state in catalog)


def test_formation_environment_coupling_invalidates_endpoint_and_is_rejected():
    args = dict(n=2, m=1, k=1, quantum_diary=True, purify_formation=True)
    illegal = initial_state(DenseState, **args)
    assert illegal.purity([0, 1]) == sp.Rational(1, 4)
    # Undo the formation Bell preparation by touching inaccessible E_F.
    illegal.gate('cx', 1, 3)
    illegal.gate('h', 1)
    assert illegal.purity([0, 1]) == sp.Rational(1, 2)
    with pytest.raises(ValueError, match='radiation or environment'):
        trajectory(initial_state(DenseState, **args), 2,
                   (Step((Gate('cx', (1, 3)),), 0), Step((), 1)))


@pytest.mark.parametrize('quantum,purify,diary,formation',
                         [(False,True,1,0),(True,False,0,1),(True,True,0,0)])
def test_signed_group_state_and_supported_count_return(quantum,purify,diary,formation):
    args=dict(n=2,m=1,k=1,quantum_diary=quantum,purify_formation=purify,
              diary=diary,formation=formation)
    dense=initial_state(DenseState,**args)
    signed=initial_state(StabilizerState,**args)
    prefixes=[(),(('h',(0,)),('cx',(0,1)),('s',(1,))),(('h',(1,)),)]
    for stage,word in enumerate(prefixes):
        for gate,wires in word:
            dense.gate(gate,*wires)
            signed.gate(gate,*wires)
        group=signed.group()
        assert len(group)==len(set(group))==1 << signed.n
        projector=sum((pauli_matrix(p,signed.n) for p in group),
                      sp.zeros(1 << signed.n))/(1 << signed.n)
        assert projector==dense.density(range(dense.n))
        # Radiation is physical only. Ref and E_F remain in the complement.
        for radiation in [(),(0,),(1,),(0,1)]:
            keep=sum(1 << q for q in radiation)
            outside=((1 << signed.n)-1) ^ keep
            count=sum(not ((p.x | p.z) & outside) for p in group)
            assert count > 0 and count & (count-1)==0
            assert dense.purity(radiation)==sp.Rational(count,1 << len(radiation))
            assert signed.entropy_bits(radiation)==len(radiation)-(count.bit_length()-1)
        if stage==0 and not quantum:
            erased=sum((pauli_matrix(Pauli(p.x,p.z,0),signed.n) for p in group),
                       sp.zeros(1 << signed.n))/(1 << signed.n)
            assert erased != projector  # The nonzero diary sign is state data.


def test_bell_boundary_and_non_tropical_mismatches():
    schedule = (Step((), 0),)
    bell = initial_state(StabilizerState, n=1, m=1, quantum_diary=True)
    assert trajectory(bell, 1, schedule) == [0, 1]
    assert mismatch_sets([0, 1], 1, 1) == {'hawking': [], 'island': [], 'saturation': 1}
    assert mismatch_sets([0, 1, 0, 1, 0], 4) == {
        'hawking': [1, 3], 'island': [1], 'saturation': 3}


def test_illegal_radiation_and_environment_gates_are_rejected():
    state = initial_state(StabilizerState, n=2, m=1, quantum_diary=True)
    with pytest.raises(ValueError, match='radiation or environment'):
        trajectory(state, 2, (Step((), 0), Step((Gate('cx', (0, 1)),), 1)))
    state = initial_state(StabilizerState, n=2, m=1, quantum_diary=True)
    with pytest.raises(ValueError, match='radiation or environment'):
        trajectory(state, 2, (Step((Gate('h', (2,)),), 0), Step((), 1)))
