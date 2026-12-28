"""Multi-register amplitude/trace controls independent of preparation loops."""
import sympy as sp
import pytest

from six_birds_bh.circuits import DenseState, initial_state


@pytest.mark.parametrize('purified',[False,True])
def test_two_diary_bell_pairs_with_formation_and_zero_spectator(purified):
    # Physical 0,1 are diary; 2 is formation; 3 is a fixed spectator.
    # Ref occupies 4,5, and inaccessible E_F is 6 when present.
    state = initial_state(DenseState,n=4,m=2,k=1,quantum_diary=True,
                          formation=0 if purified else 1,purify_formation=purified)
    expected = []
    for word in range(1 << state.n):
        diary = word & 3
        reference = (word >> 4) & 3
        formation = (word >> 2) & 1
        spectator = (word >> 3) & 1
        allowed = diary == reference and spectator == 0
        allowed &= formation == ((word >> 6) & 1) if purified else formation == 1
        expected.append(1/sp.sqrt(8 if purified else 4) if allowed else sp.Integer(0))
    assert [sp.simplify(a-b) for a,b in zip(state.vector,expected)] == [0]*len(expected)
    assert state.purity(range(4)) == sp.Rational(1,8 if purified else 4)
