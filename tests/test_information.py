import copy
import importlib.util
import json
from fractions import Fraction
from pathlib import Path

import pytest

from six_birds_bh.information import LogValue,audit,kl,point
from six_birds_bh.circuits import DenseState,Gate,Step,initial_state,trajectory
from six_birds_bh.stabilizer import StabilizerState

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('information_checker',ROOT/'scripts/check_information_models.py')
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


def test_signed_log_terms_and_real_support_loss():
    assert kl([1,0],[0,1]).infinite
    assert kl([Fraction(1,2)]*2,[Fraction(1,2)]*2)==LogValue()
    # A negative individual p*log(p/q) term must not be clipped away.
    assert kl([Fraction(1,2)]*2,[Fraction(3,4),Fraction(1,4)]) == (
        LogValue.log(Fraction(2,3)).scale(Fraction(1,2))+
        LogValue.log(2).scale(Fraction(1,2)))


def test_zero_weight_source_does_not_charge_infinite_kl():
    result=audit([1,0],[0,0],[point(2,0),point(2,1)],[point(2,0)])
    assert result['predictive_loss']==LogValue().json()
    assert result['intrinsic_deficit']==LogValue().json()
    assert result['misspecification']==LogValue().json()


def test_clock_blind_entropy_split_on_one_fixed_legal_clifford_schedule():
    schedule=(Step((Gate('h',(0,)),Gate('cx',(0,1))),0),Step((),1))
    dense=trajectory(initial_state(DenseState,n=2),2,schedule)
    signed=trajectory(initial_state(StabilizerState,n=2),2,schedule)
    assert dense==signed==[0,1,0]
    clocks=[0,2]
    weights=[Fraction(1,2)]*2
    # Same current entropy at clock zero and the absorbing terminal, but
    # different next entropy. This changes the scalar readout, not just a
    # bookkeeping record; the dynamics schedule stays fixed throughout.
    current=[int(dense[t]==1) for t in clocks]
    future=[int(dense[min(t+1,2)]==1) for t in clocks]
    blind=audit(weights,current,[point(2,b) for b in future],
                [[Fraction(1,2)]*2,point(2,0)])
    assert blind['intrinsic_deficit']==LogValue.log(2).json()
    assert blind['misspecification']==LogValue().json()
    # Restore the clock in both observations, on the full fixed 3x2 alphabet.
    # Every terminal row is absorbing, including unsupported terminal rows.
    kernel=[]
    for t in range(3):
        for b in range(2):
            target=2*t+b if t==2 else 2*(t+1)+int(dense[t+1]==1)
            kernel.append(point(6,target))
    clocked=audit(weights,[2*t+b for t,b in zip(clocks,current,strict=True)],
                  [point(6,2*min(t+1,2)+b) for t,b in zip(clocks,future,strict=True)],kernel)
    assert clocked['intrinsic_deficit']==LogValue().json()
    assert clocked['predictive_loss']==LogValue().json()


@pytest.mark.parametrize('mutation',['loss','conditional','zero_weight','infinity','wrong_model','missing_cell'])
def test_independent_information_checker_rejects_false_payloads(mutation):
    payload=copy.deepcopy(json.loads((ROOT/'certificates/information_v1/models.json').read_text()))
    if mutation=='loss':
        payload['rows'][0]['audit']['predictive_loss']=LogValue.log(2).json()
    elif mutation=='conditional':
        payload['rows'][0]['audit']['conditional_rows'][0]=['0','1','0']
    elif mutation=='zero_weight':
        row=next(r for r in payload['rows'] if r['model']=='zero_source_support_loss')
        row['audit']['weights']=['1/2','1/2']
    elif mutation=='infinity':
        row=next(r for r in payload['rows'] if r['audit']['predictive_loss']['infinite'])
        row['audit']['predictive_loss']=LogValue().json()
    elif mutation=='wrong_model':
        payload['rows'][0]['model']='bell_classical'
    elif mutation=='missing_cell':
        payload['rows'].pop()
    upstream=json.loads((ROOT/'certificates/small_v1/models.json').read_text())
    with pytest.raises(ValueError):checker.check_payload(payload,upstream)
