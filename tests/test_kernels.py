import copy
import importlib.util
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

from six_birds_bh.information import LogValue, audit, point
from six_birds_bh.kernels import grid_index, kernels, regularized_record

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
spec=importlib.util.spec_from_file_location('kernel_checker',ROOT/'scripts/check_kernel_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def test_full_grid_clock_support_terminal_absorption_and_remnant_prefix():
    for n in range(5):
        result=kernels(n,[point(n+1,0)]*n)
        for t in range(n+1):
            for s in range(n+1):
                y=grid_index(n,t,s)
                for matrix in result.values():
                    assert sum(matrix[y])==1
                    if t==n:assert matrix[y]==point((n+1)**2,y)
                    else:assert all(not p or z//(n+1)==t+1 for z,p in enumerate(matrix[y]))
                if t<n-1:assert result['remnant'][y]==result['hawking'][y]
        if n:
            row=result['hawking_regularized'][0]
            # Whole-alphabet smoothing would put mass on clocks other than one.
            assert row[0]==0 and row[n+1]>0


def test_nonzero_entropy_subtraction_and_matching_baseline():
    eta=Fraction(1,4);n=2
    matrix=kernels(n,[point(3,0)]*2)['hawking_regularized']
    mixed=[tuple(Fraction(1,2) if z in (3,4) else 0 for z in range(9))]
    result=audit([1],[0],mixed,matrix)
    record=regularized_record(n,eta,[1],[0],mixed,result)
    H=LogValue.log(2)
    assert record['conditional_entropy']==H.json()
    a=LogValue.log(12);b=LogValue.log(Fraction(5,6)).scale(-1)
    without_entropy=a.scale(Fraction(1,2))+b.scale(Fraction(1,2))
    assert result['misspecification']!=without_entropy.json()
    assert result['misspecification']==(without_entropy+H.scale(-1)).json()
    matched=audit([1],[0],[point(9,4)],matrix)
    assert matched['misspecification']==b.json()!=LogValue().json()
    terminal=audit([1],[8],[point(9,8)],matrix)
    assert terminal['predictive_loss']==LogValue().json()
    with pytest.raises(ValueError,match='emission-supported'):
        regularized_record(n,eta,[1],[8],[point(9,8)],terminal)


@pytest.mark.parametrize('mutation',['clock_leak','terminal_smoothing','missing_entropy',
    'erase_baseline','change_schedule','miss_probability','bounds','missing_cell','wrong_source'])
def test_independent_grid_checker_rejects_scientific_corruptions(mutation):
    payload=copy.deepcopy(json.loads((ROOT/'certificates/kernels_v1/models.json').read_text()))
    regular=next(r for r in payload['rows'] if 'regularization' in r)
    if mutation=='clock_leak':
        values=regular['audit']['kernel'][0];values[0]='1/12';values[3]='0'
    elif mutation=='terminal_smoothing':
        row=next(r for r in payload['rows'] if r['time']==2 and r['kernel_name']=='hawking_regularized')
        row['audit']['kernel'][-1]=['1/9']*9
    elif mutation=='missing_entropy':
        row=payload['rows'][-1];row['regularization']['conditional_entropy']=LogValue().json()
    elif mutation=='erase_baseline':regular['regularization']['match_cost']=LogValue().json()
    elif mutation=='change_schedule':
        row=next(r for r in payload['rows'] if r['model']=='uniform_fixed_two_qubit_words')
        row['next_schedule_ids'][0]=1
    elif mutation=='miss_probability':regular['regularization']['mismatch_probability']='0'
    elif mutation=='bounds':regular['regularization']['gap_bounds']=['0','0']
    elif mutation=='missing_cell':payload['rows'].pop()
    elif mutation=='wrong_source':regular['audit']['micro_rows']=[['0']*8+['1']]
    upstream=json.loads((ROOT/'certificates/small_v1/models.json').read_text())
    with pytest.raises(ValueError):checker.check_payload(payload,upstream)
