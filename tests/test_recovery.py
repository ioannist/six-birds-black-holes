import copy
import importlib.util
import json
from pathlib import Path

import pytest

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('recovery_checker',ROOT/'scripts/check_recovery_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


def payload():return json.loads((ROOT/'certificates/recovery_v1/models.json').read_text())


def test_distinct_nonorthogonal_labels_do_not_supply_physical_recovery():
    control=payload()['fixtures'][-1];row=control['clocks'][1]
    assert row['budgets']['descriptive']['minimum']==0
    assert row['budgets']['operational']['minimum']==1
    radiation_only=row['cuts'][0]
    assert radiation_only['descriptive_success'] and not radiation_only['operational_success']
    assert not radiation_only['equal_or_orthogonal']
    assert checker.scalar(radiation_only['class_overlaps'][0]['trace_overlap'])==checker.sp.Rational(1,2)


def test_unknown_formation_requires_one_uniform_instrument():
    fixture=payload()['fixtures'][1];row=fixture['clocks'][1];cell=row['cuts'][0]
    matrices={(v['diary'],v['formation']):checker.matrix(v['density'],2) for v in cell['conditioned']}
    # Each fixed-formation pair is physically orthogonal; forgetting formation
    # creates cross-diary collisions, and their class mixtures are identical.
    assert all(matrices[0,f]*matrices[1,f]==checker.sp.zeros(2) for f in (0,1))
    assert matrices[0,0]==matrices[1,1]
    assert checker.matrix(cell['averaged'][0],2)==checker.matrix(cell['averaged'][1],2)
    assert row['budgets']['operational']['minimum']==1
    assert not cell['descriptive_success'] and not cell['operational_success']


def test_multiple_diary_outputs_and_all_smaller_subsets_are_paid():
    fixture=payload()['fixtures'][3]
    assert fixture['clocks'][0]['budgets']['operational']['minimum']==2
    row=fixture['clocks'][1]
    assert row['budgets']['descriptive']['minimum']==row['budgets']['operational']['minimum']==2
    assert len(row['budgets']['operational']['excluded'])==3
    winner=next(c for c in row['cuts'] if c['operational_success'])
    assert len(winner['measurement']['effects'])==4
    assert all(not c['operational_success'] for c in row['cuts'] if len(c['interior'])<2)


@pytest.mark.parametrize('fixture_name',['interior_budget_increases','phase_budget_increases'])
def test_interior_budget_can_increase_with_time_despite_access_monotonicity(fixture_name):
    fixture=next(f for f in payload()['fixtures'] if f['spec']['name']==fixture_name)
    for kind in ('descriptive','operational'):
        curve=[c['budgets'][kind]['minimum'] for c in fixture['clocks']]
        assert curve==[1,2,1,0]
    row=fixture['clocks'][1]
    assert all(not c['operational_success'] for c in row['cuts'] if len(c['interior'])<2)
    assert row['cuts'][-1]['operational_success']


@pytest.mark.parametrize('mutation',['source','averaging','negative_effect','missing_outcome',
    'wrong_return','minimum','exclusion','missing_subset','false_dichotomy','wrong_factor'])
def test_independent_recovery_checker_rejects_false_scientific_certificates(mutation):
    fixture=copy.deepcopy(payload()['fixtures'][0]);spec=checker.expected_specs()[0]
    row=fixture['clocks'][0];cell=row['cuts'][-1]
    if mutation=='source':cell['conditioned'][0]['density'][0][0]=['0','0','0','0']
    elif mutation=='averaging':cell['averaged'][0]=cell['conditioned'][0]['density']
    elif mutation=='negative_effect':cell['measurement']['effects'][0][0][0]=['-1','0','0','0']
    elif mutation=='missing_outcome':cell['measurement']['effects'].pop()
    elif mutation=='wrong_return':
        effects=cell['measurement']['effects'];effects[0],effects[1]=effects[1],effects[0]
    elif mutation=='minimum':row['budgets']['operational']['minimum']=0
    elif mutation=='exclusion':row['budgets']['operational']['excluded']=[]
    elif mutation=='missing_subset':row['cuts'].pop()
    elif mutation=='false_dichotomy':cell['equal_or_orthogonal']=False
    elif mutation=='wrong_factor':cell['descriptive_factor'][0]['diary']=1
    with pytest.raises(ValueError):checker.check_fixture(fixture,spec)
