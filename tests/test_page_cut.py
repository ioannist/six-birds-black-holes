"""Finite cut mathematics and independent exact-checker corruption controls."""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import ast
import importlib.util
import json
import pytest

from six_birds_bh.page_cut import build_models

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/page_cut_v1'
spec=importlib.util.spec_from_file_location('page_cut_checker',ROOT/'scripts/check_page_cut_models.py')
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():
    return json.loads((BASE/'models.json').read_text())


def test_reproduction_and_independent_implementation(data):
    assert build_models()==data
    summary=checker.check_payload(data)
    assert (summary['scalar_cases'],summary['graph_cases'])==(129,129)
    source=(ROOT/'scripts/check_page_cut_models.py').read_text()
    tree=ast.parse(source)
    imports=[n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    assert not any(n and n.startswith('six_birds_bh') for n in imports)
    assert 'sp.factorint' not in source
    assert summary['floating_certificates']==0


def test_full_vertex_cut_and_edge_deletion_carriers(data):
    cuts,deletions=checker.independent_cut_families()
    assert cuts==[{'side':[False,False,True],'crossing_edges':[1]},
                  {'side':[False,True,True],'crossing_edges':[0]}]
    assert deletions==[[0],[1],[0,1]]
    assert data['network']['all_vertex_cuts']==cuts
    assert data['network']['all_separating_edge_subsets']==deletions
    assert len({tuple(c['side']) for c in cuts})==2


def test_actual_cut_cost_partition_and_return(data):
    for row,scalar in zip(data['graph_cases'],data['scalar_cases'],strict=True):
        q,r,e=map(F,[row['Q'],row['R'],row['epsilon']])
        assert e>0 and q>=r>=1
        terms=[r/q,1/r]
        for cut in row['cuts']:
            term=F(1)
            for edge in cut['crossing_edges']:term*=terms[edge]
            assert F(cut['boltzmann_weight'])==term
            assert cut['cost']==scalar['branch_costs'][cut['branch']]
            assert F(cut['normalized_weight'])==term/F(row['partition'])
        assert row['minimum']==row['deletion_minimum']==scalar['tropical']
        assert row['partition']==scalar['partition_sum']
        assert row['free_energy']==scalar['free_energy']
        assert F(row['deletion_partition'])-F(row['partition'])==F(1)/q
        assert row['free_energy_difference']==checker.audit_logs([(e,F(row['deletion_partition'])/F(row['partition']))])
        assert row['strict_free_energy_difference'] is True


def test_exact_deficit_logistic_derivative_and_tails(data):
    for row in data['scalar_cases']:
        q,r,e=map(F,[row['Q'],row['R'],row['epsilon']])
        a=F(row['exp_negative_margin']);slope=F(row['slope']);w=F(row['weights']['island'])
        assert w==1/(1+q/(r*r)) and slope==1-2*w
        assert row['deficit']==row['exact_deficit_rhs']==checker.audit_logs([(e,1+a)])
        assert 0<a<=1 and F(row['rational_proof_premises']['two_minus_log_argument'])==1-a
        if row['tie']:
            assert slope==0 and w==F(1,2) and row['deficit']==row['tie_deficit']
        else:
            suppressed=w if row['phase']=='pre' else 1-w
            selected=F(row['selected_tropical_slope'])
            assert abs(slope-selected)==2*suppressed<=2*a
            assert suppressed<=a
            assert F(row['rational_proof_premises']['free_max_square_witness'])>0
        if row['endpoint']:
            assert F(row['partition_sum'])==1+1/q>1
            assert row['free_energy_negative'] is True


def test_continuous_tie_does_not_force_integer_page_round(data):
    for row in data['boundary_controls']['odd_integer_clocks']:
        n=row['initial_integer_capacity']
        assert n%2==1
        assert row['rounds']==list(range(n+1))
        assert all(F(t)!=F(n,2) for t in row['rounds'])
        assert row['margins']==[abs(n-2*t) for t in row['rounds']]
        assert row['minimum_margin']==1 and row['sampled_tie'] is False
        assert row['all_sampled_deficits_strictly_below_continuous_max'] is True


def test_zero_smoothing_and_zero_capacity_family_countercontrols(data):
    c=data['boundary_controls']
    assert c['totalized_zero_smoothing']['totalized_free_energy']==0
    assert c['totalized_zero_smoothing']['hard_minimum']==1
    assert c['totalized_zero_smoothing']['totalized_island_weight']=='1/2'
    assert c['totalized_zero_smoothing']['positive_epsilon_chart_admits_case'] is False
    assert c['zero_capacities_two_cuts']['vertex_cut_partition']=='2'
    assert c['zero_capacities_two_cuts']['edge_deletion_partition']=='3'
    zero=next(r for r in data['graph_cases'] if r['Q']=='1')
    assert zero['minimum']==zero['deletion_minimum']==[]
    assert zero['partition']=='2' and zero['deletion_partition']=='3'


def leaves(value,path=()):
    if type(value) is dict:
        for k,v in value.items():yield from leaves(v,path+(k,))
    elif type(value) is list:
        if not value:yield path,value
        for k,v in enumerate(value):yield from leaves(v,path+(k,))
    else:yield path,value


def corrupt(value):
    if type(value) is bool:return not value
    if type(value) is int:return value+1
    if type(value) is str:return value+'__corrupted'
    if value is None:return 'supplied_without_support'
    if value==[]:return [[2,'1']]
    raise AssertionError(value)


def replace_at(target,path,value):
    for k in path[:-1]:target=target[k]
    target[path[-1]]=value


# Freeze field coverage from one actual nontrivial pre-tie model, not expected
# numerical values. Mutations are checked by the independent implementation.
SHAPE=build_models()
PRE_INDEX=next(i for i,r in enumerate(SHAPE['scalar_cases']) if r['Q']=='4' and r['R']=='3/2' and r['epsilon']=='1')
SCALAR_MUTATIONS=list(leaves(SHAPE['scalar_cases'][PRE_INDEX]))
GRAPH_MUTATIONS=list(leaves(SHAPE['graph_cases'][PRE_INDEX]))


@pytest.mark.parametrize('path,value',SCALAR_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in SCALAR_MUTATIONS])
def test_every_scalar_field_corruption_rejected(data,path,value):
    damaged=deepcopy(data['scalar_cases'][PRE_INDEX]);replace_at(damaged,path,corrupt(value))
    with pytest.raises(ValueError):checker.audit_case(damaged)


@pytest.mark.parametrize('path,value',GRAPH_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in GRAPH_MUTATIONS])
def test_every_graph_field_corruption_rejected(data,path,value):
    damaged=deepcopy(data['graph_cases'][PRE_INDEX]);replace_at(damaged,path,corrupt(value))
    with pytest.raises(ValueError):checker.audit_graph_case(damaged,checker.declared_grid()[PRE_INDEX])


WHOLE_MUTATIONS=[]
for key in ['schema','scope','parameter_grid','network','symbolic','scalar_controls','boundary_controls']:
    WHOLE_MUTATIONS.extend(leaves(SHAPE[key],(key,)))


@pytest.mark.parametrize('path,value',WHOLE_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in WHOLE_MUTATIONS])
def test_schema_scope_symbolic_family_and_boundary_corruptions(data,path,value):
    damaged=deepcopy(data);replace_at(damaged,path,corrupt(value))
    with pytest.raises(ValueError):checker.check_payload(damaged)


@pytest.mark.parametrize('path',[
    ('scalar_cases',),('graph_cases',),('network','all_vertex_cuts'),
    ('network','all_separating_edge_subsets'),('graph_cases',PRE_INDEX,'cuts'),
    ('graph_cases',PRE_INDEX,'separating_edge_subsets'),('boundary_controls','odd_integer_clocks'),
    ('boundary_controls','odd_integer_clocks',0,'rounds'),
])
def test_missing_carrier_or_parameter_coverage_rejected(data,path):
    damaged=deepcopy(data);target=damaged
    for k in path:target=target[k]
    target.pop()
    with pytest.raises(ValueError):checker.check_payload(damaged)


@pytest.mark.parametrize('case_key',['scalar_cases','graph_cases'])
def test_coherent_repeated_or_reordered_case_cannot_replace_coverage(data,case_key):
    damaged=deepcopy(data);damaged[case_key][0]=deepcopy(damaged[case_key][1])
    with pytest.raises(ValueError):checker.check_payload(damaged)


def test_zero_epsilon_is_rejected_by_actual_chart(data):
    row=deepcopy(data['scalar_cases'][PRE_INDEX]);row['epsilon']='0'
    with pytest.raises(ValueError,match='domain'):checker.audit_case(row)


def test_manifest_binds_actual_complete_sources_and_artifact():
    checker.check_manifest(json.loads((BASE/'manifest.json').read_text()))


@pytest.mark.parametrize('group',['sources','artifacts'])
@pytest.mark.parametrize('damage',['missing','hash','extra'])
def test_manifest_corruptions_rejected(group,damage):
    bad=json.loads((BASE/'manifest.json').read_text());key=next(iter(bad[group]))
    if damage=='missing':bad[group].pop(key)
    elif damage=='hash':bad[group][key]='0'*64
    else:bad[group]['unregistered']='0'*64
    with pytest.raises(ValueError):checker.check_manifest(bad)
