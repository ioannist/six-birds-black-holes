"""Actual T9 source returns and false certificate controls."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import ast,importlib.util,json
import pytest
from six_birds_bh.singularity import build_models

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/singularity_v1'
spec=importlib.util.spec_from_file_location('singularity_checker',ROOT/'scripts/check_singularity_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():return json.loads((BASE/'models.json').read_text())


def test_exact_reproduction_and_independent_algorithms(data):
    assert build_models()==data
    result=checker.check_payload(data)
    assert result['geometry']['balanced_cases']==5
    assert result['geometry']['route_cases']==3
    assert result['completion']['full_densities']==12
    assert result['statistical_crowding']['contraction_pairs']==289
    tree=ast.parse((ROOT/'scripts/check_singularity_models.py').read_text())
    imports=[n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    imports += [a.name for n in ast.walk(tree) if isinstance(n,ast.Import) for a in n.names]
    assert not any(n and (n.startswith('six_birds_bh') or n.startswith('sympy')) for n in imports)
    checker.check_manifest(data)


def test_strict_capacity_gate_and_its_nonconverse(data):
    rows=data['geometry']['safe_cases']
    assert [(r['depth'],r['eta'],r['Cap_sym']) for r in rows[:3]]==[(0,'1','2'),(1,'1/2','1'),(2,'1/4','1/2')]
    assert not rows[1]['strict_capacity']
    assert rows[1]['no_fully_cell_localized_nonzero_vector']
    for row in data['geometry']['coordinate_needle_controls']:
        assert row['actual_dimension']==1 and row['eta']=='1'
        assert row['finite_capacity'] and not row['strict_capacity_below_one']


def test_coherent_span_is_not_incoherent_mixture(data):
    for row in data['geometry']['coherent_route_failure_cases']:
        assert row['span_dimension']==2 and row['route_dimension']==1
        assert row['eta_coherent_span']=='1'
        assert row['incoherent_mixture_trace']=='1' and row['coherent_span_projector_trace']=='2'
        assert Q(row['incoherent_mixture_max_cell_probability'])==Q(row['eta_route'])<1
        assert row['actual_incoherent_mixture']!=row['actual_span_projector']
        assert Q(row['projector_mismatch_squared'])==2*Q(row['projector_operator_norm_difference_squared'])


def test_quantum_readout_is_phase_invariant_but_scale_diverges(data):
    previous=Q()
    for row in data['completion']['slices']:
        weight=Q(row['observable_weight']);assert weight>previous;previous=weight
        assert [s['population_probe'] for s in row['sources']]==['0','1','-1']
        for source in row['sources']:
            vector=list(map(Q,source['raw']));p,_=checker.projection([vector])
            reversed_phase,_=checker.projection([[-v for v in vector]])
            assert p==reversed_phase
            diagonal=list(map(Q,row['observable_diagonal']))
            assert sum(p[i][i]*diagonal[i] for i in range(len(p)))==Q(source['population_probe'])


def test_target_preservation_and_actual_reached_image(data):
    limit=data['completion']['limit']
    assert limit['raw_factors']==[] and limit['raw_obstruction_pairs']==[[1,2],[2,1]]
    assert limit['squared_factors']==[['1','0']]
    assert limit['joint_reached']==[[1,'0'],[0,'1'],[0,'-1']]
    assert limit['joint_ambient_carrier']=='Bool x Real'
    assert limit['joint_catalog_product_size']==6
    assert limit['joint_missing_ambient_value'] not in limit['joint_reached']
    assert limit['prelimit_route_norm_sq']=='1' and limit['completed_zero_vector_norm_sq']=='0'
    assert not data['scope']['normalized_quantum_state_completion']


def test_actual_sharp_crowding_and_identity_failure(data):
    crowd=data['crowding'];assert crowd['dobrushin']=='1/2'
    assert len(crowd['all_pairs'])==289
    for row in crowd['sharp_biases']:
        d=Q(row['delta'])
        assert Q(row['p_epsilon'])==Q(row['q_epsilon'])==d/2
        assert Q(row['separation'])==Q(row['theorem_floor'])==2*d
    control=crowd['identity_control']
    assert control['dobrushin']=='1' and not control['theorem_applicable']
    assert control['stationary_laws'][0]!=control['stationary_laws'][1]


def test_reject_all_independently_reviewed_corruptions(data):
    assert len(checker.mutation_checks(data['geometry'],data['completion']))==24
    assert checker.mutations(data['crowding'])==12


@pytest.mark.parametrize('path,value',[
    (('scope','physical_curvature_map'),True),
    (('scope','normalized_quantum_state_completion'),True),
    (('scope','uniformly_bounded_probe'),True),
    (('scope','exact_finite_shot_signature_discrimination'),True),
    (('scope','full_T9'),True),
    (('geometry','safe_cases',0,'projector',0,0),1.0),
    (('crowding','identity_control','positive_denominator'),True),
])
def test_reject_scope_or_format_overreads(data,path,value):
    bad=deepcopy(data);node=bad
    for key in path[:-1]:node=node[key]
    node[path[-1]]=value
    with pytest.raises((ValueError,KeyError,TypeError,IndexError)):checker.check_payload(bad)


@pytest.mark.parametrize('part',['sources','artifacts'])
def test_reject_incomplete_manifest(data,part):
    manifest=json.loads((BASE/'manifest.json').read_text());manifest[part]={}
    with pytest.raises(ValueError,match='coverage'):checker.check_manifest(data,manifest)


def test_reject_extra_completion_claim(data):
    bad=deepcopy(data);bad['physical_completion_verified']=True
    with pytest.raises(ValueError,match='outer certificate schema'):checker.check_payload(bad)
