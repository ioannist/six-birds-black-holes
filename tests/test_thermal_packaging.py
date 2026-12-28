"""Native source, Gibbs description, Bayes support and physical reset controls."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import ast
import importlib.util
import json
import pytest

from six_birds_bh.thermal_packaging import build_models

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/thermal_packaging_v1'
spec=importlib.util.spec_from_file_location('thermal_packaging_checker',ROOT/'scripts/check_thermal_packaging_models.py')
checker=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


@pytest.fixture(scope='module')
def data():
    return json.loads((BASE/'models.json').read_text())


def test_reproduction_and_independent_full_matrix_checker(data):
    assert build_models()==data
    result=checker.check_payload(data)
    assert result['full_native_gate_matrix_dimension']==64
    assert result['actual_partial_traces']==6
    assert result['full_Gibbs_probabilities']==144
    tree=ast.parse((ROOT/'scripts/check_thermal_packaging_models.py').read_text())
    imports=[n.module for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
    assert not any(n and n.startswith('six_birds_bh') for n in imports)
    assert not any(isinstance(n,ast.Attribute) and n.attr=='factorint' for n in ast.walk(tree))


def test_common_source_legal_schedule_and_actual_radiation(data):
    source=data['source'];order=source['emission_order']
    assert order==[2,3,4,5,0,1]
    assert len(set(source['full_columns']))==64
    assert all(source['full_columns'][source['full_columns'][i]]==i for i in range(64))
    assert [c['prepared_column'] for c in source['catalog']]==[5,6]
    for h,catalog in enumerate(source['catalog']):
        assert catalog['initial_number_energy']==1 and catalog['prepared_number_energy']==2
        assert [r['energy'] for r in catalog['cuts']]==([1,2,2] if h==0 else [1,1,2])
        for row in catalog['cuts']:
            assert row['radiation_wires']==order[:row['cut']]
            assert row['hole_wires']==order[row['cut']:]
            column=checker.emitted_index(catalog['prepared_column'],row['radiation_wires'])
            assert column==row['radiation_column']
            assert row['density']['entries']==[[column,column,'1']]
            assert row['spectrum']['nonzero']==['1']
    assert [c['cuts'][-1]['radiation_column'] for c in source['catalog']]==[17,33]
    assert data['scope']['native_formation_energy_conservation'] is False


def test_physical_emission_charts_preserve_number_not_pure_index(data):
    permutation=[checker.emitted_index(i,[2,3,4,5,0,1]) for i in range(64)]
    assert sorted(permutation)==list(range(64))
    assert permutation[5]==17 and permutation[6]==33
    p=list(map(Q,data['canonical_packages'][3]['law']))
    assert all(i.bit_count()==permutation[i].bit_count() for i in range(64))
    assert all(p[i]==p[permutation[i]] for i in range(64))
    assert permutation[5]!=5


def test_actual_full_basis_gibbs_laws_prices_means_and_strict_support(data):
    for row,(n,E,ratio) in zip(data['canonical_packages'],[(4,1,Q(3)),(5,1,Q(4)),(5,2,Q(3,2)),(6,2,Q(2))],strict=True):
        p=list(map(Q,row['law']));weights=list(map(Q,row['boltzmann_weights']))
        assert len(p)==2**n and all(x>0 for x in p) and sum(p)==1
        assert weights==[ratio**(-i.bit_count()) for i in range(2**n)]
        assert sum(weights)==Q(row['partition'])
        assert p==[x/sum(weights) for x in weights]
        assert sum(x*i.bit_count() for i,x in enumerate(p))==E
        assert row['beta']==checker.exact_logs([(1,ratio)])
        assert row['entropy']==row['entropy_beta_E_plus_logZ']==row['product_entropy']
        assert 0<E<Q(n,2) and row['positive_beta'] is True


def test_faithful_package_chart_has_actual_equalities_and_splits(data):
    w=data['window_adapter'];packages=data['canonical_packages']
    assert w['macro_chart']==[[4,1],[5,1],[5,2],[6,2]]
    assert w['lens']==[0,0,2,1,3,3]
    for i in range(4):
        for j in range(4):
            same=packages[i]['n']==packages[j]['n'] and packages[i]['law']==packages[j]['law']
            assert same==(i==j)
    split=data['controls']['no_current_package_postprocessing']
    assert split['current_packages']==[0,0] and split['next_packages']==[2,1]
    assert split['current_equal'] is True and split['future_equal'] is False
    assert split['next_vacuum_probabilities'][0]!=split['next_vacuum_probabilities'][1]
    terminal=data['controls']['thermal_split']
    assert terminal['native_density_columns']==[17,33]
    assert terminal['thermal_packages_equal'] is True and terminal['diary_descends_to_package'] is False


def test_actual_bayes_support_point_kl_and_nonstationary_source(data):
    w=data['window_adapter']
    assert w['actual_next']==[2,3,4,5,4,5]
    assert list(map(Q,w['prior']))==[Q(1,6)]*6
    assert list(map(Q,w['macro_prior']))==[Q(1,3),Q(1,6),Q(1,6),Q(1,3)]
    assert w['macro_kernel']==[['0','1/2','1/2','0']]+[['0','0','0','1']]*3
    assert w['conditional_KL']==[[[2,'1']],[[2,'1']],[],[],[],[]]
    assert w['macro_CD']==[[2,'1/3']]
    assert w['prior_stationary'] is False
    assert w['next_prior']!=w['prior']
    assert all(sum(map(Q,row))==1 for row in w['micro_to_future_macro'])
    for x,row in enumerate(w['micro_to_future_macro']):
        assert all(not Q(p) or Q(w['macro_kernel'][w['lens'][x]][z])>0 for z,p in enumerate(row))


def test_description_identity_is_not_one_shot_gibbs_output_label(data):
    p,q=[list(map(Q,data['canonical_packages'][i]['law'])) for i in [1,2]]
    assert p!=q and all(x>0 and y>0 for x,y in zip(p,q,strict=True))
    # Overlapping classical energy-basis support gives no deterministic perfect
    # label readout. Its actual KL has all32 terms, unlike description delta laws.
    assert sum(min(x,y) for x,y in zip(p,q,strict=True))>0
    output_KL=checker.exact_logs([(x,x/y) for x,y in zip(p,q,strict=True)])
    assert output_KL!=[[2,'1']]
    assert data['scope']['macro_CD'].startswith('actual Bayes conditional KL')


def test_recomputed_gamma_differs_from_affine_catalogue_preparation(data):
    c=data['controls']['package_nonaffinity']
    actual=list(map(Q,c['package_of_mixture']['law']))
    mixture=list(map(Q,c['mixture_of_packages']))
    assert actual!=mixture
    assert Q(c['pair11_package_of_mixture'])==Q(9,100)
    assert Q(c['pair11_mixture_of_packages'])==Q(1,10)
    assert sum(actual)==sum(mixture)==1
    assert sum(i.bit_count()*x for i,x in enumerate(actual))==Q(3,2)
    assert sum(i.bit_count()*x for i,x in enumerate(mixture))==Q(3,2)
    assert c['energy_matched_package_is_CPTP'] is False


def test_total_replacement_kraus_completeness_and_all_operator_basis_returns(data):
    r=data['thermal_replacement'];p=list(map(Q,data['canonical_packages'][3]['law']))
    assert len(r['rank_one_kraus'])==4096
    gram=[Q(0)]*64
    for k in r['rank_one_kraus']:
        a,b=map(Q,k['coefficient_Qsqrt2'])
        assert a*b==0 and a*a+2*b*b==p[k['output']]
        gram[k['input']]+=a*a+2*b*b
    assert gram==[1]*64
    assert r['all_matrix_unit_trace_coefficients']==[[int(i==j) for j in range(64)] for i in range(64)]
    # A coherent input supported on |0>,|1> has the same reset return: the
    # single-column Kraus terms discard its off-diagonal matrix units.
    output=[Q(0)]*64
    for k in r['rank_one_kraus']:
        if k['input'] in [0,1]:
            a,b=map(Q,k['coefficient_Qsqrt2']);output[k['output']]+=(a*a+2*b*b)/2
    assert output==p
    assert 0<Q(r['sigma_purity'])<1 and r['sigma_is_native_basis_source'] is False


def test_reset_host_is_distinct_process_and_can_change_old_radiation(data):
    r=data['thermal_replacement'];w=r['extended_adapter']
    assert r['distinct_process'] is True and r['acts_on_physical_wires']==list(range(6))
    assert r['clock_update_to_cut']==6 and r['source_host_extension']['new_index']==6
    assert w['prior']==['1/6']*6+['0'] and w['macro_CD']==[]
    assert all(row==['0','0','0','1'] for row in w['micro_to_future_macro'])
    assert r['old_radiation_change_witness']['before_law']!=r['old_radiation_change_witness']['after_law']
    assert r['old_radiation_change_witness']['equal'] is False
    assert data['scope']['reset_is_native_Clifford_program'] is False
    assert data['controls']['spectral_lens']['macro_CD']==[]


def set_at(data,path,value):
    for key in path[:-1]:data=data[key]
    data[path[-1]]=value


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
    if type(value) is str:return value+'__wrong'
    if value==[]:return [[2,'1']]
    if value is None:return 'unsupported'
    raise AssertionError(value)


SHAPE=build_models()
PACKAGE_MUTATIONS=list(leaves(SHAPE['canonical_packages'][2]))


@pytest.mark.parametrize('path,value',PACKAGE_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in PACKAGE_MUTATIONS])
def test_every_field_of_actual_five_wire_gibbs_package_rejects_corruption(data,path,value):
    bad=deepcopy(data['canonical_packages'][2]);set_at(bad,path,corrupt(value))
    with pytest.raises(ValueError):checker.audit_package(bad,5,2)


SCOPE_MUTATIONS=list(leaves(SHAPE['scope'],('scope',)))+list(leaves(SHAPE['provenance'],('provenance',)))


@pytest.mark.parametrize('path,value',SCOPE_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in SCOPE_MUTATIONS])
def test_all_scope_and_provenance_fields_reject_corruption(data,path,value):
    bad=deepcopy(data);set_at(bad,path,corrupt(value))
    with pytest.raises(ValueError):checker.check_payload(bad)


SCIENTIFIC_MUTATIONS=[
 (('schema',),'wrong-schema'),
 (('source','emission_order'),[0,1,2,3,4,5]),
 (('source','full_columns',63),0),
 (('source','number_hamiltonian_wire_coefficients',0),2),
 (('source','catalog',0,'cuts',2,'density','entries',0,0),5),
 (('source','original_input_parameters','quantum_diary'),True),
 (('source','catalog',0,'cuts',1,'energy'),1),
 (('source','catalog',1,'cuts',2,'radiation_column'),17),
 (('source','schedule',1,'gates'),[{'name':'cx','wires':[0,2]}]),
 (('window_adapter','prior',0),'1/3'),
 (('window_adapter','actual_next',2),2),
 (('window_adapter','lens',1),1),
 (('window_adapter','macro_chart',1,1),2),
 (('window_adapter','macro_prior',0),'1/2'),
 (('window_adapter','micro_to_future_macro',0),['0','1/2','1/2','0']),
 (('window_adapter','bayes_posterior',0,0),'1'),
 (('window_adapter','macro_kernel',0),['0','1','0','0']),
 (('window_adapter','macro_CD',0,1),'1/2'),
 (('window_adapter','conditional_KL',0),[]),
 (('window_adapter','prior_stationary'),True),
 (('controls','spectral_lens','macro_CD'),[[2,'1/3']]),
 (('controls','no_current_package_postprocessing','postprocessing_exists'),True),
 (('controls','thermal_split','diary_descends_to_package'),True),
 (('controls','full_source_distinction','terminal_emitted_columns',0),5),
 (('controls','package_nonaffinity','equal'),True),
 (('controls','package_nonaffinity','pair11_package_of_mixture'),'1/10'),
 (('thermal_replacement','rank_one_kraus',1,'coefficient_Qsqrt2'),['1/27','1/27']),
 (('thermal_replacement','rank_one_kraus',2048,'input'),1),
 (('thermal_replacement','rank_one_kraus',4095,'output'),0),
 (('thermal_replacement','all_matrix_unit_trace_coefficients',0,1),1),
 (('thermal_replacement','kraus_completeness_diagonal',0),'0'),
 (('thermal_replacement','source_host_extension','label'),'native basis source0'),
 (('thermal_replacement','old_radiation_change_witness','equal'),True),
 (('thermal_replacement','clock_update_to_cut'),4),
 (('thermal_replacement','acts_on_physical_wires'),[0,1]),
 (('thermal_replacement','sigma_is_native_basis_source'),True),
 (('thermal_replacement','extended_adapter','prior',6),'1/7'),
 (('thermal_replacement','extended_adapter','macro_CD'),[[2,'1/3']]),
]


@pytest.mark.parametrize('path,value',SCIENTIFIC_MUTATIONS,ids=['/'.join(map(str,p)) for p,v in SCIENTIFIC_MUTATIONS])
def test_checker_rejects_scientific_false_controls(data,path,value):
    bad=deepcopy(data);set_at(bad,path,value)
    with pytest.raises(ValueError):checker.check_payload(bad)


@pytest.mark.parametrize('path',[
 ('canonical_packages',),('canonical_packages',0,'law'),('source','full_columns'),('source','catalog'),
 ('source','catalog',0,'cuts'),('window_adapter','host_labels'),('window_adapter','transition'),
 ('thermal_replacement','rank_one_kraus'),('thermal_replacement','all_matrix_unit_trace_coefficients'),
 ('thermal_replacement','extended_adapter','transition'),
])
def test_missing_coverage_rejected(data,path):
    bad=deepcopy(data);at=bad
    for key in path:at=at[key]
    at.pop()
    with pytest.raises(ValueError):checker.check_payload(bad)


def test_extra_claim_rejected(data):
    bad=deepcopy(data);bad['physical_Hawking_proof']=True
    with pytest.raises(ValueError):checker.check_payload(bad)


def test_manifest_binds_complete_actual_sources_proofs_and_artifact():
    checker.check_manifest(json.loads((BASE/'manifest.json').read_text()))


@pytest.mark.parametrize('group',['sources','artifacts'])
@pytest.mark.parametrize('damage',['missing','hash','extra'])
def test_manifest_corruptions_rejected(group,damage):
    bad=json.loads((BASE/'manifest.json').read_text());key=next(iter(bad[group]))
    if damage=='missing':bad[group].pop(key)
    elif damage=='hash':bad[group][key]='0'*64
    else:bad[group]['unregistered']='0'*64
    with pytest.raises(ValueError):checker.check_manifest(bad)
