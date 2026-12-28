import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('tomography_checker',ROOT/'scripts/check_tomography_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
ZERO=['0','0','0','0'];ONE=['1','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/tomography_v1/models.json').read_text())


def test_full_physical_program_and_source_return(data):
    out=checker.check_payload(data)
    assert [out[x] for x in ['programs','branches','source_program_cases','probabilities','reconstructed_sources']]==[85,585,257,1761,11]
    assert not out['finite_sample_reconstruction'] and not out['predictive_saturation']


def test_y_coherence_is_hidden_below_grade_but_returned_by_a_paid_program(data):
    assert len(data['low_grade']['codes'])==48
    assert all(c['laws'][0]==c['laws'][1] for c in data['low_grade']['codes'])
    y=next(t for t in data['tomography'][1]['tests'] if t['labels']==[2])
    assert y['costs']['depth']==2 and y['costs']['measurement_rounds']==1
    assert y['runs'][0]['probabilities']==[ONE,ZERO] and y['runs'][1]['probabilities']==[ZERO,ONE]


def test_current_equal_density_does_not_determine_newly_emitted_access(data):
    a,b=data['native_cuts']
    assert a['cuts'][2]['radiation']==b['cuts'][2]['radiation']
    assert a['cuts'][3]['radiation']!=b['cuts'][3]['radiation']
    assert a['cuts'][1]['whole']==a['cuts'][3]['whole']
    assert b['cuts'][1]['whole']==b['cuts'][3]['whole']


def test_after_semantic_boundary_joint_leakage_changes_the_required_certificate(data):
    p=data['after_semantic_joint'];out=checker.check_after_semantic(p)
    assert out['after_semantic_exterior_codes']==848 and out['paid_exterior_depth']==2 and out['compatible_joint_depth']==1
    assert p['sources'][0]['exterior']!=p['sources'][1]['exterior']
    assert p['sources'][0]['infall']==p['sources'][1]['infall'] and p['sources'][0]['ab']==p['sources'][1]['ab']
    assert p['conditional_information_bits']=='1' and not out['after_semantic_full_lean_adapter']


@pytest.mark.parametrize('mutation',['coverage','wires','source_coverage','source_kind','source_density','test_coverage','labels',
    'word','depth','t_count','pauli','branch_coverage','history','outcome','sign','operator','effect',
    'run_coverage','run_source','probability','expectation','reconstruction_coverage','reconstruction_diagonal','reconstruction_coherence'])
def test_rejects_false_tomographic_implementations_and_returns(data,mutation):
    rows=copy.deepcopy(data['tomography']);r=rows[1];t=r['tests'][2];b=t['branches'][0]
    if mutation=='coverage':rows.pop()
    elif mutation=='wires':r['wires']=2
    elif mutation=='source_coverage':r['sources'].pop()
    elif mutation=='source_kind':r['sources'][0]['source']['kind']='oracle'
    elif mutation=='source_density':r['sources'][0]['density'][0][1]=ZERO
    elif mutation=='test_coverage':r['tests'].pop()
    elif mutation=='labels':t['labels']=[1]
    elif mutation=='word':t['word'][0]['gates'][0]['name']='s'
    elif mutation=='depth':t['costs']['depth']=1
    elif mutation=='t_count':t['costs']['t_count']=1
    elif mutation=='pauli':t['pauli'][0][1]=ONE
    elif mutation=='branch_coverage':t['branches'].pop()
    elif mutation=='history':b['history']=[]
    elif mutation=='outcome':b['outcome']=1
    elif mutation=='sign':b['sign']=-1
    elif mutation=='operator':b['operator'][0][0]=ZERO
    elif mutation=='effect':b['effect'][0][0]=ZERO
    elif mutation=='run_coverage':t['runs'].pop()
    elif mutation=='run_source':t['runs'][0]['source']='y1'
    elif mutation=='probability':t['runs'][0]['probabilities'][0]=ZERO
    elif mutation=='expectation':t['runs'][0]['pauli_expectation']=ZERO
    elif mutation=='reconstruction_coverage':r['reconstructed'].pop()
    elif mutation=='reconstruction_diagonal':r['reconstructed'][0][0][0]=ZERO
    elif mutation=='reconstruction_coherence':r['reconstructed'][0][0][1]=ZERO
    with pytest.raises(ValueError):checker.check_cells(rows)


@pytest.mark.parametrize('mutation',['coverage','cap','depth','word','output','decode','first_law','second_law','scope'])
def test_rejects_incomplete_or_false_below_grade_exclusions(data,mutation):
    row=copy.deepcopy(data['low_grade']);c=row['codes'][0]
    if mutation=='coverage':row['codes'].pop()
    elif mutation=='cap':row['ancilla_cap']=1
    elif mutation=='depth':row['depth']=0
    elif mutation=='word':c['word']=[dict(kind='measure',axes=['x'])]
    elif mutation=='output':c['output']=[0]
    elif mutation=='decode':c['decode']=[True]
    elif mutation=='first_law':c['laws'][0][0]=ZERO
    elif mutation=='second_law':c['laws'][1][0]=ZERO
    elif mutation=='scope':row['scope']='all ancillas excluded; exact state reconstruction free'
    with pytest.raises(ValueError):checker.check_low_grade(row)


@pytest.mark.parametrize('mutation',['coverage','diary','schedule','cut_coverage','time','emitted','chart','whole','radiation','future'])
def test_rejects_false_original_cut_returns(data,mutation):
    rows=copy.deepcopy(data['native_cuts']);r=rows[0];cut=r['cuts'][2]
    if mutation=='coverage':rows.pop()
    elif mutation=='diary':r['diary']=1
    elif mutation=='schedule':r['spec']['emission_order']=[0,1,2]
    elif mutation=='cut_coverage':r['cuts'].pop()
    elif mutation=='time':cut['time']=1
    elif mutation=='emitted':cut['emitted']=[2,1]
    elif mutation=='chart':cut['radiation_order']=[1,2]
    elif mutation=='whole':cut['whole'][0][6]=ZERO
    elif mutation=='radiation':cut['radiation'][0][0]=ZERO
    elif mutation=='future':r['cuts'][3]['radiation'][0][6]=ZERO
    with pytest.raises(ValueError):checker.check_native(rows)


@pytest.mark.parametrize('mutation',['scope','schedule','source_coverage','whole','exterior','infall','ab','word_coverage','cap',
    'codes','word','cost','history','law','decoder_coverage','decoder_word','decoder_cost','decoder_source','decoder_law',
    'decoder_parity','conditional','exterior_entropy','joint_entropy'])
def test_rejects_false_after_semantic_joint_evidence(data,mutation):
    r=copy.deepcopy(data['after_semantic_joint']);s=r['sources'][0];low=r['below_grade'];w=low['words'][0];d=r['decoders'][0]
    if mutation=='scope':r['scope']='universal C.5 refuted without an instrument adapter'
    elif mutation=='schedule':r['spec']['gates'].pop()
    elif mutation=='source_coverage':r['sources'].pop()
    elif mutation=='whole':s['whole'][0][0]=ZERO
    elif mutation=='exterior':s['exterior'][0][0]=ZERO
    elif mutation=='infall':s['infall'][0][0]=ZERO
    elif mutation=='ab':s['ab'][0][0]=ZERO
    elif mutation=='word_coverage':low['words'].pop()
    elif mutation=='cap':low['ancilla_cap']=1
    elif mutation=='codes':low['complete_codes']=847
    elif mutation=='word':w['word']=[dict(kind='measure',axes=['x','x'])]
    elif mutation=='cost':w['costs']['depth']=1
    elif mutation=='history':w['histories'].append([])
    elif mutation=='law':w['laws'][0][0]=ZERO
    elif mutation=='decoder_coverage':r['decoders'].pop()
    elif mutation=='decoder_word':d['word'][0]['gates'].pop()
    elif mutation=='decoder_cost':d['costs']['depth']=1
    elif mutation=='decoder_source':d['runs'][0]['diary']=1
    elif mutation=='decoder_law':d['runs'][0]['probabilities'][0]=ZERO
    elif mutation=='decoder_parity':d['runs'][0]['parity_law'][0]=ZERO
    elif mutation=='conditional':r['conditional_information_bits']='0'
    elif mutation=='exterior_entropy':r['exterior_diary_entropy_bits']='0'
    elif mutation=='joint_entropy':r['joint_diary_entropy_bits']='1'
    with pytest.raises(ValueError):checker.check_after_semantic(r)


@pytest.mark.parametrize('mutation',['schema','interpretation','prediction','axis','order'])
def test_rejects_uncharged_or_overstated_tomography_scopes(data,mutation):
    row=copy.deepcopy(data)
    if mutation=='schema':row['schema_version']=2
    elif mutation=='interpretation':row['convention']['interpretation']='exact density returned on a single copy at depth two'
    elif mutation=='prediction':row['convention']['predictive_scope']='all future evaporation is already determined'
    elif mutation=='axis':row['convention']['tests']='Y sign discarded'
    elif mutation=='order':row['convention']['matrix_order']='free output basis permutations'
    with pytest.raises(ValueError):checker.check_payload(row)
