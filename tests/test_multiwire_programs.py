import copy,importlib.util,json
from pathlib import Path
import pytest
ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('multiwire_checker',ROOT/'scripts/check_multiwire_program_models.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
ZERO=['0','0','0','0'];ONE=['1','0','0','0']

@pytest.fixture(scope='module')
def data():return json.loads((ROOT/'certificates/multiwire_programs_v1/models.json').read_text())


def word(data,a,kind='measure'):
    return next(w for w in data['bounded'][a]['words'] if w['word'] and w['word'][0]['kind']==kind)


def test_complete_parallel_ancilla_output_and_free_readout_class(data):
    assert [len(b['layers']) for b in data['bounded']]==[9,73]
    assert [len(b['words']) for b in data['bounded']]==[10,74]
    assert [b['code_count'] for b in data['bounded']]==[48,848]
    assert len(checker.fixed_layers(2))==73


def test_parallel_T_count_and_T_depth_differ(data):
    row=next(w for w in data['bounded'][1]['words'] if w['word']==[
        dict(kind='gates',gates=[dict(name='t',wires=[0]),dict(name='t',wires=[1])])])
    assert row['costs']==dict(depth=1,gate_depth=1,gates=2,t_count=2,t_depth=1,measurement_rounds=0)
    checker.check_word_header(row,2,row['word'])


def test_terminal_program_reads_multiple_diary_bits_without_formation_control(data):
    row=data['terminal'][-1]
    assert row['spec']['m']==2 and row['spec']['k']==1 and len(row['runs'])==8
    assert row['ancillas']==0 and row['output']==[] and row['costs']['measurement_rounds']==1
    assert checker.check_terminal(row,checker.expected_specs()[-1])==8


@pytest.mark.parametrize('mutation',['width','ancillas','preparation','output_class','layers','parallel_layer',
    'program_coverage','code_count'])
def test_rejects_incomplete_or_changed_bounded_language(data,mutation):
    row=copy.deepcopy(data['bounded'][1])
    if mutation=='width':row['width']=1
    elif mutation=='ancillas':row['ancillas']=0
    elif mutation=='preparation':row['preparation'][2][0]=ONE
    elif mutation=='output_class':row['outputs'].pop()
    elif mutation=='layers':row['layers'].pop()
    elif mutation=='parallel_layer':row['layers'].remove(next(l for l in row['layers'] if l['kind']=='gates' and len(l['gates'])==2))
    elif mutation=='program_coverage':row['words'].pop()
    elif mutation=='code_count':row['code_count']=847
    with pytest.raises(ValueError):checker.check_bounded(row,1,checker.fixed_inputs())


@pytest.mark.parametrize('mutation',['cost','histories','operator','source','prepared','branch','probability',
    'outputs','output_wires','quantum_discard','record_coherence','maps','mask','pushforward','reference_coverage','reference'])
def test_rejects_false_realized_program_semantics(data,mutation):
    row=copy.deepcopy(word(data,1));expected=copy.deepcopy(row['word']);run=row['runs'][0];out=run['outputs'][-1]
    if mutation=='cost':row['costs']['measurement_rounds']=0
    elif mutation=='histories':row['histories'][0][0].append(0)
    elif mutation=='operator':row['operators'][0][0][0]=ZERO
    elif mutation=='source':run['source']='one'
    elif mutation=='prepared':run['prepared'][0][0]=ZERO
    elif mutation=='branch':run['branches'][0][0][0]=ZERO
    elif mutation=='probability':run['probabilities'][0]=ZERO
    elif mutation=='outputs':run['outputs'].pop()
    elif mutation=='output_wires':out['wires']=[0]
    elif mutation=='quantum_discard':out['branches'][0][0][0]=ZERO
    elif mutation=='record_coherence':out['recorded'][0][-1]=ONE
    elif mutation=='maps':row['all_classical_maps'].pop()
    elif mutation=='mask':row['all_classical_maps'][0]['mask']=1
    elif mutation=='pushforward':row['all_classical_maps'][0]['probability_one'][0]=ONE
    elif mutation=='reference_coverage':row['reference_outputs'].pop()
    elif mutation=='reference':row['reference_outputs'][-1]['density'][0][0]=ONE
    b=data['bounded'][1];prep=checker.read_matrix(b['preparation'],4,2)
    with pytest.raises(ValueError):checker.check_bound_word(row,2,expected,checker.fixed_inputs(),b['outputs'],prep)


@pytest.mark.parametrize('bad',[
    dict(kind='gates',gates=[dict(name='h',wires=[0]),dict(name='t',wires=[0])]),
    dict(kind='gates',gates=[dict(name='cx',wires=[0,0])]),
    dict(kind='gates',gates=[dict(name='cx',wires=[0,2])]),
    dict(kind='gates',gates=[dict(name='h',wires=[0]),dict(name='cx',wires=[0,1])]),
    dict(kind='gates',gates=[]),
    dict(kind='measure',axes=[None,None]),
    dict(kind='measure',axes=['x','y']),
])
def test_rejects_unlawful_parallel_or_measurement_instructions(bad):
    with pytest.raises(ValueError):checker.instruction(2,bad)


@pytest.mark.parametrize('mutation',['compiled','inverse','program','cost','ancilla','output','history','operator',
    'decode','source_label','radiation','branch','probability','return','formation_coverage','spec'])
def test_rejects_false_original_source_decoder_return(data,mutation):
    row=copy.deepcopy(data['terminal'][-1]);run=row['runs'][0]
    if mutation=='compiled':row['compiled_word'].pop()
    elif mutation=='inverse':row['inverse'][0]['name']='s'
    elif mutation=='program':row['program'][-1]['axes'][0]='x'
    elif mutation=='cost':row['costs']['depth']-=1
    elif mutation=='ancilla':row['ancillas']=1
    elif mutation=='output':row['output']=[0]
    elif mutation=='history':row['histories'].pop()
    elif mutation=='operator':row['operators'][0][0][0]=['1','0','0','0']
    elif mutation=='decode':row['decode'][0]=1
    elif mutation=='source_label':run['diary']=1
    elif mutation=='radiation':run['radiation'][0][0]=ZERO
    elif mutation=='branch':run['branches'][0][0][0]=ZERO
    elif mutation=='probability':run['probabilities'][0]=ZERO
    elif mutation=='return':run['returned'][0]=ZERO
    elif mutation=='formation_coverage':row['runs'].pop()
    elif mutation=='spec':row['spec']['schedule'][0]['emitted']=0
    with pytest.raises(ValueError):checker.check_terminal(row,checker.expected_specs()[-1])


@pytest.mark.parametrize('mutation',['inputs','phase','coverage','continuation','record'])
def test_rejects_product_only_or_false_entangled_continuation(data,mutation):
    row=copy.deepcopy(data['correlated'])
    if mutation=='inputs':row['inputs'].pop()
    elif mutation=='phase':row['inputs'][1]['density'][0][-1]=['0','0','1/2','0']
    elif mutation=='coverage':row['cases'].pop()
    elif mutation=='continuation':row['cases'][-1]['word'].reverse()
    elif mutation=='record':row['cases'][0]['runs'][0]['recorded'][0][-1]=ONE
    with pytest.raises(ValueError):checker.check_correlated(row)
