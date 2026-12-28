#!/usr/bin/env python3
"""Independent Gaussian-rational audit of the fixed P46 two-wire experiment.

The record field names are the explicit producer schema contract. Arithmetic
is reconstructed independently: fixed basis-action columns, inverse-unitary
conjugation and partial trace, rather than the producer's Kraus-sum decoder.
No producer, SymPy, floating-point engine or eigensolver is imported. This
checks the finite fixture, not a Lean kernel result or a geometric island.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from copy import deepcopy
import json

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'scripts'
PRODUCER=ROOT/'src/six_birds_bh/island_growth.py'
MODEL=ROOT/'certificates/island_growth_v1/models.json'
KEYS={
 'top':set('schema producer_sha256 source uniform_decoder corrupted_decoder matrix_units pauli_states bell_reference_input sectors scope'.split()),
 'source':set('basis_order logical_qubits formation_qubits physical_qubits gate_word emission_schedule raw_unitary normalization_squared raw_gram normalized_unitarity resources'.split()),
 'schedule':set('clock_before available_wires gate_word emitted_wire clock_after'.split()),
 'gate':{'gate','wires'},
 'resources':set('physical_input_qubits physical_output_qubits additional_ancilla_qubits discarded_existing_qubits gate_count measurement_rounds T_count'.split()),
 'decoder':set('gate_word raw_inverse normalization_squared raw_kraus raw_kraus_gram_sum normalized_completeness resources'.split()),
 'sector':set('formation_bit append_isometry raw_code_isometry normalization_squared raw_code_gram normalized_isometry raw_decoder_code_products matrix_unit_returns complex_phase_return pauli_density_returns reference_choi first_radiation_collision corrupted_decoder_control'.split()),
 'unit_input':{'row','column','operator'},'state_input':{'name','density'},
 'unit_return':set('row column input cut_square_returns terminal_physical decoded identity_return'.split()),
 'cut_return':set('clock emitted_wires direct_code_route prepare_evolve_discard_route equal'.split()),
 'phase_return':{'input','terminal_physical','decoded','identity_return'},
 'state_return':{'name','input_density','terminal_physical_density','decoded_density','identity_return'},
 'choi':set('reference_qubits reference_physical_density decoded_reference_logical_density decoded_bell_equal reference_physical_trace reference_physical_purity'.split()),
 'collision':set('logical_inputs terminal_physical_densities first_radiation_densities current_equal terminal_physical_distinct logical_Z_values terminal_decoded_densities terminal_target_return'.split()),
 'corruption':set('logical_input terminal_physical_density actual_decoded_density required_density difference_actual_minus_required actual_logical_Z required_logical_Z absolute_Z_defect trace_distance fails_return'.split()),
 'scope':set('finite_source_and_schedule decoder_uniform_over_formation_bit all_four_complex_matrix_units complex_phase_probe six_pauli_eigenstate_densities full_reference_choi_return first_radiation_collision actual_corrupted_decoder_failure unknown_quantum_description_access early_island_claim Page_time_claim geometric_claim Lean_kernel_result_claim independent_checker_claim'.split())}

def need(ok,why):
 if not ok:raise ValueError(why)
def record(kind,x):need(isinstance(x,dict) and set(x)==KEYS[kind],'closed '+kind+' schema')
def no_floats(x):
 need(not isinstance(x,float),'floating point in exact certificate')
 if isinstance(x,dict):
  for y in x.values():no_floats(y)
 elif isinstance(x,list):
  for y in x:no_floats(y)
def field(row,key,value):
 actual=row[key]
 if type(value) in (bool,int,str):need(type(actual) is type(value),'field type: '+key)
 need(actual==value,'field value: '+key)
def rat(x):need(isinstance(x,str),'exact rational string');return Q(x)
def scalar(x):return x if isinstance(x,tuple) else (Q(x),Q())
ZERO=(Q(),Q());ONE=(Q(1),Q());II=(Q(),Q(1))
def cadd(x,y):x=scalar(x);y=scalar(y);return(x[0]+y[0],x[1]+y[1])
def cmul(x,y):x=scalar(x);y=scalar(y);return(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def csub(x,y):return cadd(x,cmul(-1,y))
def star(x):return(x[0],-x[1])
def csum(xs):
 out=ZERO
 for x in xs:out=cadd(out,x)
 return out
def pair(raw):need(isinstance(raw,list) and len(raw)==2,'Gaussian pair shape');return(rat(raw[0]),rat(raw[1]))
def matrix(raw):
 need(isinstance(raw,list) and bool(raw) and all(isinstance(r,list) for r in raw),'matrix shape')
 need(len(raw[0])>0 and all(len(r)==len(raw[0]) for r in raw),'rectangular matrix')
 return [[pair(v) for v in r] for r in raw]
def same_matrix(raw,expected,why):need(matrix(raw)==expected,why)
def adj(a):return [[star(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]
def mm(a,b):
 need(len(a[0])==len(b),'matrix product dimensions')
 return [[csum(cmul(x,y) for x,y in zip(row,col,strict=True)) for col in zip(*b)] for row in a]
def scale(q,a):return [[cmul(q,x) for x in row] for row in a]
def ident(n):return [[scalar(int(i==j)) for j in range(n)] for i in range(n)]
def kron(a,b):return [[cmul(a[i//len(b)][j//len(b[0])],b[i%len(b)][j%len(b[0])]) for j in range(len(a[0])*len(b[0]))] for i in range(len(a)*len(b))]
def trace(a):return csum(a[i][i] for i in range(len(a)))
def conjugate(a,p,norm=Q(1)):return scale(norm,mm(mm(a,p),adj(a)))
def prefix_trace(a,count):
 out=2**count;need(len(a)%out==0,'partial trace dimensions');rest=len(a)//out
 return [[csum(a[i*rest+r][j*rest+r] for r in range(rest)) for j in range(out)] for i in range(out)]
def unit(i,j):return [[scalar(int(r==i and c==j)) for c in range(2)] for r in range(2)]
def pure(p):need(p==adj(p) and trace(p)==ONE and mm(p,p)==p,'normalized Hermitian projector/Gram positivity')
def resources(row,gates,output,discard):
 record('resources',row)
 for key,value in dict(physical_input_qubits=2,physical_output_qubits=output,additional_ancilla_qubits=0,discarded_existing_qubits=discard,gate_count=gates,measurement_rounds=0,T_count=0).items():field(row,key,value)
def gates(raw,expected):
 need(isinstance(raw,list),'gate word')
 for g in raw:
  record('gate',g);need(type(g['gate']) is str,'gate name type')
  need(isinstance(g['wires'],list) and all(type(w) is int and 0<=w<2 for w in g['wires']),'integer gate wires')
  need(len(set(g['wires']))==len(g['wires']),'distinct gate wires')
 need(raw==expected,'fixed independently specified gate word')
def unit_indices(row):
 need(all(type(row[k]) is int and row[k] in (0,1) for k in ('row','column')),'integer matrix-unit indices')
SOURCE=[{'gate':'H','wires':[0]},{'gate':'CX','wires':[0,1]}]
DECODER=[{'gate':'CX','wires':[0,1]},{'gate':'H','wires':[0]}]
# These columns follow directly from |d,f> -> (|0,f>+(-1)^d|1,f xor 1>)/sqrt(2).
U=[[scalar(v) for v in row] for row in [[1,0,1,0],[0,1,0,1],[0,1,0,-1],[1,0,-1,0]]]
X=[[ZERO,ONE],[ONE,ZERO]]
def decode(p):return prefix_trace(conjugate(adj(U),p,Q(1,2)),1)
def bad_decode(p):return conjugate(X,decode(p))
def states():return {'Z+':unit(0,0),'Z-':unit(1,1),'X+':scale(Q(1,2),[[ONE,ONE],[ONE,ONE]]),'X-':scale(Q(1,2),[[ONE,scalar(-1)],[scalar(-1),ONE]]),'Y+':scale(Q(1,2),[[ONE,cmul(-1,II)],[II,ONE]]),'Y-':scale(Q(1,2),[[ONE,II],[cmul(-1,II),ONE]])}
def bell():return [[scalar(Q(1,2)) if i in (0,3) and j in (0,3) else ZERO for j in range(4)] for i in range(4)]

def audit(model):
 no_floats(model);record('top',model);field(model,'schema','P46-ISLAND-CODE-SQUARE-v1')
 field(model,'producer_sha256',sha256(PRODUCER.read_bytes()).hexdigest())
 src=model['source'];record('source',src);field(src,'basis_order',['00','01','10','11'])
 for key,value in dict(logical_qubits=1,formation_qubits=1,physical_qubits=2).items():field(src,key,value)
 gates(src['gate_word'],SOURCE);same_matrix(src['raw_unitary'],U,'actual H/CX unitary');need(rat(src['normalization_squared'])==Q(1,2),'source normalization')
 gram=mm(adj(U),U);same_matrix(src['raw_gram'],gram,'source raw Gram');need(scale(Q(1,2),gram)==ident(4),'normalized unitary');same_matrix(src['normalized_unitarity'],ident(4),'normalized unitary field');resources(src['resources'],2,2,0)
 expected_schedule=[dict(clock_before=0,available_wires=[0,1],gate_word=SOURCE,emitted_wire=0,clock_after=1),dict(clock_before=1,available_wires=[1],gate_word=[],emitted_wire=1,clock_after=2)]
 need(len(src['emission_schedule'])==2,'schedule coverage')
 for row,expected in zip(src['emission_schedule'],expected_schedule,strict=True):
  record('schedule',row)
  for key in ('clock_before','clock_after','emitted_wire'):field(row,key,expected[key])
  need(isinstance(row['available_wires'],list) and all(type(w) is int for w in row['available_wires']),'integer available wires')
  gates(row['gate_word'],expected['gate_word']);need(row==expected,'legal source/emission chart')
  for g in row['gate_word']:need(set(g['wires'])<=set(row['available_wires']),'gates avoid prior radiation')
 decoder_kraus={}
 for name,raw,word in [('uniform_decoder',adj(U),DECODER),('corrupted_decoder',mm(kron(X,ident(2)),adj(U)),DECODER+[{'gate':'X','wires':[0]}])]:
  row=model[name];record('decoder',row);gates(row['gate_word'],word);same_matrix(row['raw_inverse'],raw,'decoder actual word operator');need(rat(row['normalization_squared'])==Q(1,2),'decoder normalization')
  ks=[[[raw[2*d+b][i] for i in range(4)] for d in range(2)] for b in range(2)];decoder_kraus[name]=ks
  need(len(row['raw_kraus'])==2,'complete Kraus coverage')
  for actual,expected in zip(row['raw_kraus'],ks,strict=True):same_matrix(actual,expected,'actual decoder Kraus rows')
  kg=[[csum(mm(adj(k),k)[i][j] for k in ks) for j in range(4)] for i in range(4)]
  same_matrix(row['raw_kraus_gram_sum'],kg,'Kraus Gram sum');need(scale(Q(1,2),kg)==ident(4),'total CPTP decoder');same_matrix(row['normalized_completeness'],ident(4),'completeness field');resources(row['resources'],len(word),1,1)
 expected_units=[(i,j) for i in range(2) for j in range(2)]
 need([(e['row'],e['column']) for e in model['matrix_units']]==expected_units,'complete input matrix units')
 for row in model['matrix_units']:record('unit_input',row);unit_indices(row);same_matrix(row['operator'],unit(row['row'],row['column']),'input matrix unit')
 st=states();need([row['name'] for row in model['pauli_states']]==list(st),'Pauli input coverage')
 for row in model['pauli_states']:record('state_input',row);same_matrix(row['density'],st[row['name']],'actual Pauli input');pure(st[row['name']])
 same_matrix(model['bell_reference_input'],bell(),'actual Bell reference input');pure(bell())
 need([s['formation_bit'] for s in model['sectors']]==[0,1],'both unknown formation inputs')
 counts=dict(formation_sectors=2,matrix_unit_returns=0,cut_squares=0,complex_phase_returns=0,pauli_density_returns=0,reference_choi_returns=0,first_radiation_collisions=0,corrupted_decoder_defects=0)
 for sector in model['sectors']:
  record('sector',sector);f=sector['formation_bit'];need(type(f) is int and f in (0,1),'integer formation sector')
  app=[[scalar(int(i==2*d+f)) for d in range(2)] for i in range(4)];w=mm(U,app)
  same_matrix(sector['append_isometry'],app,'actual formation append');same_matrix(sector['raw_code_isometry'],w,'actual source code');need(rat(sector['normalization_squared'])==Q(1,2),'code normalization')
  wg=mm(adj(w),w);same_matrix(sector['raw_code_gram'],wg,'code Gram');need(scale(Q(1,2),wg)==ident(2),'actual isometry');same_matrix(sector['normalized_isometry'],ident(2),'isometry field')
  products=[mm(k,w) for k in decoder_kraus['uniform_decoder']];need(len(sector['raw_decoder_code_products'])==2,'all decoder/code products')
  for b,(actual,expected) in enumerate(zip(sector['raw_decoder_code_products'],products,strict=True)):
   same_matrix(actual,expected,'decoder/code product');need(expected==scale(2 if b==f else 0,ident(2)),'uniform all-complex operator return')
  need([(e['row'],e['column']) for e in sector['matrix_unit_returns']]==expected_units,'all matrix-unit return coverage')
  for row in sector['matrix_unit_returns']:
   record('unit_return',row);unit_indices(row);p=unit(row['row'],row['column']);same_matrix(row['input'],p,'unit response input');physical=conjugate(w,p,Q(1,2))
   same_matrix(row['terminal_physical'],physical,'full terminal code matrix');same_matrix(row['decoded'],decode(physical),'independent decoded matrix unit');need(decode(physical)==p,'identity on each matrix unit');field(row,'identity_return',True);counts['matrix_unit_returns']+=1
   need([c['clock'] for c in row['cut_square_returns']]==[0,1,2],'all three source cuts')
   for cut in row['cut_square_returns']:
    record('cut_return',cut);clock=cut['clock'];need(type(clock) is int and clock in (0,1,2),'integer cut clock')
    need(isinstance(cut['emitted_wires'],list) and all(type(w) is int for w in cut['emitted_wires']),'integer emitted wires')
    field(cut,'emitted_wires',list(range(clock)))
    before=conjugate(app,p) if clock==0 else physical;answer=prefix_trace(before,clock)
    same_matrix(cut['direct_code_route'],answer,'source code route at cut');same_matrix(cut['prepare_evolve_discard_route'],answer,'prepare/evolve/discard route');field(cut,'equal',True);counts['cut_squares']+=1
  row=sector['complex_phase_return'];record('phase_return',row);p=scale(II,unit(0,1));physical=conjugate(w,p,Q(1,2))
  same_matrix(row['input'],p,'nonreal off-diagonal input');same_matrix(row['terminal_physical'],physical,'nonreal physical response');same_matrix(row['decoded'],decode(physical),'nonreal decoded response');need(decode(physical)==p,'nonreal identity return');field(row,'identity_return',True);counts['complex_phase_returns']+=1
  need([row['name'] for row in sector['pauli_density_returns']]==list(st),'all Pauli output coverage')
  for row in sector['pauli_density_returns']:
   record('state_return',row);p=st[row['name']];physical=conjugate(w,p,Q(1,2));same_matrix(row['input_density'],p,'Pauli response input');same_matrix(row['terminal_physical_density'],physical,'Pauli physical density');pure(physical);same_matrix(row['decoded_density'],decode(physical),'Pauli decoded density');need(decode(physical)==p,'Pauli target return');field(row,'identity_return',True);counts['pauli_density_returns']+=1
  row=sector['reference_choi'];record('choi',row);rw=kron(ident(2),w);reference=conjugate(rw,bell(),Q(1,2));output=prefix_trace(conjugate(kron(ident(2),adj(U)),reference,Q(1,2)),2)
  same_matrix(row['reference_physical_density'],reference,'actual reference/code density');pure(reference);same_matrix(row['decoded_reference_logical_density'],output,'decoded reference/logical density');need(output==bell(),'full Bell Choi return');field(row,'decoded_bell_equal',True);field(row,'reference_qubits',1);need(pair(row['reference_physical_trace'])==trace(reference)==ONE,'reference trace');need(pair(row['reference_physical_purity'])==trace(mm(reference,reference))==ONE,'reference purity');counts['reference_choi_returns']+=1
  row=sector['first_radiation_collision'];record('collision',row);inputs=[unit(0,0),unit(1,1)];physical=[conjugate(w,p,Q(1,2)) for p in inputs];current=[prefix_trace(p,1) for p in physical]
  for key,expected in [('logical_inputs',inputs),('terminal_physical_densities',physical),('first_radiation_densities',current),('terminal_decoded_densities',[decode(p) for p in physical])]:
   need(len(row[key])==2,'collision pair coverage')
   for actual,p in zip(row[key],expected,strict=True):same_matrix(actual,p,'collision '+key)
  need(current==[scale(Q(1,2),ident(2))]*2 and physical[0]!=physical[1],'actual early collision / terminal separation');need([decode(p) for p in physical]==inputs,'terminal collision targets return')
  need(list(map(rat,row['logical_Z_values']))==[Q(1),Q(-1)],'different logical readouts')
  for key in ['current_equal','terminal_physical_distinct','terminal_target_return']:field(row,key,True)
  counts['first_radiation_collisions']+=1
  row=sector['corrupted_decoder_control'];record('corruption',row);physical0=physical[0];actual=bad_decode(physical0);required=inputs[0];diff=[[csub(actual[i][j],required[i][j]) for j in range(2)] for i in range(2)]
  for key,p in [('logical_input',required),('terminal_physical_density',physical0),('actual_decoded_density',actual),('required_density',required),('difference_actual_minus_required',diff)]:same_matrix(row[key],p,'corruption '+key)
  need(actual==inputs[1] and actual!=required,'actual faulty channel output');need(all(diff[i][j]==ZERO for i in range(2) for j in range(2) if i!=j),'diagonal defect difference')
  need(rat(row['actual_logical_Z'])==-1 and rat(row['required_logical_Z'])==1,'actual corrupted Z readouts');need(rat(row['absolute_Z_defect'])==2,'actual Z defect');need(rat(row['trace_distance'])==sum(abs(diff[i][i][0]) for i in range(2))/2==1,'actual trace distance');field(row,'fails_return',True);counts['corrupted_decoder_defects']+=1
 record('scope',model['scope'])
 for key in KEYS['scope']:
  field(model['scope'],key,key in {'finite_source_and_schedule','decoder_uniform_over_formation_bit','all_four_complex_matrix_units','complex_phase_probe','six_pauli_eigenstate_densities','full_reference_choi_return','first_radiation_collision','actual_corrupted_decoder_failure'})
 return counts

def mutations(model):
 cases=[
  ('source unitary coefficient',('source','raw_unitary',0,2,0),'-1'),
  ('source schedule access',('source','emission_schedule',0,'available_wires'),[0]),
  ('source normalization',('source','normalization_squared'),'1'),
  ('off-diagonal decoded response',('sectors',0,'matrix_unit_returns',1,'decoded',0,1,0),'0'),
  ('missing cut',('sectors',0,'matrix_unit_returns',0,'cut_square_returns'),[]),
  ('phase imaginary response',('sectors',1,'complex_phase_return','decoded',0,1,1),'0'),
  ('first-radiation collision',('sectors',0,'first_radiation_collision','first_radiation_densities',0,0,0,0),'1'),
  ('faulty output falsely corrected',('sectors',1,'corrupted_decoder_control','actual_decoded_density'),model['sectors'][1]['corrupted_decoder_control']['required_density']),
  ('faulty trace-distance hidden',('sectors',0,'corrupted_decoder_control','trace_distance'),'0'),
  ('decoder extra-ancilla claim',('uniform_decoder','resources','additional_ancilla_qubits'),1),
  ('faulty decoder gate-count claim',('corrupted_decoder','resources','gate_count'),2),
  ('source fingerprint',('producer_sha256',),'0'*64),
  ('kernel overclaim',('scope','Lean_kernel_result_claim'),True),
  ('independence overclaim',('scope','independent_checker_claim'),True),
  ('description-access overclaim',('scope','unknown_quantum_description_access'),True),
  ('extra physical claim',('physical_island_verified',),True),
  ('extra nested resource claim',('uniform_decoder','resources','free_oracle'),True),
  ('floating substitution',('sectors',0,'normalized_isometry',0,0,0),1.0),
  ('Boolean gate wire',('source','gate_word',0,'wires',0),False),
  ('Boolean formation sector',('sectors',1,'formation_bit'),True),
  ('Boolean matrix-unit index',('matrix_units',0,'row'),False),
  ('Boolean cut clock',('sectors',0,'matrix_unit_returns',0,'cut_square_returns',1,'clock'),True),
 ]
 rejected=[]
 for label,path,value in cases:
  altered=deepcopy(model);node=altered
  for key in path[:-1]:node=node[key]
  node[path[-1]]=deepcopy(value)
  try:audit(altered)
  except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError):rejected.append(label)
  else:raise AssertionError('accepted scientific corruption: '+label)
 return rejected

# CLI, outer schemas and source manifests are checked by the bundle wrapper.
