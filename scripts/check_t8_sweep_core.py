#!/usr/bin/env python3
"""Independent P49 arithmetic: stdlib Fraction/Gaussian reconstruction only.

No producer or Sympy import. All finite operator columns, Kraus operators,
channel matrix units, charges and controls are rebuilt. Simple-route minima
are enumerated independently of the producer's Floyd-Warshall implementation.
Closed records and strict primitive types reject unsupported extra science.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,permutations
from copy import deepcopy
import hashlib,json,time,argparse
ROOT=Path(__file__).resolve().parents[1]
# Explicit metadata authority path; relocation may substitute this literal only.
PRODUCER=ROOT/'src/six_birds_bh/t8_sweep.py'
ZERO=(F(0),F(0));ONE=(F(1),F(0))
class AuditFailure(ValueError):pass

def need(p,msg):
 if not p:raise AuditFailure(msg)
def g(r=0,i=0):return(F(r),F(i))
def plus(a,b):return(a[0]+b[0],a[1]+b[1])
def times(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def star(a):return(a[0],-a[1])
def zero(r,c=None):return[[ZERO for _ in range(r if c is None else c)]for _ in range(r)]
def identity(d):return[[ONE if i==j else ZERO for j in range(d)]for i in range(d)]
def basis_unit(d,i,j):
 a=zero(d);a[i][j]=ONE;return a
def adjoint(a):return[[star(a[i][j])for i in range(len(a))]for j in range(len(a[0]))]
def scale(a,c):return[[times(g(c),x)for x in row]for row in a]
def add(a,b):return[[plus(x,y)for x,y in zip(r,s)]for r,s in zip(a,b)]
def matrix(a):return[[[str(x[0]),str(x[1])]for x in row]for row in a]
def rational(a):return[[str(x)for x in row]for row in a]
def entries(a):return[[i,j,str(x[0]),str(x[1])]for i,row in enumerate(a)for j,x in enumerate(row)if x!=ZERO]
def trace_pair(a,b):
 answer=ZERO
 for i in range(len(a)):
  for j in range(len(a)):
   if a[i][j]!=ZERO and b[j][i]!=ZERO:answer=plus(answer,times(a[i][j],b[j][i]))
 return answer

def gram(ops,true_only=False):
 d=len(ops[0][0]);answer=zero(d)
 for op in ops:
  for r,row in enumerate(op):
   if true_only and r!=1:continue
   support=[(i,c)for i,c in enumerate(row)if c!=ZERO]
   for i,c in support:
    for j,e in support:answer[i][j]=plus(answer[i][j],times(star(c),e))
 return answer

def unit_response(ops,i,j):
 answer=zero(len(ops[0]))
 for op in ops:
  left=[(r,row[i])for r,row in enumerate(op)if row[i]!=ZERO]
  right=[(r,row[j])for r,row in enumerate(op)if row[j]!=ZERO]
  for r,c in left:
   for s,e in right:answer[r][s]=plus(answer[r][s],times(c,star(e)))
 return answer

def rank(a):
 a=[[F(x)for x in row]for row in a];r=0
 for c in range(len(a[0])):
  pivot=next((i for i in range(r,len(a))if a[i][c]),None)
  if pivot is None:continue
  a[r],a[pivot]=a[pivot],a[r];v=a[r][c];a[r]=[x/v for x in a[r]]
  for i in range(len(a)):
   if i!=r:
    v=a[i][c];a[i]=[x-v*y for x,y in zip(a[i],a[r])]
  r+=1
  if r==len(a):break
 return r

def exact_equal(a,b,path='payload'):
 need(type(a)is type(b),path+': exact type')
 if isinstance(b,dict):
  need(a.keys()==b.keys(),path+': closed record keys')
  for k in b:exact_equal(a[k],b[k],path+'.'+k)
 elif isinstance(b,list):
  need(len(a)==len(b),path+': exact list length')
  for i,(x,y)in enumerate(zip(a,b)):exact_equal(x,y,path+f'[{i}]')
 else:need(a==b,path+': incorrect value')

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def value_bits(w,k):return tuple((w//(2**i))%2 for i in range(k))
def transported(w,a,k):
 xs=list(value_bits(w,k));xs[0],xs[a]=xs[a],xs[0]
 return sum(b*2**i for i,b in enumerate(xs))

def simple_minima(raw):
 n=len(raw);additive=[[F(0)]*n for _ in range(n)];bottle=[[F(0)]*n for _ in range(n)]
 for x in range(n):
  for y in range(n):
   if x==y:continue
   others=[z for z in range(n)if z not in(x,y)];costs=[]
   for length in range(len(others)+1):
    for interior in permutations(others,length):
     route=(x,)+interior+(y,);edges=[raw[a][b]for a,b in zip(route,route[1:])]
     costs.append((sum(edges),max(edges)))
   additive[x][y]=min(c[0]for c in costs);bottle[x][y]=min(c[1]for c in costs)
 return additive,bottle

def raw_table(k):
 k=F(k);return[[F(0),k,8*k/3],[k,F(0),k],[8*k/3,k,F(0)]]
def table_sup(a,b):return max((abs(x-y)for r,s in zip(a,b)for x,y in zip(r,s)),default=F(0))

def rebuild_case(k):
 d=2**k;h=d*k;mapping=[];catalogue=[];all_ops=[];lookups=[]
 p=identity(d);pg=gram([p]);need(pg==identity(d),'identity P complete')
 for a in range(k):
  ops=[];labels=[]
  for b in (0,1):
   for x in range(d):
    # Directly reconstruct prepareOp(M,id,(b,x)) from the projector row.
    op=zero(2,d)
    if value_bits(x,k)[a]==b:op[b][x]=ONE
    labels.append({'label':[b,x],'entries':entries(op)});ops.append(op)
  completeness=gram(ops);need(completeness==identity(d),'literal lookup Kraus completeness')
  effect=gram(ops,true_only=True)
  expected_diagonal=[g(value_bits(x,k)[a])for x in range(d)]
  need(all(effect[x][y]==(expected_diagonal[x]if x==y else ZERO)for x in range(d)for y in range(d)),'actual pullback effect')
  answers=[{'input':[i,j],'output':matrix(unit_response(ops,i,j))}for i in range(d)for j in range(d)]
  phase=unit_response(ops,0,1);need(phase==zero(2),'measurePrepare dephases offdiagonal')
  lookups.append({'address':a,'kraus_labels':labels,'gram_sum':matrix(completeness),'pullback_true_effect':matrix(effect),
    'matrix_unit_responses':answers,'phase_i_E01_return':matrix(phase)})
  all_ops.append(ops)
 for w in range(d):
  for a in range(k):
   x=transported(w,a,k);mapping.append(x*k+a);diary=value_bits(w,k)[0]
   reached=unit_response([p],x,x);need(reached==basis_unit(d,x,x),'actual identity reached state')
   answer=unit_response(all_ops[a],x,x)
   need(answer==basis_unit(2,diary,diary),'original diary from actual source/lookup')
   catalogue.append({'input_index':w*k+a,'input_word':w,'input_address':a,'physical_output_index':x*k+a,
     'public_word':x,'public_address':a,'original_diary':diary,'actual_stage_basis_indices':[x,x,diary],
     'answer_density':matrix(answer)})
 need(sorted(mapping)==list(range(h)),'actual source permutation is bijective')
 need([mapping[mapping[x]]for x in range(h)]==list(range(h)),'actual source inverse columns')
 classes=[];formation_count=k*2**(k-1)
 for diary in (0,1):
  diagonal=[F(0)]*h
  for row in catalogue:
   if row['original_diary']==diary:diagonal[row['physical_output_index']]+=F(1,formation_count)
  need(sum(diagonal)==1,'formation-averaged class normalization');classes.append([str(x)for x in diagonal])
 reached=[unit_response([p],x,x)for x in range(d)]
 gram_states=[[trace_pair(x,y)for y in reached]for x in reached]
 columns=[]
 for rho in reached:
  j=next(j for j in range(d)if any(rho[i][j]!=ZERO for i in range(d)))
  columns.append([rho[i][j]for i in range(d)])
 column_matrix=[list(row)for row in zip(*columns)]
 column_rank=rank([[v[0]for v in row]for row in column_matrix]);need(column_rank==d,'actual orthogonal representative rank')
 pairs=[]
 for x in range(d):
  for y in range(x+1,d):
   a=min(i for i in range(k)if value_bits(x,k)[i]!=value_bits(y,k)[i])
   effect=gram(all_ops[a],true_only=True);probs=[trace_pair(effect,reached[z])for z in(x,y)]
   need({v[0]for v in probs}=={F(0),F(1)}and all(v[1]==0 for v in probs),'actual fixed-effect pair separation')
   need(trace_pair(reached[x],reached[y])==ZERO,'actual state product zero for orthogonal basis projectors')
   pairs.append({'words':[x,y],'distinguishing_address':a,'probabilities':[str(v[0])for v in probs],
                 'actual_density_product_zero':True})
 raw=raw_table(k);additive,bottle=simple_minima(raw)
 quantum_bill=next(q for q in range(k+1)if d<=2**q);need(quantum_bill==k,'derived common-carrier bill')
 phase=zero(d);phase[0][1]=g(0,1)
 record_ops=[]
 for x in range(d):
  op=zero(1,d);op[0][x]=ONE;record_ops.append(op)
 need(gram(record_ops)==identity(d),'actual retained-record instrument complete')
 record_returns=[];record_lookups=[]
 for x in range(d):
  law=[unit_response([op],x,x)[0][0]for op in record_ops]
  need(all(prob[1]==0 and prob[0]>=0 for prob in law)and sum(prob[0]for prob in law)==1,'actual measurement outcome law')
  saved=next(record for record,prob in enumerate(law)if prob==ONE)
  record_returns.append({'input_word':x,'record_probability_law':[str(prob[0])for prob in law],
    'actual_retained_record_basis':saved,'post_quantum_density':matrix([[g(sum(prob[0]for prob in law))]])})
  for a in range(k):
   returned=value_bits(saved,k)[a]
   need(returned==value_bits(x,k)[a],'actual saved-record-only handler')
   record_lookups.append([x,a,returned])
 return {'K':k,'data_dimension':d,'address_dimension':k,'history_dimension':h,
  'binary_address_qubits':next((r for r in range(k+1)if 2**r==k),None),
  'source':{'basis_chart':'history_index=word*K+address; word bit a has weight 2^a',
   'permutation_columns':mapping,'column_phases':['1']*h,'inverse_product_columns':[mapping[mapping[i]]for i in range(h)],
   'gram_diagonal':['1']*h,'gram_offdiagonal_support':[],'catalogue':catalogue,
   'formation_averaged_diagonals':classes,'formation_labels_per_diary':formation_count},
  'processor':{'operators':[matrix(p)],'gram_sum':matrix(pg),'matrix_unit_identity_count':d*d,'phase_i_E01_return':matrix(phase)},
  'lookup_channels':lookups,
  'memory':{'basis_density_ranks':[rank([[v[0]for v in row]for row in rho])for rho in reached],
   'trace_pairing_gram':matrix(gram_states),'representative_column_matrix':matrix(column_matrix),
   'representative_column_rank':column_rank,'word_count':d,'common_hilbert_dimension':d,'max_individual_rank':1,
   'pair_separations':pairs,'budget_checks':[{'q':q,'capacity_upper_holds':d<=2**q,'derived_K_le_q':k<=q}for q in range(k+2)]},
  'phase_sweep':{'actual_stages':[{'phase':name,'index':i,'carrier_dimension':dimension}for i,(name,dimension)in enumerate([('input',d),('retained',d),('answer',2)])],
   'actual_phase_walk':[0,1,2],'successor_walk':[1,2],'raw':rational(raw),'additive':rational(additive),'bottleneck':rational(bottle),
   'actual_interval_edge_costs':[str(raw[0][1]),str(raw[1][2])],'actual_interval_retained_dimensions':[d,d],
   'qubit_equivalent_interval_lower_bills':[quantum_bill,quantum_bill],
   'walk_cost_sum':str(raw[0][1]+raw[1][2]),'walk_cost_bottleneck':str(max(raw[0][1],raw[1][2])),
   'unused_direct_edge_is_hardware_cost':False,'additive_double_charge_is_peak_bound':False},
  'free_history_control':{'measurement_kraus':[{'record':x,'operator':matrix(op)}for x,op in enumerate(record_ops)],
   'measurement_returns':record_returns,
   'measurement_scope':'computational data-only instrument; later Fin K address is a separate supplied input',
   'whole_source_record_claim':False,'clear_after_answer_twin_claim':False,
   'post_quantum_memory_dimension':1,'retained_classical_record_dimension':d,'charged_cq_dimension':d,'fresh_quantum_ancillas':0,
   'all_record_lookup_outputs':record_lookups,
   'closed_H_if_record_omitted':False,'fixed_Unit_effect_can_represent_record_lookup':False,
   'data_parallel_Z_rounds':1},
  'rank_one_control':{'all_states_rank_one':True,'wrong_per_state_dimension_bill':1,'required_common_dimension':d,
                      'per_state_rank_can_replace_common_dimension':False}}

def rebuild_controls():
 states=[]
 for word in range(4):
  bit=value_bits(word,2);v=[F(0)]*4
  for t in (0,1):v[2*(t^bit[0])+t]=F((-1)**(bit[1]*t))
  states.append([[g(x*y/2)for y in v]for x in v])
 alice=[[[sum((rho[2*i+r][2*j+r][0]for r in range(2)),F(0))for j in range(2)]for i in range(2)]for rho in states]
 partner=[[[sum((rho[2*r+i][2*r+j][0]for r in range(2)),F(0))for j in range(2)]for i in range(2)]for rho in states]
 gram_states=[[trace_pair(r,s)for s in states]for r in states];need(gram_states==identity(4),'actual densecoding Bell orthogonality')
 effects=[]
 for a in range(2):
  e=zero(4)
  for word,rho in enumerate(states):
   if value_bits(word,2)[a]:e=add(e,rho)
  effects.append(e)
 total=zero(4)
 for rho in states:total=add(total,rho)
 need(total==identity(4),'actual complete Bell readout')
 reset=[]
 for x in range(4):op=zero(1,4);op[0][x]=ONE;reset.append(op)
 need(gram(reset)==identity(4),'constant preprocessor TP')
 fair_raw=[[[ONE],[ZERO]],[[ZERO],[ONE]]]
 need(scale(gram(fair_raw),F(1,2))==identity(1),'actual fair output CPTP normalization')
 mapping=[transported(w,a,2)*2+a for w in range(4)for a in range(2)]
 signs=[(-1)**((mapping[c]//2)%2)for c in range(8)]
 matches=[]
 for bias in (0,1):
  for mask in range(8):
   pauli=[(-1)**(bias+sum(x*y for x,y in zip(value_bits(mask,3),value_bits(c,3))))for c in range(8)]
   if pauli==signs:matches.append([bias,mask])
 need(not matches,'actual source K2 non-Clifford Pauli witness')
 real_complex=lambda a:[[g(x)for x in row]for row in a]
 return {'zero_data_memory':{'data_bits':0,'word_dimension':1,'address_count':0,'lookup_correctness_vacuous':True,'controlled_diary_source_defined':False},
  'Fin1_marker':{'K':1,'address_values':[0],'actual_phase_walk':[0,1,2],'retained_dimension':2,'output_before_marker_claim':False,
    'mandatory_post_data_continuation':True},
  'approximate_half':{'constant_memory_density':matrix([[ONE]]),'fair_POVM':[matrix([[g(F(1,2))]])]*2,
   'constant_preprocessor_K2_kraus':[matrix(op)for op in reset],'fair_output_raw_kraus':[matrix(op)for op in fair_raw],
   'fair_output_normalization_squared':'1/2','response_by_bit':['1/2','1/2'],'absolute_error_by_bit':['1/2','1/2'],
   'charged_memory_dimension':1,'exact_correctness':False},
  'densecoding_charge':{'Bell_encoded_densities':[matrix(rho)for rho in states],
   'Alice_marginals':[matrix(real_complex(rho))for rho in alice],'partner_marginals':[matrix(real_complex(rho))for rho in partner],
   'Bell_trace_pairing_gram':matrix(gram_states),'Bell_readout_POVM_sum':matrix(total),
   'addressed_bit_effects':[matrix(e)for e in effects],
   'addressed_bit_probabilities':[[str(trace_pair(e,rho)[0])for e in effects]for rho in states],
   'Alice_dimension':2,'future_partner_dimension':2,'correct_charged_joint_dimension':4,'words':4,
   'same_Alice_marginal_split_words':[0,1],'split_address':0,'desired_outputs':[0,1],
   'H_Alice_alone_satisfies_closed_future_interface':False,'partner_is_independent_fresh_input':False},
  'non_Clifford_K2':{'conjugated_Z_data0_diagonal_signs':signs,'matching_diagonal_Paulis':matches,
   'three_binary_qubits':True,'current_Clifford_LegalSchedule_compilation_claim':False}}

def rebuild_stability():
 checks=[]
 for k in range(5):
  raw=raw_table(k);a,b=simple_minima(raw)
  for changes in product((F(-1,2),F(0),F(1,2)),repeat=3):
   e=[row[:]for row in raw]
   for (i,j),offset in zip(((0,1),(1,2),(0,2)),changes):e[i][j]+=offset;e[j][i]+=offset
   if any(x<0 for row in e for x in row):continue
   aa,bb=simple_minima(e);input_sup=table_sup(raw,e);add_sup=table_sup(a,aa);b_sup=table_sup(b,bb)
   need(input_sup<=F(1,2)and add_sup<=1 and b_sup<=F(1,2),'exact finite same-carrier stability')
   checks.append({'scale':str(k),'edge_changes':[str(x)for x in changes],'perturbed':rational(e),
    'perturbed_additive':rational(aa),'perturbed_bottleneck':rational(bb),'input_sup':str(input_sup),
    'additive_sup':str(add_sup),'bottleneck_sup':str(b_sup),'kappa':'1/2','additive_bound':'1','bottleneck_bound':'1/2'})
 return checks

def rebuild():
 examples=[]
 for n in range(2,6):
  line=[[F(abs(i-j))for j in range(n)]for i in range(n)]
  cut=[[max(F(0),x-1)for x in row]for row in line]
  la,lb=simple_minima(line);ca,cb=simple_minima(cut)
  need(table_sup(la,ca)==n-1 and table_sup(lb,cb)==1,'finite sharpness returns')
  examples.append({'n':n,'line':rational(line),'cut':rational(cut),'line_additive':rational(la),'cut_additive':rational(ca),
   'line_bottleneck':rational(lb),'cut_bottleneck':rational(cb),'input_sup':str(table_sup(line,cut)),
   'additive_sup':str(table_sup(la,ca)),'bottleneck_sup':str(table_sup(lb,cb))})
 proof_names=['P49_ADDRESS_SOURCE.lean','P49_ADDRESS_WITNESS.lean','P49_MEMORY_POSITIVE.lean',
  'P49_MEMORY_RANK.lean','P49_MEMORY_BOUND.lean','P49_MEMORY_SHARP.lean','P49_SPT6.lean',
  'P49_SPT6_BRIDGES.lean','P49_DECODER_SWEEP.lean','P49_T8_RETURN.lean','P49_SOURCE_SELECTION.json']
 return {'schema':'p49-closed-address-memory-sweep-v1','producer_sha256':sha(PRODUCER),
  'proof_source_sha256':{'review/exploration/'+n:sha(ROOT/'review/exploration'/n)for n in proof_names},
  'cases':[rebuild_case(k)for k in range(1,5)],'controls':rebuild_controls(),'stability_checks':rebuild_stability(),
  'sharpness_examples':examples,
  'scope':{'declared_decoder_class':'one complete address-blind P:Data->H; complete D_a:H->Bool; every future-readable mode charged in H',
   'source_general_FinK_address':True,'binary_address_only_power_of_two':True,'native_Clifford_schedule_claim':False,
   'source_non_Clifford_witness_K2':True,'at_cut_capacity_sharpness':True,'full_hardware_peak_optimality':False,
   'coherent_diary_recovery_claim':False,'original_full_T8_complete':False,'approximate_memory_bound_claim':False,
   'physical_geometric_foliation':False,'finite_audit_is_general_proof':False,'hidden_records_free':False,
   'full_goal_complete':False,'finite_T8_sweep_scope_only':True,
   'one_pass_syntax_embedding_claim':False,'gate_time_or_description_cost_optimality':False}}

_EXPECTED=None

def audit(payload):
 # Construct once per process from independent fixed definitions, never from
 # the producer or the submitted payload. Deep comparison closes every record.
 global _EXPECTED
 if _EXPECTED is None:_EXPECTED=rebuild()
 exact_equal(payload,_EXPECTED)
 return {'K_values':[1,2,3,4],'source_operator_columns':98,'original_history_returns':98,
  'literal_lookup_Kraus_labels_including_zero':196,'actual_saved_record_returns':30,'processor_matrix_unit_returns':340,'lookup_matrix_unit_returns':1252,
  'all_word_pair_separations':155,'same_carrier_stability_checks':116,'sharpness_examples':4,'densecoding_Bell_states':4}


def mutation_checks(payload):
 result=[]
 def test(name,mutate):
  bad=deepcopy(payload);mutate(bad)
  try:audit(bad)
  except AuditFailure as error:result.append({'name':name,'rejected':True,'reason':str(error)})
  else:raise AuditFailure('Mutation accepted: '+name)
 test('source_column_phase_lost_despite_same_basis_densities',lambda p:p['cases'][1]['source']['column_phases'].__setitem__(0,'-1'))
 test('wrong_source_permutation_column',lambda p:p['cases'][1]['source']['permutation_columns'].__setitem__(0,1))
 test('relabel_original_diary_target',lambda p:p['cases'][1]['source']['catalogue'][0].__setitem__('original_diary',1))
 test('false_formation_average_normalization',lambda p:p['cases'][2]['source']['formation_averaged_diagonals'][0].__setitem__(0,'1'))
 test('processor_is_not_the_literal_identity',lambda p:p['cases'][1]['processor']['operators'][0][0].__setitem__(1,['1','0']))
 test('drop_nonzero_lookup_Kraus_operator',lambda p:p['cases'][1]['lookup_channels'][0]['kraus_labels'].__delitem__(0))
 test('add_wrong_lookup_Kraus_column',lambda p:p['cases'][1]['lookup_channels'][0]['kraus_labels'][0]['entries'].append([0,1,'1','0']))
 test('lie_about_complete_lookup_Gram',lambda p:p['cases'][1]['lookup_channels'][0]['gram_sum'][0].__setitem__(0,['0','0']))
 test('invent_offdiagonal_quantum_output',lambda p:p['cases'][1]['lookup_channels'][0]['matrix_unit_responses'][1]['output'][0].__setitem__(1,['1','0']))
 test('invent_complex_phase_return_through_classical_lookup',lambda p:p['cases'][1]['lookup_channels'][0]['phase_i_E01_return'][0].__setitem__(0,['0','1']))
 test('shift_actual_pulled_back_effect',lambda p:p['cases'][1]['lookup_channels'][0]['pullback_true_effect'][0].__setitem__(0,['1/2','0']))
 test('wrong_pair_distinguishing_address',lambda p:p['cases'][1]['memory']['pair_separations'][0].__setitem__('distinguishing_address',1))
 test('replace_common_carrier_dimension_by_pure_state_rank',lambda p:p['cases'][3]['memory'].__setitem__('common_hilbert_dimension',1))
 test('rank_one_states_make_bound_vacuous',lambda p:p['cases'][3]['rank_one_control'].__setitem__('per_state_rank_can_replace_common_dimension',True))
 test('ignore_retained_classical_record_bill',lambda p:p['cases'][1]['free_history_control'].__setitem__('charged_cq_dimension',1))
 test('call_free_history_extra_argument_a_closed_Unit_effect',lambda p:p['cases'][1]['free_history_control'].__setitem__('fixed_Unit_effect_can_represent_record_lookup',True))
 test('false_actual_saved_record_law',lambda p:p['cases'][1]['free_history_control']['measurement_returns'][0]['record_probability_law'].__setitem__(0,'0'))
 test('false_saved_record_even_when_direct_input_lookup_unchanged',lambda p:p['cases'][1]['free_history_control']['measurement_returns'][0].__setitem__('actual_retained_record_basis',1))
 test('wrong_record_only_handler_output',lambda p:p['cases'][1]['free_history_control']['all_record_lookup_outputs'][0].__setitem__(2,1))
 test('data_only_record_mislabeled_as_whole_source_history',lambda p:p['cases'][2]['free_history_control'].__setitem__('whole_source_record_claim',True))
 test('omit_densecoding_future_partner_from_carrier',lambda p:p['controls']['densecoding_charge'].__setitem__('correct_charged_joint_dimension',2))
 test('assume_entangled_future_partner_independent_fresh',lambda p:p['controls']['densecoding_charge'].__setitem__('partner_is_independent_fresh_input',True))
 test('false_information_in_Alice_marginal',lambda p:p['controls']['densecoding_charge']['Alice_marginals'][0][0].__setitem__(0,['1','0']))
 test('Fin1_early_output_before_required_marker',lambda p:p['controls']['Fin1_marker'].__setitem__('output_before_marker_claim',True))
 test('Fin1_skip_mandatory_retained_phase',lambda p:p['cases'][0]['phase_sweep'].__setitem__('actual_phase_walk',[0,2]))
 test('half_error_called_exact_recovery',lambda p:p['controls']['approximate_half'].__setitem__('exact_correctness',True))
 test('half_error_bound_erased',lambda p:p['controls']['approximate_half'].__setitem__('absolute_error_by_bit',['0','0']))
 test('empty_address_control_manufactures_diary_source',lambda p:p['controls']['zero_data_memory'].__setitem__('controlled_diary_source_defined',True))
 test('double_charge_additive_cost_as_peak_memory',lambda p:p['cases'][1]['phase_sweep'].__setitem__('additive_double_charge_is_peak_bound',True))
 test('unused_direct_edge_is_hardware_cost',lambda p:p['cases'][1]['phase_sweep'].__setitem__('unused_direct_edge_is_hardware_cost',True))
 test('wrong_scaled_sweep_completion',lambda p:p['cases'][2]['phase_sweep']['bottleneck'][0].__setitem__(2,'6'))
 test('underreport_actual_stability_discrepancy',lambda p:p['stability_checks'][-1].__setitem__('input_sup','0'))
 test('wrong_additive_sharpness_constant',lambda p:p['sharpness_examples'][-1].__setitem__('additive_sup','3'))
 test('Fin3_address_silently_binary_encoded',lambda p:p['cases'][2].__setitem__('binary_address_qubits',2))
 test('claim_current_native_Clifford_compilation',lambda p:p['scope'].__setitem__('native_Clifford_schedule_claim',True))
 test('claim_full_hardware_peak_optimality',lambda p:p['scope'].__setitem__('full_hardware_peak_optimality',True))
 test('claim_general_proof_from_small_examples',lambda p:p['scope'].__setitem__('finite_audit_is_general_proof',True))
 test('claim_full_original_T8',lambda p:p['scope'].__setitem__('original_full_T8_complete',True))
 test('extra_top_level_physical_claim',lambda p:p.__setitem__('physical_BH_verified',True))
 test('extra_case_source_oracle',lambda p:p['cases'][0].__setitem__('quantum_description_oracle',True))
 test('extra_Kraus_science_claim',lambda p:p['cases'][0]['lookup_channels'][0]['kraus_labels'][0].__setitem__('coherent_recovery',True))
 test('extra_nested_densecoding_claim',lambda p:p['controls']['densecoding_charge'].__setitem__('gravity_derived',True))
 test('extra_matrix_unit_claim',lambda p:p['cases'][0]['lookup_channels'][0]['matrix_unit_responses'][0].__setitem__('all_N_proved',True))
 test('integer_replaced_by_Boolean',lambda p:p['cases'][0].__setitem__('K',True))
 test('rational_replaced_by_float',lambda p:p['controls']['approximate_half']['fair_POVM'][0][0][0].__setitem__(0,0.5))
 test('false_proof_source_binding',lambda p:p['proof_source_sha256'].__setitem__('review/exploration/P49_ADDRESS_SOURCE.lean','0'*64))
 return result


def unique_record(pairs):
 d={}
 for k,v in pairs:need(k not in d,'duplicate JSON record key');d[k]=v
 return d

