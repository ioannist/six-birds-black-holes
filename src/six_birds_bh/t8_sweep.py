#!/usr/bin/env python3
"""Exact P49 finite closed-address/source/memory/sweep producer.

Sympy is producer arithmetic only. The separate AUDIT uses stdlib rational
and Gaussian arithmetic and never imports this module. No tiny enumeration
is presented as the general Lean theorem or as a native Clifford compiler.
"""
from pathlib import Path
from itertools import product
import hashlib,json
import sympy as S

ROOT=Path(__file__).resolve().parents[2]
Q=S.Rational
I=S.I

def mat(m):
 return [[[str(S.re(S.expand_complex(x))),str(S.im(S.expand_complex(x)))] for x in m.row(i)] for i in range(m.rows)]
def rats(m):return [[str(x) for x in row] for row in m]
def eye(d):return S.SparseMatrix(S.eye(d))
def unit(d,i,j):return S.SparseMatrix(d,d,{(i,j):1})
def bits(w,k):return [(w>>a)&1 for a in range(k)]
def swap(w,a):
 return w if ((w^(w>>a))&1)==0 else w^(1<<a)^1

def sparse(m):
 return [[i,j,str(S.re(v)),str(S.im(v))] for (i,j),v in sorted(m.todok().items()) if v]
def channel(ops,p):
 out=S.zeros(ops[0].rows)
 for a in ops:out+=a*p*a.conjugate().T
 return out

def compile_lookup(k,a):
 d=1<<k
 # Literal measurePrepareFamily labels (b,x), including the zero operators.
 labels=[];operators=[]
 for b,x in product(range(2),range(d)):
  op=S.SparseMatrix(2,d,{(b,x):1} if ((x>>a)&1)==b else {})
  labels.append({'label':[b,x],'entries':sparse(op)});operators.append(op)
 return labels,operators

def closure(raw):
 additive=[r[:] for r in raw];bottle=[r[:] for r in raw]
 for m in range(len(raw)):
  for i in range(len(raw)):
   for j in range(len(raw)):
    additive[i][j]=min(additive[i][j],additive[i][m]+additive[m][j])
    bottle[i][j]=min(bottle[i][j],max(bottle[i][m],bottle[m][j]))
 return additive,bottle

def table(k):return [[Q(0),Q(k),Q(8*k,3)],[Q(k),Q(0),Q(k)],[Q(8*k,3),Q(k),Q(0)]]
def sup(a,b):return max((abs(x-y) for r,s in zip(a,b) for x,y in zip(r,s)),default=Q(0))

def build_case(k):
 d=1<<k;h=d*k
 permutation=[swap(w,a)*k+a for w,a in product(range(d),range(k))]
 u=S.SparseMatrix(h,h,{(permutation[c],c):1 for c in range(h)})
 source_gram=u.conjugate().T*u
 assert source_gram==eye(h) and u*u==eye(h)
 processor=eye(d);pg=processor.conjugate().T*processor
 lookups=[];ops_by_a=[]
 for a in range(k):
  labels,ops=compile_lookup(k,a);ops_by_a.append(ops)
  gram=sum((op.conjugate().T*op for op in ops),S.zeros(d));assert gram==eye(d)
  effect=sum((op.conjugate().T*unit(2,1,1)*op for op in ops),S.zeros(d))
  responses=[]
  for i,j in product(range(d),repeat=2):
   # The only nonzero Kraus columns can coincide only when i=j.
   out=sum((op[:,i]*op[:,j].conjugate().T for op in ops if op[:,i]!=S.zeros(2,1) and op[:,j]!=S.zeros(2,1)),S.zeros(2))
   responses.append({'input':[i,j],'output':mat(out)})
  lookups.append({'address':a,'kraus_labels':labels,'gram_sum':mat(gram),'pullback_true_effect':mat(effect),
                  'matrix_unit_responses':responses,'phase_i_E01_return':mat(channel(ops,I*unit(d,0,1)))})
 catalogue=[]
 for w,a in product(range(d),range(k)):
  x=swap(w,a);diary=w&1
  result=channel(ops_by_a[a],processor*unit(d,x,x)*processor.conjugate().T)
  assert result==unit(2,diary,diary)
  catalogue.append({'input_index':w*k+a,'input_word':w,'input_address':a,'physical_output_index':x*k+a,
                    'public_word':x,'public_address':a,'original_diary':diary,
                    'actual_stage_basis_indices':[x,x,diary],'answer_density':mat(result)})
 classes=[]
 for b in range(2):
  diag=[Q(int(((index//k)>>(index%k))&1==b),k*(1<<(k-1))) for index in range(h)]
  assert sum(diag)==1
  classes.append([str(v) for v in diag])
 states=[unit(d,x,x) for x in range(d)]
 pair_gram=S.Matrix(d,d,lambda x,y:S.trace(states[x]*states[y]));assert pair_gram==eye(d)
 pairs=[]
 for x in range(d):
  for y in range(x+1,d):
   a=next(a for a in range(k) if ((x>>a)&1)!=((y>>a)&1))
   effect=sum((op.conjugate().T*unit(2,1,1)*op for op in ops_by_a[a]),S.zeros(d))
   probabilities=[S.trace(effect*states[z]) for z in (x,y)]
   assert states[x]*states[y]==S.zeros(d)
   pairs.append({'words':[x,y],'distinguishing_address':a,'probabilities':[str(p) for p in probabilities],
                 'actual_density_product_zero':True})
 raw=table(k);add,bottle=closure(raw)
 cuts=[{'phase':name,'index':i,'carrier_dimension':v} for i,(name,v) in enumerate([('input',d),('retained',d),('answer',2)])]
 rank=processor.rank()
 record_ops=[S.SparseMatrix(1,d,{(0,x):1}) for x in range(d)]
 measurement=[{'record':x,'operator':mat(op)} for x,op in enumerate(record_ops)]
 record_returns=[];record_lookups=[]
 for x in range(d):
  law=[S.trace(op*unit(d,x,x)*op.conjugate().T) for op in record_ops]
  assert sum(law)==1
  saved=next(record for record,prob in enumerate(law) if prob==1)
  record_returns.append({'input_word':x,'record_probability_law':[str(prob) for prob in law],
    'actual_retained_record_basis':saved,'post_quantum_density':mat(S.Matrix([[sum(law)]]))})
  for a in range(k):
   returned=(saved>>a)&1
   assert returned==((x>>a)&1)
   record_lookups.append([x,a,returned])
 return {'K':k,'data_dimension':d,'address_dimension':k,'history_dimension':h,
  'binary_address_qubits':k.bit_length()-1 if k&(k-1)==0 else None,
  'source':{'basis_chart':'history_index=word*K+address; word bit a has weight 2^a',
    'permutation_columns':permutation,'column_phases':['1']*h,'inverse_product_columns':[permutation[permutation[c]] for c in range(h)],
    'gram_diagonal':[str(source_gram[i,i]) for i in range(h)],
    'gram_offdiagonal_support':[[i,j] for (i,j),v in source_gram.todok().items() if i!=j and v],
    'catalogue':catalogue,'formation_averaged_diagonals':classes,'formation_labels_per_diary':k*(1<<(k-1))},
  'processor':{'operators':[mat(processor)],'gram_sum':mat(pg),'matrix_unit_identity_count':d*d,
    'phase_i_E01_return':mat(processor*(I*unit(d,0,1))*processor.conjugate().T)},
  'lookup_channels':lookups,
  'memory':{'basis_density_ranks':[rho.rank() for rho in states],'trace_pairing_gram':mat(pair_gram),
    'representative_column_matrix':mat(processor),'representative_column_rank':rank,'word_count':d,
    'common_hilbert_dimension':d,'max_individual_rank':1,'pair_separations':pairs,
    'budget_checks':[{'q':q,'capacity_upper_holds':d<=2**q,'derived_K_le_q':k<=q} for q in range(k+2)]},
  'phase_sweep':{'actual_stages':cuts,'actual_phase_walk':[0,1,2],'successor_walk':[1,2],
    'raw':rats(raw),'additive':rats(add),'bottleneck':rats(bottle),
    'actual_interval_edge_costs':[str(raw[0][1]),str(raw[1][2])],
    'actual_interval_retained_dimensions':[d,d],'qubit_equivalent_interval_lower_bills':[k,k],
    'walk_cost_sum':str(raw[0][1]+raw[1][2]),'walk_cost_bottleneck':str(max(raw[0][1],raw[1][2])),
    'unused_direct_edge_is_hardware_cost':False,'additive_double_charge_is_peak_bound':False},
  'free_history_control':{'measurement_kraus':measurement,'measurement_returns':record_returns,
    'measurement_scope':'computational data-only instrument; later Fin K address is a separate supplied input',
    'whole_source_record_claim':False,'clear_after_answer_twin_claim':False,'post_quantum_memory_dimension':1,
    'retained_classical_record_dimension':d,'charged_cq_dimension':d,'fresh_quantum_ancillas':0,
    'all_record_lookup_outputs':record_lookups,
    'closed_H_if_record_omitted':False,'fixed_Unit_effect_can_represent_record_lookup':False,
    'data_parallel_Z_rounds':1},
  'rank_one_control':{'all_states_rank_one':True,'wrong_per_state_dimension_bill':1,
    'required_common_dimension':d,'per_state_rank_can_replace_common_dimension':False}}

def controls():
 bell=S.Matrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
 X=S.Matrix([[0,1],[1,0]]);Z=S.diag(1,-1)
 rhos=[]
 for word in range(4):
  op=S.kronecker_product(X**(word&1)*Z**((word>>1)&1),S.eye(2));rhos.append(op*bell*op.conjugate().T)
 alice=[S.Matrix(2,2,lambda i,j:sum(rho[2*i+r,2*j+r] for r in range(2))) for rho in rhos]
 bob=[S.Matrix(2,2,lambda i,j:sum(rho[2*r+i,2*r+j] for r in range(2))) for rho in rhos]
 gram=S.Matrix(4,4,lambda x,y:S.trace(rhos[x]*rhos[y]));assert gram==S.eye(4)
 effects=[sum((rho for word,rho in enumerate(rhos) if (word>>a)&1),S.zeros(4)) for a in range(2)]
 fair=[S.Matrix([[Q(1,2)]])]*2
 n2permutation=[swap(w,a)*2+a for w,a in product(range(4),range(2))]
 signs=[(-1)**((n2permutation[c]//2)&1) for c in range(8)]
 paulimatches=[]
 for bias,mask in product(range(2),range(8)):
  if signs==[(-1)**(bias+sum(((mask>>i)&1)*((c>>i)&1) for i in range(3))) for c in range(8)]:paulimatches.append([bias,mask])
 assert not paulimatches
 return {'zero_data_memory':{'data_bits':0,'word_dimension':1,'address_count':0,'lookup_correctness_vacuous':True,
    'controlled_diary_source_defined':False},
  'Fin1_marker':{'K':1,'address_values':[0],'actual_phase_walk':[0,1,2],'retained_dimension':2,
    'output_before_marker_claim':False,'mandatory_post_data_continuation':True},
  'approximate_half':{'constant_memory_density':mat(S.Matrix([[1]])),'fair_POVM':[mat(x) for x in fair],
    'constant_preprocessor_K2_kraus':[mat(S.SparseMatrix(1,4,{(0,x):1})) for x in range(4)],
    'fair_output_raw_kraus':[mat(S.Matrix([[1],[0]])),mat(S.Matrix([[0],[1]]))],
    'fair_output_normalization_squared':'1/2','response_by_bit':['1/2','1/2'],
    'absolute_error_by_bit':['1/2','1/2'],'charged_memory_dimension':1,'exact_correctness':False},
  'densecoding_charge':{'Bell_encoded_densities':[mat(rho) for rho in rhos],
    'Alice_marginals':[mat(rho) for rho in alice],'partner_marginals':[mat(rho) for rho in bob],
    'Bell_trace_pairing_gram':mat(gram),'Bell_readout_POVM_sum':mat(sum(rhos,S.zeros(4))),
    'addressed_bit_effects':[mat(e) for e in effects],
    'addressed_bit_probabilities':[[str(S.trace(e*rho)) for e in effects] for rho in rhos],
    'Alice_dimension':2,'future_partner_dimension':2,'correct_charged_joint_dimension':4,
    'words':4,'same_Alice_marginal_split_words':[0,1],'split_address':0,'desired_outputs':[0,1],
    'H_Alice_alone_satisfies_closed_future_interface':False,'partner_is_independent_fresh_input':False},
  'non_Clifford_K2':{'conjugated_Z_data0_diagonal_signs':signs,'matching_diagonal_Paulis':paulimatches,
    'three_binary_qubits':True,'current_Clifford_LegalSchedule_compilation_claim':False}}

def stability():
 result=[]
 for k in (0,1,2,3,4):
  raw=table(k);a,b=closure(raw)
  for changes in product((Q(-1,2),Q(0),Q(1,2)),repeat=3):
   other=[r[:] for r in raw]
   for (i,j),change in zip(((0,1),(1,2),(0,2)),changes):other[i][j]+=change;other[j][i]+=change
   if min(x for row in other for x in row)<0:continue
   aa,bb=closure(other);error=sup(raw,other);add_error=sup(a,aa);b_error=sup(b,bb)
   assert error<=Q(1,2) and add_error<=1 and b_error<=Q(1,2)
   result.append({'scale':str(k),'edge_changes':[str(x) for x in changes],'perturbed':rats(other),
      'perturbed_additive':rats(aa),'perturbed_bottleneck':rats(bb),'input_sup':str(error),
      'additive_sup':str(add_error),'bottleneck_sup':str(b_error),'kappa':'1/2','additive_bound':'1','bottleneck_bound':'1/2'})
 return result

def produce():
 examples=[]
 for n in (2,3,4,5):
  line=[[Q(abs(i-j)) for j in range(n)] for i in range(n)]
  cut=[[max(x-1,Q(0)) for x in row] for row in line]
  la,lb=closure(line);ca,cb=closure(cut)
  examples.append({'n':n,'line':rats(line),'cut':rats(cut),'line_additive':rats(la),'cut_additive':rats(ca),
   'line_bottleneck':rats(lb),'cut_bottleneck':rats(cb),'input_sup':str(sup(line,cut)),
   'additive_sup':str(sup(la,ca)),'bottleneck_sup':str(sup(lb,cb))})
 proof_names=['P49_ADDRESS_SOURCE.lean','P49_ADDRESS_WITNESS.lean','P49_MEMORY_POSITIVE.lean',
 'P49_MEMORY_RANK.lean','P49_MEMORY_BOUND.lean','P49_MEMORY_SHARP.lean','P49_SPT6.lean',
 'P49_SPT6_BRIDGES.lean','P49_DECODER_SWEEP.lean','P49_T8_RETURN.lean','P49_SOURCE_SELECTION.json']
 return {'schema':'p49-closed-address-memory-sweep-v1','producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'proof_source_sha256':{'review/exploration/'+name:hashlib.sha256((ROOT/'review/exploration'/name).read_bytes()).hexdigest() for name in proof_names},
  'cases':[build_case(k) for k in (1,2,3,4)],'controls':controls(),'stability_checks':stability(),'sharpness_examples':examples,
  'scope':{'declared_decoder_class':'one complete address-blind P:Data->H; complete D_a:H->Bool; every future-readable mode charged in H',
    'source_general_FinK_address':True,'binary_address_only_power_of_two':True,'native_Clifford_schedule_claim':False,
    'source_non_Clifford_witness_K2':True,'at_cut_capacity_sharpness':True,'full_hardware_peak_optimality':False,
    'coherent_diary_recovery_claim':False,'original_full_T8_complete':False,'approximate_memory_bound_claim':False,
    'physical_geometric_foliation':False,'finite_audit_is_general_proof':False,'hidden_records_free':False,
    'full_goal_complete':False,'finite_T8_sweep_scope_only':True,
    'one_pass_syntax_embedding_claim':False,'gate_time_or_description_cost_optimality':False}}

