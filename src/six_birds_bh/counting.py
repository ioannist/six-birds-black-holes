#!/usr/bin/env python3
"""Exact actual inverse-encoder/source/decoder counting fixtures (SymPy producer).
The independent Fraction auditor owns numerical verification. Displayed coherent
fractions are finite diagnostics, not all-size complexity or Lean declarations.
"""
from pathlib import Path
from itertools import permutations,product
import hashlib,json
import sympy as S
ROOT=Path(__file__).resolve().parents[2]
Q=S.Rational

def mat(a):return [[[str(S.re(z)),str(S.im(z))] for z in a.row(i)] for i in range(a.rows)]
def bit0(x):return x<2
def bit1(x):return x%2==0
def physical(x):return 2*int(bit0(x))+int(bit1(x))
def inv(p):return tuple(p.index(x) for x in range(4))
def target(p):return tuple(bit0(p[x]) for x in range(4))
def basis(d,i):
 v=S.zeros(d,1);v[i]=1;return v*v.T

def unit(d,i,j):
 a=S.zeros(d);a[i,j]=1;return a

def source_unitary(p):
 u=S.zeros(4);pinv=inv(p)
 for x in range(4):u[physical(pinv[x]),physical(x)]=1
 return u

def source_isometry(u,f):return u[:,[f,2+f]]
def channel(ops,a):return sum((k*a*k.conjugate().T for k in ops),S.zeros(ops[0].rows))
def bell():
 a=S.zeros(4)
 for i,j in product((0,3),repeat=2):a[i,j]=Q(1,2)
 return a

def wire_ops(q):
 ops=[]
 for e in range(2):
  k=S.zeros(2,4)
  for x in range(4):
   b=[x//2,x%2]
   if b[1-q]==e:k[b[q],x]=1
  ops.append(k)
 return ops

def lift(ops):return [S.kronecker_product(S.eye(2),k) for k in ops]
def gram(ops):return sum((k.conjugate().T*k for k in ops),S.zeros(ops[0].cols))
def fid(rho):return S.trace(bell()*rho)

def build_case(p):
 u=source_unitary(p);ns=[source_isometry(u,f) for f in range(2)]
 refs=[S.kronecker_product(S.eye(2),n)*bell()*S.kronecker_product(S.eye(2),n.conjugate().T) for n in ns]
 avg=(refs[0]+refs[1])/2
 formations=[]
 for f,n in enumerate(ns):
  assert n.conjugate().T*n==S.eye(2)
  formations.append({'bit':bool(f),'isometry':mat(n),'gram':mat(n.conjugate().T*n),
   'reference_density':mat(refs[f]),'basis_outputs':[mat(n*basis(2,d)*n.T) for d in range(2)]})
 codes=[]
 for q in range(2):
  ops=wire_ops(q);outs=[channel(lift(ops),r) for r in refs];out=channel(lift(ops),avg)
  responses=[[channel(ops,n*unit(2,i,j)*n.T) for i,j in product(range(2),repeat=2)] for n in ns]
  all_id=all(responses[f][2*i+j]==unit(2,i,j) for f,i,j in product(range(2),repeat=3))
  values=[]
  for z in range(4):
   rho=channel(ops,u*basis(4,physical(z))*u.T)
   value=next(b for b in range(2) if rho==basis(2,b));values.append(value)
  basis_ok=all(values[z]==int(bit0(z)) for z in range(4));coherent=fid(out)==1
  assert coherent==all_id and (not coherent or basis_ok)
  codes.append({'wire':q,'kraus':[mat(k) for k in ops],'gram':mat(gram(ops)),
   'conditioned_outputs':[mat(o) for o in outs],'average_output':mat(out),
   'conditioned_fidelities':[str(fid(o)) for o in outs],'average_fidelity':str(fid(out)),
   'logical_matrix_unit_responses':[[mat(m) for m in row] for row in responses],
   'logical_i_E01_responses':[mat(channel(ops,n*(S.I*unit(2,0,1))*n.T)) for n in ns],
   'catalogue_output_bits':values,'basis_success':basis_ok,'coherent_success':coherent,
   'all_logical_operators_identity':all_id})
 return {'permutation':list(p),'inverse':list(inv(p)),'target':list(target(p)),
  'source_unitary':mat(u),'source_gram':mat(u.T*u),
  'source_columns':[{'input_catalogue':z,'output_catalogue':inv(p)[z],
    'original_diary':bit0(z),'formation':bit1(z)} for z in range(4)],
  'formation':formations,'averaged_reference_density':mat(avg),'wire_codes':codes}

def controls(cases):
 byperm={tuple(c['permutation']):c for c in cases};ts=sorted(set(target(p) for p in permutations(range(4))))
 idp=(0,1,2,3);leak=(1,0,2,3);parityp=(2,1,0,3)
 a=byperm[idp]['wire_codes'][0];b=byperm[leak]['wire_codes'][0]
 assert target(idp)==target(leak) and a['basis_success'] and b['basis_success']
 assert a['average_fidelity']=='1' and b['average_fidelity']=='1/2'
 # The source parity encoder and the literal decoder are the SAME CX(1->0)
 # permutation on physical wires; source inverse is also itself.
 u=source_unitary(parityp);expected=S.zeros(4)
 for x in range(4):expected[2*((x//2)^(x%2))+(x%2),x]=1
 assert u==expected and u*u==S.eye(4)
 ops=[k*u for k in wire_ops(0)]
 pc=byperm[parityp];ns=[source_isometry(u,f) for f in range(2)]
 refs=[S.kronecker_product(S.eye(2),n)*bell()*S.kronecker_product(S.eye(2),n.T) for n in ns]
 returns=[channel(lift(ops),r) for r in refs];av=(returns[0]+returns[1])/2
 assert all(r==bell() for r in returns)
 parity={'permutation':list(parityp),'target':list(target(parityp)),
  'decoder_matrix':mat(u),'source_inverse_matrix':mat(u),'inverse_product':mat(u*u),
  'compiled_kraus':[mat(k) for k in ops],'gram':mat(gram(ops)),
  'conditioned_reference_outputs':[mat(r) for r in returns],'average_output':mat(av),
  'average_fidelity':str(fid(av)),'zero_wire_basis_success':[c['basis_success'] for c in pc['wire_codes']],
  'zero_wire_literal_fidelities':[c['average_fidelity'] for c in pc['wire_codes']],
  'resources':{'ancillas':0,'gate_depth':1,'instruction_depth':1,'gates':1,'measurements':0,'T_count':0,'T_depth':0,'selected_wire':0},
  'basis_witness_is_used_as_coherent_converse':False,'all_label_inverse_compilation_claim':False}
 # Actual complete Z instrument, recorded outcomes, and free p-specific handler.
 zops=[basis(4,j) for j in range(4)];records=[]
 for p in permutations(range(4)):
  up=source_unitary(p);rows=[]
  for z in range(4):
   rho=up*basis(4,physical(z))*up.T
   probabilities=[S.trace(k*rho*k) for k in zops]
   saved=next(j for j,v in enumerate(probabilities) if v==1)
   x=next(x for x in range(4) if physical(x)==saved)
   out=target(p)[x];assert out==bit0(z)
   rows.append({'input_catalogue':z,'record_law':[str(v) for v in probabilities],
    'saved_physical_record':saved,'saved_catalogue_record':x,'handler_output':out})
  records.append({'permutation':list(p),'handler':[target(p)[next(x for x in range(4) if physical(x)==j)] for j in range(4)],'rows':rows})
 q=[x%2 for x in range(4)]
 admissible=[p for p in permutations(range(4)) if all(target(p)[x]==target(p)[y] for x,y in product(range(4),repeat=2) if q[x]==q[y])]
 ats=sorted(set(target(p) for p in admissible));assert len(admissible)==8 and len(ats)==2
 names=[p for p in permutations(range(4)) if target(p)==ts[0]][:3]+[next(p for p in permutations(range(4)) if target(p)==ts[1])]
 weights=[Q(1,6),Q(1,6),Q(1,6),Q(1,2)]
 # The ordinary charged Boolean grammar has exactly two cost-zero formulas:
 # input0 and input1. Their implementations process the SAME actual full-Z
 # record as the free-handler control, with the final readout bill retained.
 projections=[]
 for projection_wire in range(2):
  responses=[]
  for p in permutations(range(4)):
   u=source_unitary(p);outputs=[]
   for z in range(4):
    rho=u*basis(4,physical(z))*u.T
    probabilities=[S.trace(k*rho*k) for k in zops]
    record=next(j for j,v in enumerate(probabilities) if v==1)
    outputs.append(bool([record//2,record%2][projection_wire]))
   responses.append({'permutation':list(p),'original_diary_outputs':outputs,
    'correct':outputs==[bit0(z) for z in range(4)]})
  projections.append({'input_wire':projection_wire,'prefix':[],'postprocessor':['input',projection_wire],
   'target':[([bit0(x),bit1(x)])[projection_wire] for x in range(4)],
   'handler':[bool([j//2,j%2][projection_wire]) for j in range(4)],'source_responses':responses})
 budgeted={'grammar':'input|literal|neg|conj|disj',
  'primitive_costs':{'input':0,'literal':1,'neg':1,'conj':1,'disj':1},
  'ancillas':0,'gate_prefix_budget':0,'postprocessor_budget':0,
  'zero_budget_code_count':2,'actual_denotation_count':2,
  'gate_depth':0,'measurement_rounds':1,'instruction_depth':1,
  'quantum_source_instruction_depth':0,'paid_readout_delta':1,'programs':projections,
  'successful_labels':sum(any(projections[q]['source_responses'][i]['correct'] for q in range(2)) for i in range(24)),
  'successful_targets':2,'label_fraction':'1/3','target_fraction':'1/3',
  'arbitrary_free_handlers_in_this_class':False}
 assert budgeted['successful_labels']==8
 return {'classical_target_does_not_fix_coherence':{'identity':list(idp),'leaking_encoder':list(leak),
   'same_target':list(target(idp)),'wire':0,'both_basis_success':True,'fidelities':['1','1/2'],
   'identity_output':a['average_output'],'leaking_output':b['average_output']},
  'parity_positive':parity,
  'budgeted_classical_processing':budgeted,
  'free_classical_processing':{'z_instrument_kraus':[mat(k) for k in zops],'gram':mat(gram(zops)),
   'actual_saved_record_returns':records,'all_target_handlers_succeed':True,'truth_table_count':16,
   'distinct_targets':6,'counting_bound_vacuous':True,'gate_depth':0,'measurement_rounds':1,'instruction_depth':1,
   'one_common_handler_for_unknown_labeling_claim':False,'coherent_recovery_claim':False},
  'fiber_admissibility':{'lens':q,'admitted_permutations':[list(p) for p in admissible],
   'admitted_targets':[list(t) for t in ats],'multiplicities':[sum(target(p)==t for p in admissible) for t in ats],
   'generic_fiber_control_only':True,'native_partial_cut_claim':False},
  'skew_name_measure':{'permutations':[list(p) for p in names],'targets':[list(target(p)) for p in names],
   'accepted_target':list(ts[0]),'uniform_label_fraction':'3/4','uniform_distinct_target_fraction':'1/2',
   'inverse_fiber_label_weights':[str(w) for w in weights],'weighted_success':'1/2',
   'generic_measure_countercontrol_only':True},
  'zero_weight_row':{'target':mat(basis(2,0)),'rows':[mat(basis(2,0)),mat(basis(2,1))],
   'weights':['1','0'],'average':mat(basis(2,0)),'fidelities':['1','0'],
   'supported_rows':[True,False],'all_rows_equal_target':False},
  'approximate_mixture':{'weights':['3/4','1/4'],'rows':[mat(basis(2,0)),mat(basis(2,1))],
   'average':mat(Q(3,4)*basis(2,0)+Q(1,4)*basis(2,1)),'target_fidelity':'3/4',
   'all_rows_have_unit_fidelity':False,'exact_extremality_hypothesis':False}}

def produce():
 ps=list(permutations(range(4)));cases=[build_case(p) for p in ps];ts=sorted(set(target(p) for p in ps))
 wires=[tuple(bit0(x) for x in range(4)),tuple(bit1(x) for x in range(4))]
 basis_labels=sum(any(c['basis_success'] for c in row['wire_codes']) for row in cases)
 coherent_labels=sum(any(c['coherent_success'] for c in row['wire_codes']) for row in cases)
 assert basis_labels==8 and coherent_labels==4 and len(ts)==6
 proofs=['CORE','PERMUTATIONS','ADMISSIBLE','FIDELITY','FORMATION','RUN_BRIDGE',
  'NATIVE_ZERO','NATIVE_SOURCE','NATIVE_COUNT','REFERENCE','NATIVE_REDUCTION','NATIVE_CNOT','NATIVE_READOUT','PROJECTED_CLASSICAL']
 return {'schema':'p50-common-carrier-counting-v1',
  'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'proof_source_sha256':{'review/exploration/P50_COUNT_'+n+'.lean':hashlib.sha256((ROOT/'review/exploration'/('P50_COUNT_'+n+'.lean')).read_bytes()).hexdigest() for n in proofs},
  'catalogue':[{'index':x,'bit0':bit0(x),'bit1':bit1(x),'physical_index':physical(x)} for x in range(4)],
  'cases':cases,'counts':{'labels':24,'distinct_targets':6,
   'target_multiplicities':[{'target':list(t),'count':sum(target(p)==t for p in ps)} for t in ts],
   'wire_targets':[list(t) for t in wires],'basis_labels':basis_labels,'basis_targets':2,
   'basis_label_fraction':'1/3','basis_target_fraction':'1/3','coherent_labels_diagnostic':coherent_labels,
   'coherent_label_fraction_diagnostic':'1/6','coherent_fraction_Lean_exact_claim':False},
  'controls':controls(cases),
  'scope':{'one_fixed_reached_carrier':True,'source_encoder_before_fixed_idle_schedule':True,
   'source_uses_inverse_permutation':True,'same_decoder_for_all_unknown_formation':True,
   'physical_formation_weights_distinct_from_label_measure':True,'coherent_success_implies_basis_only':True,
   'all_label_native_compilation':False,'all_label_over_budget_claim':False,'asymptotic_complexity_claim':False,
   'finite_audit_is_general_proof':False,'complete_P3_COUNT':False,'full_goal_complete':False,
   'exact_coherent_family_fraction_is_finite_diagnostic':True,'approximate_counting_theorem':False,
   'free_classical_processing_is_charged_as_quantum_gates':False,'hardware_optimality_claim':False}}
