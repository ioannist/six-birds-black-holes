#!/usr/bin/env python3
"""Independent P62 finite-fixture audit using SymPy exact complex algebra.

No producer or P54/P58 arithmetic/tableau engine is imported or executed. Native
single/two-qubit matrices act on exact sparse kets; transported signed Paulis are
recognized from actual dense U P U^dagger columns; traces use a Schmidt matrix.
Finite fixtures do not establish an all-n compiler or full project completion.
"""
from __future__ import annotations
import argparse
import copy
import functools
import hashlib
import itertools
import json
import pathlib
import re
from fractions import Fraction
import sympy as s

ROOT=pathlib.Path(__file__).resolve().parents[1]
MODEL='review/exploration/P62_MULTI_ANCILLA_MODELS.json'
PRODUCER='review/exploration/P62_MULTI_ANCILLA_MODELS.py'
PRODUCER_SHA='c19a9cb4d70dd1b7548b509e4c327217853710b4e1c3b9025e6dfc8c34736b23'
MODEL_SHA='d3f0c182b68639057f06ec34b35c2db19051963e4cd55bf6a74bf0381244fb6c'
CHECK='review/exploration/P62_MULTI_ANCILLA_CHECK.json'
CHECK_SHA='da3f06d8ba842c5346ce964dc8828dcfc8f921173d289eb9c6f96727986e2dba'
REFS={
 'review/exploration/P54_PARTIAL_CUT_COMPILER.py':'edd2f1d5e1169d41d0819dacede1c18af1dc9da045715699978a3708111bb57c',
 'review/exploration/P58_CONTROLLED_PAULI_MODELS.py':'39315b5604836cb922b8a712ae13c006d22c929821f89a872f41ced59780e9b1',
 'review/exploration/P58_CONTROLLED_PAULI_SWAP.lean':'2748863e36f940e528f7e2333e29122938faea3eff4cfc225322e0258730e62e'}
SCHEMA='p62-original-multi-ancilla-source-exploration-v1'
I=s.I;SQ=s.sqrt(2)

class AuditError(ValueError): pass

def need(p,where,why):
 if not p: raise AuditError(f'{where}: {why}')

def sha(path):return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()
def exact(z):return s.simplify(s.expand(z))
def eqmat(a,b):return a.shape==b.shape and all(exact(x-y)==0 for x,y in zip(a,b))
def intscalar(z):
 z=exact(z);need(z.is_Integer is True,'independent arithmetic','nonintegral ket numerator');return int(z)
def rational(z):
 z=exact(z);need(z.is_Rational is True,'independent arithmetic','nonrational density/probability');return str(Fraction(int(s.numer(z)),int(s.denom(z))))
def complex_pair(z):
 a,b=exact(z).as_real_imag();return [rational(a),rational(b)]
def matrix_json(m):return [[complex_pair(m[i,j]) for j in range(m.cols)] for i in range(m.rows)]

# Local matrices are fixed independently of every stored output/Pauli label.
SINGLE={'h':s.Matrix([[1,1],[1,-1]])/SQ,'s':s.diag(1,I),'sdg':s.diag(1,-I),
        'z':s.diag(1,-1),'x':s.Matrix([[0,1],[1,0]])}
CX=s.zeros(4)
for _j in range(4):CX[_j ^ (2 if _j&1 else 0),_j]=1

def gate(g):
 name,*ws=g
 need(name in SINGLE or name=='cx','independent gate','unknown alphabet')
 need(len(ws)==(2 if name=='cx' else 1),'independent gate','wrong arity')
 need(all(type(q) is int and q>=0 for q in ws),'independent gate','wire is not a natural integer')
 need(len(set(ws))==len(ws),'independent gate','CX aliases its control')
 return (CX if name=='cx' else SINGLE[name]),ws

def apply_gate(v,g,n):
 m,ws=gate(g);need(all(q<n for q in ws),'independent gate','wire outside physical carrier')
 mask=sum(1<<q for q in ws);out={}
 for index,amp in v.items():
  col=sum(((index>>q)&1)<<j for j,q in enumerate(ws))
  for row in range(m.rows):
   z=m[row,col]
   if z==0:continue
   address=(index&~mask)|sum(((row>>j)&1)<<q for j,q in enumerate(ws))
   out[address]=out.get(address,s.Integer(0))+z*amp
 return {i:exact(a) for i,a in out.items() if exact(a)!=0}

def evolve(v,word,n):
 for g in word:v=apply_gate(v,g,n)
 norm=exact(sum(s.conjugate(a)*a for a in v.values()))
 need(norm==1,'independent evolution','state not normalized')
 return v

def hcount(word):return sum(g[0]=='h' for g in word)
def ket_json(v,h,n):
 values=[]
 for j,z in sorted(v.items()):
  a,b=exact(z*SQ**h).as_real_imag();values.append([j,intscalar(a),intscalar(b)])
 return {'qubits':n,'hadamard_denominator_power':h,'numerator':values}

@functools.lru_cache(maxsize=None)
def unitary(n,word):
 dim=1<<n;columns=[]
 for j in range(dim):columns.append(evolve({j:s.Integer(1)},word,n))
 m=s.SparseMatrix(dim,dim,{(i,j):z for j,v in enumerate(columns) for i,z in v.items()})
 need(eqmat(m.H*m,s.eye(dim)),'independent unitary','literal word failed Gram identity')
 return m

def label(r,x,z):return {'phase_index':r,'x_mask':x,'z_mask':z}

def pauli_matrix(n,p):
 dim=1<<n;r,x,z=p['phase_index'],p['x_mask'],p['z_mask']
 need(type(r) is int and 0<=r<4 and type(x) is int and 0<=x<dim and type(z) is int and 0<=z<dim,'independent Pauli','illegal signed label')
 return s.SparseMatrix(dim,dim,{(j^x,j):I**r*(-1)**((j&z).bit_count()) for j in range(dim)})

def recognize_pauli(m,n):
 nonzero=[j for j in range(m.rows) if exact(m[j,0])!=0]
 need(len(nonzero)==1,'independent transport','not a Pauli column');x=nonzero[0];base=exact(m[x,0])
 phases=[r for r in range(4) if exact(base-I**r)==0];need(len(phases)==1,'independent transport','lost signed phase');r=phases[0];z=0
 for q in range(n):
  val=exact(m[(1<<q)^x,1<<q]/base)
  need(val in (1,-1),'independent transport','non-Pauli relative phase')
  if val==-1:z|=1<<q
 p=label(r,x,z);need(eqmat(m,pauli_matrix(n,p)),'independent transport','all-column Pauli recognition failed')
 return p

def product_pauli(n,a,b):return recognize_pauli(pauli_matrix(n,a)*pauli_matrix(n,b),n)
def transported(n,word,p):
 u=unitary(n,tuple(tuple(g) for g in word));return recognize_pauli(u*pauli_matrix(n,p)*u.H,n)
def restrict_label(p,ws):return label(p['phase_index'],sum(((p['x_mask']>>q)&1)<<j for j,q in enumerate(ws)),sum(((p['z_mask']>>q)&1)<<j for j,q in enumerate(ws)))
def place_label(p,ws):return label(p['phase_index'],sum(((p['x_mask']>>j)&1)<<q for j,q in enumerate(ws)),sum(((p['z_mask']>>j)&1)<<q for j,q in enumerate(ws)))
def pauli_ket(v,p):
 return {j^p['x_mask']:exact(I**p['phase_index']*(-1)**((j&p['z_mask']).bit_count())*z) for j,z in v.items()}
def equal_ket(a,b):return all(exact(a.get(j,0)-b.get(j,0))==0 for j in set(a)|set(b))

def reduced(v,ws,n):
 need(len(set(ws))==len(ws) and all(0<=q<n for q in ws),'independent trace','invalid retained wires')
 cs=[q for q in range(n) if q not in ws]
 def project(j,slots):return sum(((j>>q)&1)<<k for k,q in enumerate(slots))
 # A genuine Schmidt-coefficient matrix; reduction is the library product C C†.
 c=s.SparseMatrix(1<<len(ws),1<<len(cs),{(project(j,ws),project(j,cs)):z for j,z in v.items()})
 return c*c.H

def bell(k):
 dim=1<<k;b=s.zeros(dim*dim,1)
 for j in range(dim):b[j+(j<<k),0]=1/s.sqrt(dim)
 return b*b.H

def fidelity(m,k):
 dim=1<<k
 return exact(sum(m[i+(i<<k),j+(j<<k)] for i,j in itertools.product(range(dim),repeat=2))/dim)

def initial(n,k,f,conditioned=None,diary=None):
 prep=[];base=n
 if diary is None:
  for j in range(k):prep.extend([['h',n+j],['cx',n+j,j]])
  base+=k
 if conditioned is None:
  for j in range(f):prep.extend([['h',base+j],['cx',base+j,k+j]])
  total=base+f
 else:total=base
 index=(0 if diary is None else diary)|((0 if conditioned is None else conditioned)<<k)
 return evolve({index:s.Integer(1)},prep,total),hcount(prep),total,prep

def cp(p,r,c,reverse=False):
 word=[]
 if p['phase_index']:word.append([{1:'s',2:'z',3:'sdg'}[p['phase_index']],c])
 for q in range(r):
  zpart=[['h',q],['cx',c,q],['h',q]] if p['z_mask']>>q&1 else []
  xpart=[['cx',c,q]] if p['x_mask']>>q&1 else []
  word.extend(xpart+zpart if reverse else zpart+xpart)
 return word

def swap_word(xs,zs,r,reuse=False,reverse=False,wrong_phase=False):
 word=[]
 for j,(p,q) in enumerate(zip(xs,zs)):
  c=r if reuse else r+j
  if wrong_phase and j==0:p=label((p['phase_index']+2)%4,p['x_mask'],p['z_mask'])
  pword=cp(p,r,c,reverse)
  word.extend(pword+[['h',c]]+cp(q,r,c,reverse)+[['h',c]]+pword)
 return word

def classical_word(zs,r):
 word=[]
 for j,p in enumerate(zs):word.extend([['h',r+j]]+cp(p,r,r+j)+[['h',r+j]])
 return word

def native_intertwines(n,word,p,q):
 u=unitary(n,tuple(tuple(g) for g in word))
 need(eqmat(u*pauli_matrix(n,p),pauli_matrix(n,q)*u),'independent native semantics','all-column intertwiner failed')

def lift_word(word,slots):return [[g[0],*[slots[q] for q in g[1:]]] for g in word]

def clean(n,k,f,source,obs,p,formation=False):
 allowed=list(range(k+f,n))+(list(range(k,k+f)) if formation else [])
 outside=sum(1<<q for q in range(n) if q not in obs);rows=[];selected=None
 for mask in range(1<<len(allowed)):
  correction=label(0,0,sum(1<<q for j,q in enumerate(allowed) if mask>>j&1))
  corrected=product_pauli(n,p,correction);t=transported(n,source,corrected)
  supported=((t['x_mask']|t['z_mask'])&outside)==0
  rows.append({'mask':mask,'initial_correction':correction,'initial_corrected':corrected,'transported':t,'supported':supported})
  if supported and selected is None:selected=(restrict_label(t,obs),mask,t)
 return selected,rows

def source_decoupling(v,n,k,f,obs):
 complement=[q for q in range(n) if q not in obs]+list(range(n+k,n+k+f));ws=list(range(n,n+k))+complement
 m=reduced(v,ws,n+k+f);dr=1<<k;dc=1<<len(complement)
 for r,t,c,d in itertools.product(range(dr),range(dr),range(dc),range(dc)):
  actual=m[r+(c<<k),t+(d<<k)]
  product=(sum(m[j+(c<<k),j+(d<<k)] for j in range(dr))/dr) if r==t else 0
  if exact(actual-product)!=0:return {'reference_complement_order':ws,'entry':[r+(c<<k),t+(d<<k)],'actual':complex_pair(actual),'required_product':complex_pair(product)}
 return None

def quantum_run(case,word,conditioned=None,permutation=None):
 n,k,f=case['n'],case['k'],case['f'];obs=case['obs']
 v,h,total,prep=initial(n,k,f,conditioned);v=evolve(v,case['word'],total);h+=hcount(case['word'])
 source=ket_json(v,h,total);external=list(range(n,n+k))+(list(range(n+k,n+k+f)) if conditioned is None else [])
 before=reduced(v,external,total);fresh=list(range(total,total+k));globalword=lift_word(word,obs+fresh)
 need(all(set(g[1:])<=set(obs+fresh) for g in globalword),'independent source scope','decoder touches Hole/Ref/EF')
 out=evolve(v,globalword,total+k);hh=h+hcount(globalword)
 chart=list(range(k)) if permutation is None else permutation;selected=list(range(n,n+k))+[total+j for j in chart]
 marginal=reduced(out,selected,total+k);after=reduced(out,external,total+k)
 need(eqmat(before,after),'independent reference semantics','external marginal changed')
 result={'fresh_zero_controls':fresh,'output_wire_chart':[[total+i,j] for j,i in enumerate(chart)],'untouched_Ref_EF_order':external,
  'Ref_EF_marginal_before':matrix_json(before),'Ref_EF_marginal_after':matrix_json(after),'conditioned_formation':conditioned,
  'initial_preparation':prep,'original_full_source':source,'global_decoder_word':globalword,'full_output':ket_json(out,hh,total+k),
  'retained_marginal_order':selected,'Ref_fresh_output_marginal':matrix_json(marginal),'bell_fidelity':rational(fidelity(marginal,k)),
  'matches_Bell':eqmat(marginal,bell(k))}
 return result

def diagonal_distribution(m):
 need(m.rows==m.cols,'independent Born law','nonsquare density')
 values=[]
 for i in range(m.rows):
  z=exact(m[i,i]);need(s.im(z)==0 and z>=0,'independent Born law','not positive real mass')
  if z!=0:values.append([i,rational(z)])
 need(sum(Fraction(x[1]) for x in values)==1,'independent Born law','law not normalized');return values

def classical_runs(case,zs):
 n,k,f=case['n'],case['k'],case['f'];obs=case['obs'];r=len(obs);word=classical_word(zs,r);rows=[]
 for j,z in enumerate(zs):native_intertwines(r+k,word,product_pauli(r+k,z,label(0,0,1<<(r+j))),label(0,0,1<<(r+j)))
 need(len(word)<=k*(4*r+3),'independent resources','classical gate bound false')
 for diary,ff in itertools.product(range(1<<k),range(1<<f)):
  v,h,total,_=initial(n,k,f,ff,diary);v=evolve(v,case['word'],total);h+=hcount(case['word'])
  fresh=list(range(total,total+k));globalword=lift_word(word,obs+fresh);out=evolve(v,globalword,total+k);hh=h+hcount(globalword)
  raw=diagonal_distribution(reduced(out,obs+fresh,total+k));law=diagonal_distribution(reduced(out,fresh,total+k))
  need(law==[[diary,'1']],'independent source return','classical diary not returned for this formation')
  pushed={}
  for result,mass in raw:pushed[result>>r]=pushed.get(result>>r,Fraction(0))+Fraction(mass)
  need([[i,str(z)] for i,z in sorted(pushed.items())]==law,'independent handler','fresh-only push differs from actual marginal Born law')
  rows.append({'diary':diary,'formation':ff,'full_output':ket_json(out,hh,total+k),'raw_full_Z_law':raw,'decoded_fresh_Z_law':law})
 return {'local_word':word,'rows':rows,'paid_fresh_controls':k,'gate_count':len(word),'gate_depth':len(word),
  'measurement_rounds':int(r+k>0),'total_instruction_depth':len(word)+int(r+k>0),'upper_gate_bound':k*(4*r+3),'unrestricted_classical_processing':True}

# The six declared finite original experiments are fixed independently of input JSON.
def experiments():
 base=[['cx',0,3],['cx',3,0],['cx',0,3],['h',3],['cx',0,3],['h',3],['s',3],['cx',3,1],['h',1]]
 return [dict(name='empty_diary_empty_radiation',n=2,k=0,f=1,word=[],order=[1,0],cut=0,obs=[]),
  dict(name='one_diary_blank_correction',n=3,k=1,f=1,word=[['cx',0,2],['cx',2,0],['cx',0,2],['h',2],['cx',0,2],['h',2],['s',2]],order=[2,1,0],cut=1,obs=[2]),
  dict(name='two_diary_nonlocal_cut2',n=4,k=2,f=1,word=base,order=[3,1,2,0],cut=2,obs=[3,1]),
  dict(name='two_diary_formation_access_cut3',n=4,k=2,f=1,word=base,order=[3,1,2,0],cut=3,obs=[3,1,2]),
  dict(name='too_early_cut1',n=4,k=2,f=1,word=base,order=[3,1,2,0],cut=1,obs=[3]),
  dict(name='unknown_formation_CZ',n=2,k=1,f=1,word=[['h',1],['cx',0,1],['h',1]],order=[0,1],cut=1,obs=[0])]

def evaluate(case):
 n,k,f=case['n'],case['k'],case['f'];obs=case['obs'];r=len(obs)
 need(sorted(case['order'])==list(range(n)) and obs==case['order'][:case['cut']],'independent clock','invalid cut/radiation chart')
 active=set(range(n));schedule=[]
 for t,q in enumerate(case['order']):
  gs=case['word'] if t==0 else []
  need(all(set(g[1:])<=active for g in gs),'independent legality','gate touches an emitted wire')
  schedule.append({'emitted':q,'gates':gs});active.remove(q)
 xs=[];zs=[];frames=[]
 for j in range(k):
  axes=[]
  for name,p in [('X',label(0,1<<j,0)),('Z',label(0,0,1<<j))]:
   chosen,table=clean(n,k,f,case['word'],obs,p)
   axes.append({'axis':name,'correction_candidates':table,'selected':None if chosen is None else {'restricted':chosen[0],'mask':chosen[1]}})
   (xs if name=='X' else zs).append(None if chosen is None else chosen[0])
  frames.append({'logical':j,'axes':axes})
 coherent=all(p is not None for p in xs+zs);classical=all(p is not None for p in zs)
 v,h,total,_=initial(n,k,f);v=evolve(v,case['word'],total);witness=source_decoupling(v,n,k,f,obs)
 need(coherent==(witness is None),'independent quantum source','frame/actual decoupling disagreement')
 row={'name':case['name'],'n':n,'diary_wires':k,'formation_wires':f,'blank_wires':list(range(k+f,n)),
  'source_word':case['word'],'emission_order':case['order'],'cut':case['cut'],'radiation_order':obs,
  'hole':[q for q in range(n) if q not in obs],'legal_schedule':schedule,'frame':frames,
  'cleaning_uses_only_INITIAL_blank_Z':True,'quantum_frame_exists':coherent,'classical_Z_frame_exists':classical,'actual_decoupling_witness':witness}
 if classical:row['classical']=classical_runs(case,zs)
 if coherent:
  for p in xs+zs:need(eqmat(pauli_matrix(r,p).H,pauli_matrix(r,p)),'independent signed frame','non-Hermitian representative')
  for i,j in itertools.product(range(k),repeat=2):
   xx=pauli_matrix(r,xs[i])*pauli_matrix(r,xs[j]);zz=pauli_matrix(r,zs[i])*pauli_matrix(r,zs[j])
   xz=pauli_matrix(r,xs[i])*pauli_matrix(r,zs[j]);zx=pauli_matrix(r,zs[j])*pauli_matrix(r,xs[i])
   need(eqmat(xx,pauli_matrix(r,xs[j])*pauli_matrix(r,xs[i])) and eqmat(zz,pauli_matrix(r,zs[j])*pauli_matrix(r,zs[i])) and eqmat(xz,(-1 if i==j else 1)*zx),'independent frame','canonical pairing failed')
  for j,pair in enumerate(zip(xs,zs)):
   for axis,p in zip(('X','Z'),pair):
    physical=place_label(p,obs);x=physical['x_mask']|((1<<(n+j)) if axis=='X' else 0);z=physical['z_mask']|((1<<(n+j)) if axis=='Z' else 0)
    need(equal_ket(pauli_ket(v,label(physical['phase_index'],x,z)),v),'independent original source','signed Ref/frame LEFT relation failed')
  word=swap_word(xs,zs,r)
  for j,(x,z) in enumerate(zip(xs,zs)):
   native_intertwines(r+k,word,x,label(0,1<<(r+j),0));native_intertwines(r+k,word,z,label(0,0,1<<(r+j)))
  runs=[quantum_run(case,word,ff) for ff in [None]+list(range(1<<f))]
  need(all(x['matches_Bell'] for x in runs),'independent quantum return','original source Bell return failed')
  need(len(word)<=k*(12*r+5),'independent resources','quantum gate bound false')
  row['quantum']={'local_word':word,'paid_fresh_controls':k,'gate_count':len(word),'gate_depth':len(word),
   'total_instruction_depth':len(word),'measurement_rounds':0,'T_count':0,'upper_gate_bound':k*(12*r+5),
   'same_word_all_conditioned_formation':True,'runs':runs}
 return row,xs,zs

def controls(cases,frames):
 case=cases[2];xs,zs=frames[2];r=len(case['obs']);out=[]
 for name,word in [('wrong_signed_global_phase',swap_word(xs,zs,r,wrong_phase=True)),
                   ('wrong_CZ_CX_chronology',swap_word(xs,zs,r,reverse=True)),
                   ('reuse_one_control_for_two_outputs',swap_word(xs,zs,r,reuse=True))]:
  result=quantum_run(case,word);need(not result['matches_Bell'],'independent negative control','bad compiler accidentally accepted');out.append({'name':name,'local_word':word,'result':result})
 result=quantum_run(case,swap_word(xs,zs,r),permutation=[1,0]);need(not result['matches_Bell'],'independent negative control','swapped output chart accidentally accepted');out.append({'name':'incorrect_output_wire_chart','result':result})
 allowed=sorted(case['obs']+[7,8])
 for name,g in [('hole_gate_rejected',['h',0]),('formation_purifier_gate_rejected',['cx',6,7])]:
  need(not set(g[1:])<=set(allowed),'independent access control','forbidden gate is actually allowed')
  out.append({'name':name,'forged_gate':g,'allowed_physical_and_fresh_wires':allowed,'rejected_by_wire_scope':True})
 bad=cases[-1];found,table=clean(2,1,1,bad['word'],bad['obs'],label(0,1,0),formation=True)
 need(found is not None and found[1]!=0,'independent formation control','missing false correction witness')
 z=restrict_label(transported(2,bad['word'],label(0,0,1)),bad['obs']);word=swap_word([found[0]],[z],1);result=quantum_run(bad,word)
 need(not result['matches_Bell'],'independent formation control','illegal formation correction unexpectedly succeeds')
 out.append({'name':'formation_Z_is_NOT_blank_correction','forbidden_candidate_enumeration':table,'illegal_word':word,'uniform_source_result':result})
 rows=[]
 for ff in [None,0,1]:
  v,h,total,_=initial(2,1,1,ff);v=evolve(v,bad['word'],total);m=reduced(v,[2,0],total)
  rows.append({'formation':ff,'Ref_diary_marginal':matrix_json(m),'identity_decoder_Bell_fidelity':rational(fidelity(m,1))})
 need([x['identity_decoder_Bell_fidelity'] for x in rows]==['1/2','1','0'],'independent formation control','wrong conditional/uniform comparison')
 out.append({'name':'dropping_unknown_formation_changes_predicate','runs':rows,'conditioned_zero_success_does_not_imply_uniform_success':True})
 return out

@functools.lru_cache(maxsize=1)
def expected():
 cs=experiments();rows=[];frames=[]
 for c in cs:
  row,xs,zs=evaluate(c);rows.append(row);frames.append((xs,zs))
 need(rows[1]['frame'][0]['axes'][0]['selected']['mask']==1 and rows[2]['frame'][0]['axes'][0]['selected']['mask']==1,'independent blank control','required blank correction disappeared')
 return {'schema':SCHEMA,'cases':rows,'controls':controls(cs,frames),
  'scope':{'finite_original_source_fixtures':True,'all_n_proof_from_enumeration':False,'native_QuantumCode_Lean_bridge_claim':False,
   'optimality_claim':False,'formation_Z_corrections_allowed':False,'Hole_or_EF_decoder_gates_allowed':False,
   'gate_alphabet':'owned native OneGate H,S,Sdg,X,Z plus CX; primitiveZ/Sdg price retained','free_classical_processing':True},
  'metadata':{'producer_sha256':PRODUCER_SHA,'references':REFS,
   'arithmetic_reuse':'imports frozen P54 Gaussian-integer scalar primitives, signed-tableau transport and dense native-column/reduced-state engine; no second scalar arithmetic engine claimed',
   'independent_algorithms':'new sparse forward propagation/bucket partial trace versus reused dense native-column/complement-sum propagation; controlled-word construction follows frozen P58 chronology',
   'source_clock':'all formation word gates act on full hole before first emission; future radiation wires are not gated after emission','compiler_invocations':0}}

RAT=re.compile(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?\Z',re.ASCII)
def compare_typed(actual,wanted,path='$'):
 need(type(actual) is type(wanted),path,f'expected exact {type(wanted).__name__}, got {type(actual).__name__}')
 if isinstance(wanted,dict):
  need(set(actual)==set(wanted),path,'closed object keys differ')
  for k in sorted(wanted):compare_typed(actual[k],wanted[k],path+'.'+k)
 elif isinstance(wanted,list):
  need(len(actual)==len(wanted),path,'closed list length differs')
  for j,(x,y) in enumerate(zip(actual,wanted)):compare_typed(x,y,f'{path}[{j}]')
 elif isinstance(wanted,str):
  if RAT.fullmatch(wanted):
   need(RAT.fullmatch(actual) is not None and str(Fraction(actual))==actual,path,'noncanonical rational string')
  need(actual==wanted,path,'independent exact reconstruction differs')
 else:need(actual==wanted,path,'independent exact reconstruction differs')

def reject_float(token):raise AuditError(f'JSON: noninteger numeric token {token}')
def reject_constant(token):raise AuditError(f'JSON: nonfinite constant {token}')
def unique_pairs(pairs):
 result={}
 for k,v in pairs:
  need(k not in result,'JSON','duplicate object key '+k);result[k]=v
 return result

def strict_parse(text):
 try:return json.loads(text,object_pairs_hook=unique_pairs,parse_float=reject_float,parse_constant=reject_constant)
 except (json.JSONDecodeError,ValueError) as e:
  if isinstance(e,AuditError):raise
  raise AuditError('JSON: '+str(e)) from e

def strict_load(path):return strict_parse(pathlib.Path(path).read_text())

def source_protocol():
 pins={PRODUCER:PRODUCER_SHA,MODEL:MODEL_SHA,CHECK:CHECK_SHA,**REFS}
 for path,digest in pins.items():
  need((ROOT/path).is_file() and sha(ROOT/path)==digest,'source protocol '+path,'frozen local SHA mismatch')
 check=strict_load(ROOT/CHECK)
 keys={'actual_frame_and_output_all_column_checks','all_n_or_native_QuantumCode_Lean_bridge_claim','classical_source_diary_formation_returns',
 'compiler_invocations','exact_original_quantum_source_returns','fixture_count','frozen_reference_hashes','independent_agent_audit_claim',
 'independent_scalar_engine_claim','logs','model','model_byte_regeneration','model_sha256','negative_controls','quantum_positive_fixtures',
 'schema','scope','source','source_sha256','source_sparse_vs_dense_and_partial_trace_crosschecks','status'}
 need(type(check) is dict and set(check)==keys,'source protocol CHECK','unexpected closed CHECK schema')
 for key,value in {'status':'PASS','source':PRODUCER,'source_sha256':PRODUCER_SHA,'model':MODEL,'model_sha256':MODEL_SHA,
  'frozen_reference_hashes':REFS,'fixture_count':6,'quantum_positive_fixtures':4,'exact_original_quantum_source_returns':12,
  'classical_source_diary_formation_returns':26,'negative_controls':8,'compiler_invocations':0,
  'all_n_or_native_QuantumCode_Lean_bridge_claim':False,'independent_agent_audit_claim':False,'independent_scalar_engine_claim':False}.items():
  compare_typed(check[key],value,'source protocol CHECK.'+key)
 for path,digest in check['logs'].items():
  need(path.startswith('review/exploration/P62_MULTI_ANCILLA_') and (ROOT/path).is_file() and sha(ROOT/path)==digest,
       'source protocol log '+path,'historical log binding mismatch');pins[path]=digest
 regenerated=ROOT/'review/exploration/P62_MULTI_ANCILLA_MODELS_regenerated.json'
 need(regenerated.read_bytes()==(ROOT/MODEL).read_bytes(),'source protocol regeneration','frozen author regeneration differs')
 return dict(sorted(pins.items()))

def audit(model):
 """Validate a supplied object mathematically; never accept it by whole-payload hash.
 The separately frozen original files are provenance; each supplied value must
 match the independent reconstruction, including strict types and all keys.
 """
 source_protocol()
 compare_typed(model,expected())
 return True

def get_path(x,path):
 for p in path:x=x[p]
 return x

def set_path(x,path,value):
 for p in path[:-1]:x=x[p]
 x[path[-1]]=value

def corruption_cases(model):
 """Every scientific mutation preserves the original valid baseline object."""
 cases=[]
 def add(name,path,fn):cases.append((name,path,fn))
 add('original_source_relative_phase',('cases',2,'quantum','runs',0,'original_full_source','numerator',0,1),lambda z:-z if z else 1)
 add('source_preparation_ref_CX_target',('cases',2,'quantum','runs',0,'initial_preparation',1,2),lambda z:1)
 add('source_word_phase_gate',('cases',2,'source_word',6,0),lambda z:'sdg')
 add('emission_cut_chart',('cases',2,'radiation_order',0),lambda z:0)
 add('initial_blank_correction_is_formation',('cases',2,'frame',0,'axes',0,'correction_candidates',1,'initial_correction','z_mask'),lambda z:1<<2)
 add('cleaning_transport_signed_phase',('cases',2,'frame',0,'axes',0,'correction_candidates',1,'transported','phase_index'),lambda z:(z+2)%4)
 add('unsupported_candidate_marked_supported',('cases',2,'frame',0,'axes',0,'correction_candidates',0,'supported'),lambda z:True)
 add('first_valid_blank_mask',('cases',2,'frame',0,'axes',0,'selected','mask'),lambda z:0)
 add('restricted_nonlocal_frame_Zmask',('cases',2,'frame',0,'axes',0,'selected','restricted','z_mask'),lambda z:z^1)
 add('quantum_literal_phase_chronology',('cases',2,'quantum','local_word',0,0),lambda z:'sdg' if z=='s' else 's')
 add('fresh_control_count',('cases',2,'quantum','paid_fresh_controls'),lambda z:z-1)
 add('decoder_touches_Ref',('cases',2,'quantum','runs',0,'global_decoder_word',0,1),lambda z:4)
 add('decoder_touches_EF',('cases',2,'quantum','runs',0,'global_decoder_word',0,1),lambda z:6)
 add('fresh_output_wire_chart',('cases',2,'quantum','runs',0,'output_wire_chart',0,0),lambda z:8)
 add('full_output_relative_phase',('cases',2,'quantum','runs',0,'full_output','numerator',0,1),lambda z:-z if z else 1)
 add('untouched_Ref_EF_marginal',('cases',2,'quantum','runs',0,'Ref_EF_marginal_after',0,0,0),lambda z:str(Fraction(z)+Fraction(1,8)))
 add('Ref_output_coherence',('cases',2,'quantum','runs',0,'Ref_fresh_output_marginal',0,5,0),lambda z:str(-Fraction(z)) if z!='0' else '1/4')
 add('actual_Bell_fidelity',('cases',2,'quantum','runs',0,'bell_fidelity'),lambda z:'1/2')
 add('formation_one_not_zero',('cases',2,'quantum','runs',2,'conditioned_formation'),lambda z:0)
 add('quantum_native_gate_count',('cases',2,'quantum','gate_count'),lambda z:z-1)
 add('quantum_upper_bound_too_small',('cases',2,'quantum','upper_gate_bound'),lambda z:model['cases'][2]['quantum']['gate_count']-1)
 add('classical_actual_full_Z_outcome',('cases',2,'classical','rows',0,'raw_full_Z_law',0,0),lambda z:z^1)
 add('classical_fresh_D_only_target',('cases',2,'classical','rows',0,'decoded_fresh_Z_law',0,0),lambda z:1)
 add('classical_actual_full_output_phase',('cases',2,'classical','rows',0,'full_output','numerator',0,1),lambda z:-z if z else 1)
 add('classical_final_measurement_bill',('cases',2,'classical','measurement_rounds'),lambda z:0)
 add('classical_unknown_formation_input',('cases',2,'classical','rows',1,'formation'),lambda z:0)
 add('actual_decoupling_witness_value',('cases',4,'actual_decoupling_witness','actual',0),lambda z:str(Fraction(z)+Fraction(1,4)))
 add('empty_diary_scalar_Bell_return',('cases',0,'quantum','runs',0,'bell_fidelity'),lambda z:'0')
 add('wrong_phase_control_false_success',('controls',0,'result','matches_Bell'),lambda z:True)
 add('wrong_chronology_control_fidelity',('controls',1,'result','bell_fidelity'),lambda z:'1')
 add('reused_control_false_Bell',('controls',2,'result','matches_Bell'),lambda z:True)
 add('wrong_output_chart_control',('controls',3,'result','output_wire_chart',0,0),lambda z:7)
 add('Hole_rejection_forged_allowed_gate',('controls',4,'forged_gate',1),lambda z:3)
 add('EF_rejection_forged_allowed_gate',('controls',5,'forged_gate',1),lambda z:8)
 add('formation_Z_false_correction',('controls',6,'forbidden_candidate_enumeration',1,'initial_correction','z_mask'),lambda z:0)
 add('illegal_formation_uniform_return',('controls',6,'uniform_source_result','bell_fidelity'),lambda z:'1')
 add('conditioned_f1_fidelity_fraud',('controls',7,'runs',2,'identity_decoder_Bell_fidelity'),lambda z:'1')
 return cases

def mutation_checks(model):
 """A corrupt baseline is rejected BEFORE mutation experiments are attempted."""
 audit(model)
 rejected=[]
 for name,path,fn in corruption_cases(model):
  mutant=copy.deepcopy(model);before=get_path(mutant,path);after=fn(before)
  need(after!=before,'mutation '+name,'mutation is a no-op');set_path(mutant,path,after)
  prefix='$'+''.join(f'[{p}]' if type(p) is int else '.'+p for p in path)
  try:audit(mutant)
  except AuditError as e:
   # A mathematical rejection must name the actually corrupted scientific field.
   need(str(e).startswith(prefix+':'),'mutation '+name,'rejected for an unrelated baseline/protocol field: '+str(e));rejected.append(name)
  else:raise AuditError('mutation '+name+': corrupted scientific claim accepted')
 return rejected

def parser_and_baseline_guards(model):
 audit(model);accepted=[]
 for name,text in [('duplicate_JSON_key','{"cases":[],"cases":[]}'),('float_numeric_token','{"wire":1.0}'),('nonfinite_JSON_constant','{"wire":NaN}')]:
  try:strict_parse(text)
  except AuditError:accepted.append(name)
  else:raise AuditError('parser guard accepted '+name)
 objects=[]
 q=copy.deepcopy(model);q['cases'][2]['quantum']['runs'][0]['global_decoder_word'][0][1]=True;objects.append(('bool_not_wire_index',q))
 q=copy.deepcopy(model);q['cases'][2]['quantum']['runs'][0]['bell_fidelity']='2/2';objects.append(('noncanonical_rational',q))
 q=copy.deepcopy(model);q['extra_authority']=True;objects.append(('closed_outer_schema',q))
 q=copy.deepcopy(model);del q['cases'][1]['frame'];objects.append(('required_scientific_field',q))
 q=copy.deepcopy(model);q['metadata']['producer_sha256']='0'*64;objects.append(('fixed_authority_metadata',q))
 for name,q in objects:
  try:audit(q)
  except AuditError:accepted.append(name)
  else:raise AuditError('parser guard accepted '+name)
 bad=copy.deepcopy(model);bad['metadata']['source_clock']='corrupt baseline no mutation repairs'
 try:mutation_checks(bad)
 except AuditError as e:
  need(str(e).startswith('$.metadata.source_clock:'),'baseline guard','wrong initial rejection');accepted.append('public_mutation_API_rejects_corrupt_baseline_first')
 else:raise AuditError('baseline guard: bad baseline falsely reported mutation successes')
 return accepted

def make_report(model,guards,parser):
 e=expected();q=sum(len(c.get('quantum',{}).get('runs',[])) for c in e['cases']);c=sum(len(x.get('classical',{}).get('rows',[])) for x in e['cases'])
 need((len(e['cases']),q,c,len(e['controls']))==(6,12,26,8),'independent coverage','wrong experiment counts')
 return {'schema':'p69-independent-multi-ancilla-audit-v1','status':'PASS',
  'audit_source':{'path':str(pathlib.Path(__file__).resolve().relative_to(ROOT)),'sha256':sha(__file__)},
  'audited_model':{'path':MODEL,'sha256':MODEL_SHA},'source_protocol':source_protocol(),
  'arithmetic':{'library':'SymPy','version':s.__version__,'exact_scalars':'Q(sqrt(2),i), no float/SymPy parsing of untrusted expressions',
   'independent_of_producer_and_P54_P58_engines':True,'producer_or_prior_engine_imported_or_executed':False},
  'reconstructed':{'original_legal_source_cut_fixtures':6,'original_Ref_EF_quantum_returns':q,
   'all_diary_formation_classical_returns':c,'negative_controls':8,'positive_quantum_fixtures':4,
   'cleaning_candidate_tables':sum(len(x['axes']) for a in e['cases'] for x in a['frame']),
   'signed_transports_earned_by':'actual dense U P U^dagger column recognition, including global i phase',
   'partial_trace_algorithm':'exact Schmidt-coefficient matrix C times C^dagger',
   'same_native_local_word_all_formation':True,'Ref_and_EF_unavailable_to_decoder':True,
   'source_and_full_output_kets_reconstructed':True,'all_column_canonical_and_native_intertwiners_reconstructed':True},
  'scientific_corruptions_rejected':guards,'scientific_corruption_count':len(guards),
  'parser_and_baseline_guards_passed':parser,'parser_and_baseline_guard_count':len(parser),
  'scope':{'finite_fixture_authority_only':True,'all_n_proof_from_enumeration':False,
   'native_QuantumCode_Lean_bridge_from_this_certificate':False,'full_goal_complete':False,
   'gate_count_optimality_claim':False,'geometric_or_Hawking_claim':False,
   'empty_D_nonempty_radiation_tested':False,
   'empty_D_bill_boundary':'The sole empty-D fixture also has r=0. Its r+k measurement convention is not extrapolated to empty D with nonempty radiation; P65 separately omits that measurement.'}}


# P73 metadata-only ownership adapter; independent SymPy science/37+9 guards unchanged.
_RAW_EXPECTED=expected
OWNED_PRODUCER='src/six_birds_bh/partial_cut_decoders.py'
OWNED_PRODUCER_SHA='7fd7e5572ee7c948adc9ce2cc011a6506a6af68876bf6a2c64b3d8fe9c21193e'
OWNED_ENGINE='src/six_birds_bh/partial_cut_arithmetic.py'
OWNED_ENGINE_SHA='edd2f1d5e1169d41d0819dacede1c18af1dc9da045715699978a3708111bb57c'
def expected_owned():
    need(sha(ROOT/OWNED_PRODUCER)==OWNED_PRODUCER_SHA,'owned source protocol producer','frozen owned SHA mismatch')
    need(sha(ROOT/OWNED_ENGINE)==OWNED_ENGINE_SHA,'owned source protocol arithmetic','byte-exact owned engine SHA mismatch')
    data=copy.deepcopy(_RAW_EXPECTED())
    data['metadata']['producer_sha256']=OWNED_PRODUCER_SHA
    refs=dict(data['metadata']['references'])
    del refs['review/exploration/P54_PARTIAL_CUT_COMPILER.py']
    refs[OWNED_ENGINE]=OWNED_ENGINE_SHA
    data['metadata']['references']=refs
    data['metadata']['arithmetic_reuse']='imports owned partial_cut_arithmetic copied byte-exactly from frozen P54 Gaussian-integer scalar/tableau/dense-column engine; no second scalar arithmetic engine claimed'
    return data
expected=expected_owned
