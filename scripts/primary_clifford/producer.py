#!/usr/bin/env python3
"""Exact tiny primary projective-Clifford source ensemble; frozen P92 schema.

Only packed numerical reuse: read-only owned Pauli/StabilizerState/binary_rank.
Independent matrix audit and formal all-normalizer identification are separate.
"""
from collections import Counter,deque
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,lcm,prod
from pathlib import Path
import argparse,hashlib,json,sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.stabilizer import Pauli,StabilizerState,binary_rank
B=ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_PROTOCOL'

def serial(x):return json.dumps(x,sort_keys=True,separators=(',',':'))
def digest(x):return hashlib.sha256(serial(x).encode()).hexdigest()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def row(p):return {'x':p.x,'z':p.z,'phase':p.phase}
def keyrow(p):return p.x,p.z,p.phase
def pairing(p,q):return ((p[0]&q[1]).bit_count()+(p[1]&q[0]).bit_count())%2

def alphabet(h):
 return [{'name':g,'wires':[q]} for g in ['h','s'] for q in range(h)]+[
  {'name':'cx','wires':[c,t]} for c in range(h) for t in range(h) if c!=t]

def valid_unsigned_frames(h):
 vectors=[(x,z) for x in range(1<<h) for z in range(1<<h) if x or z]
 def go(prefix):
  k=len(prefix)
  if k==2*h:
   yield tuple(prefix);return
  for v in vectors:
   if all(pairing(v,u)==int(k//2==j//2) for j,u in enumerate(prefix)):
    yield from go(prefix+[v])
 return list(go([]))

def make_group(h):
 gates=alphabet(h);initial=tuple((1<<q,0,0) if kind==0 else (0,1<<q,0)
  for q in range(h) for kind in range(2))
 words={initial:()};queue=deque([initial])
 def move(frame,gate):return tuple(keyrow(Pauli(*p).conjugate(gate['name'],gate['wires'])) for p in frame)
 while queue:
  frame=queue.popleft()
  for i,g in enumerate(gates):
   nxt=move(frame,g)
   if nxt not in words:words[nxt]=words[frame]+(i,);queue.append(nxt)
 unsigned=valid_unsigned_frames(h);valid=set()
 for frame in unsigned:
  for signs in product(range(2),repeat=2*h):
   valid.add(tuple((x,z,((x&z).bit_count()+2*s)%4) for (x,z),s in zip(frame,signs)))
 assert set(words)==valid,'BFS is not complete valid signed-frame set'
 frames=sorted(words);index={f:i for i,f in enumerate(frames)}
 transitions=[[index[move(f,g)] for g in gates] for f in frames]
 for j in range(len(gates)):assert sorted(r[j] for r in transitions)==list(range(len(frames)))
 classes=[{'frame':[row(Pauli(*p)) for p in f],'word':list(words[f])} for f in frames]
 inverses=[[i]* (3 if g['name']=='s' else 1) for i,g in enumerate(gates)]
 return {'hole_size':h,'alphabet':gates,'classes':classes,'transitions':transitions,
  'uniform_class_weight':str(F(1,len(frames))),'coverage':{
   'valid_unsigned_frame_count':len(unsigned),'valid_signed_frame_count':len(valid),
   'valid_frame_set_sha256':digest([[row(Pauli(*p)) for p in f] for f in sorted(valid)]),
   'bfs_frame_set_sha256':digest([c['frame'] for c in classes]),'inverse_generator_words':inverses},
  'quotient':'unitary_channels_mod_U1','word_multiplicity_used':False,'finite_scalar_center_claim':False}

def cadd(a,b):return a[0]+b[0],a[1]+b[1]
def cmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def rotate(a,p):
 x,y=a;return [(x,y),(-y,x),(-x,-y),(y,-x)][p%4]

def matrix(q,den,entries):
 values=[tuple(v) for v in entries];assert len(values)==1<<(2*q) and den>0
 g=den
 for a,b in values:g=gcd(g,gcd(abs(a),abs(b)))
 den//=g;values=[(a//g,b//g) for a,b in values]
 assert den&(den-1)==0,'matrix is not dyadic after canonical reduction'
 return {'qubits':q,'denominator':den,'entries':[list(v) for v in values]}

def eye(q):
 d=1<<q;return matrix(q,1,[(int(i==j),0) for i in range(d) for j in range(d)])

def madd(*weighted):
 q=weighted[0][1]['qubits'];den=lcm(*(M['denominator']*F(c).denominator for c,M in weighted))
 assert all(M['qubits']==q for _,M in weighted)
 out=[(0,0)]*(1<<(2*q))
 for c,M in weighted:
  scale=F(c)*den/M['denominator'];assert scale.denominator==1
  out=[cadd(a,(int(scale)*v[0],int(scale)*v[1])) for a,v in zip(out,M['entries'])]
 return matrix(q,den,out)

def average(matrices):
 q=matrices[0]['qubits'];den=lcm(*(M['denominator'] for M in matrices));d=1<<q
 out=[(0,0)]*(d*d)
 for M in matrices:
  scale=den//M['denominator'];out=[cadd(a,(scale*v[0],scale*v[1])) for a,v in zip(out,M['entries'])]
 return matrix(q,den*len(matrices),out)

def tensor_low(A,C):
 da,dc=1<<A['qubits'],1<<C['qubits'];out=[]
 for i in range(da*dc):
  for j in range(da*dc):out.append(cmul(A['entries'][(i%da)*da+j%da],C['entries'][(i//da)*dc+j//da]))
 return matrix(A['qubits']+C['qubits'],A['denominator']*C['denominator'],out)

def overlap(A,C):
 d=1<<A['qubits'];out=(0,0)
 for i in range(d):
  for j in range(d):out=cadd(out,cmul(A['entries'][i*d+j],C['entries'][j*d+i]))
 assert out[1]==0
 return F(out[0],A['denominator']*C['denominator'])

class Pools:
 def __init__(self):self.matrices={};self.accesses={}
 def mat(self,M):
  k=digest(M);self.matrices.setdefault(k,M);return k
 def acc(self,A):
  k=digest(A);self.accesses.setdefault(k,A);return k

def density(state,wires):
 assert len(set(wires))==len(wires) and all(0<=q<state.n for q in wires)
 selected=sum(1<<q for q in wires);outside=((1<<state.n)-1)^selected;a=len(wires);d=1<<a
 supported=[p for p in state.group() if not ((p.x|p.z)&outside)]
 assert len(supported)&(len(supported)-1)==0
 out=[(0,0)]*(d*d)
 for p in supported:
  x=sum(((p.x>>q)&1)<<j for j,q in enumerate(wires));z=sum(((p.z>>q)&1)<<j for j,q in enumerate(wires))
  for j in range(d):
   i=j^x;out[i*d+j]=cadd(out[i*d+j],rotate(((-1)**((z&j).bit_count()),0),p.phase))
 s=a-(len(supported).bit_length()-1)
 return matrix(a,d,out),s,1<<s

def prepare(n,m,k,kind,d=None,f=None):
 quantum=kind.startswith('quantum');purify=kind.endswith('purified_formation')
 refs=[n] if quantum else [];efs=list(range(n+len(refs),n+len(refs)+k)) if purify else []
 total=n+len(refs)+len(efs);word=[]
 if quantum:word += [{'name':'h','wires':[0]},{'name':'cx','wires':[0,n]}]
 elif d:word += [{'name':'x','wires':[0]}]
 for j in range(k):
  if purify:word += [{'name':'h','wires':[m+j]},{'name':'cx','wires':[m+j,efs[j]]}]
  elif (f>>j)&1:word += [{'name':'x','wires':[m+j]}]
 state=StabilizerState(total)
 for g in word:state.gate(g['name'],*g['wires'])
 return {'kind':kind,'diary':d,'formation':f,'physical_wires':list(range(n)),
  'reference_wires':refs,'formation_purifier_wires':efs,'total_wires':total,'word':word},state

def preparations(n,k):
 records=[];states={}
 for d in range(2):
  for f in range(1<<k):
   r,s=prepare(n,1,k,'classical_conditioned',d,f);records.append(r);states[r['kind'],d,f]=s
 for d in range(2):
  r,s=prepare(n,1,k,'classical_purified_formation',d,None);records.append(r);states[r['kind'],d,None]=s
 for f in range(1<<k):
  r,s=prepare(n,1,k,'quantum_conditioned',None,f);records.append(r);states[r['kind'],None,f]=s
 r,s=prepare(n,1,k,'quantum_purified_formation',None,None);records.append(r);states[r['kind'],None,None]=s
 return records,states

def transport(state,frame,n):
 mask=(1<<n)-1;out=[]
 for p in state.generators:
  r=Pauli(0,0,p.phase)
  for kind in range(2):
   bits=p.x if kind==0 else p.z
   for q in range(n):
    if bits>>q&1:r=r.multiply(frame[2*q+kind])
  out.append(Pauli(r.x|(p.x&~mask),r.z|(p.z&~mask),r.phase))
 return StabilizerState(state.n,out)

def rational_rank(rows):
 rows=[[F(x) for x in r] for r in rows];rank=0
 for c in range(len(rows[0])):
  j=next((j for j in range(rank,len(rows)) if rows[j][c]),None)
  if j is None:continue
  rows[rank],rows[j]=rows[j],rows[rank];pivot=rows[rank][c]
  rows[rank]=[x/pivot for x in rows[rank]]
  for j in range(len(rows)):
   if j!=rank:
    scale=rows[j][c];rows[j]=[x-scale*y for x,y in zip(rows[j],rows[rank])]
  rank+=1
  if rank==len(rows):break
 return rank

def response_rank(C):
 d=1<<(C['qubits']-1);rows=[[],[],[]];D=2*d
 for i in range(d):
  for j in range(d):
   ab=C['entries'][(2*i)*D+1+2*j];ba=C['entries'][(1+2*i)*D+2*j]
   aa=C['entries'][(2*i)*D+2*j];bb=C['entries'][(1+2*i)*D+1+2*j]
   X=cadd(ab,ba);Y=cadd(rotate(ab,3),rotate(ba,1));Z=(aa[0]-bb[0],aa[1]-bb[1])
   for out,v in zip(rows,[X,Y,Z]):out.extend(v)
 return rational_rank(rows)

def source_access(n,k,mask,states,pools):
 A=[q for q in range(n) if mask>>q&1];conditioned=[];raw={}
 for d in range(2):
  for f in range(1<<k):
   M,s,r=density(states['classical_conditioned',d,f],A);raw[d,f]=M
   conditioned.append({'diary':d,'formation':f,'density':pools.mat(M),'s2_bits':s,'flat_rank':r})
 averaged=[];averages=[]
 for d in range(2):
  M,s,r=density(states['classical_purified_formation',d,None],A)
  assert M==average([raw[d,f] for f in range(1<<k)])
  averages.append(M);averaged.append({'diary':d,'density':pools.mat(M),'s2_bits':s,'flat_rank':r})
 qc=[]
 for f in range(1<<k):
  M,s,r=density(states['quantum_conditioned',None,f],A)
  qc.append({'formation':f,'density':pools.mat(M),'s2_bits':s,'flat_rank':r})
 Q=states['quantum_purified_formation',None,None];ref=[n];comp=[q for q in range(n) if q not in A]+list(range(n+1,n+1+k))
 qa,qs,qr=density(Q,A);R=density(Q,ref)[0];C=density(Q,comp)[0]
 RA=density(Q,ref+A)[0];RC=density(Q,ref+comp)[0];RP=tensor_low(R,C)
 qrec={'access_density':pools.mat(qa),'access_s2_bits':qs,'access_flat_rank':qr,
  'reference_wires':ref,'access_wires':A,'complement_wires':comp,'ref_access_wires':ref+A,
  'ref_complement_wires':ref+comp,'ref_density':pools.mat(R),'complement_density':pools.mat(C),
  'ref_access_density':pools.mat(RA),'ref_complement_density':pools.mat(RC),
  'ref_product_complement_density':pools.mat(RP)}
 labels=list(raw);splits=[]
 for x,y in combinations(labels,2):
  if x[0]!=y[0] and raw[x]==raw[y]:splits.append([{'diary':x[0],'formation':x[1]},{'diary':y[0],'formation':y[1]}])
 ov=overlap(*averages);measurement=None
 if ov==0:
  effects=[madd((r['flat_rank'],M)) for r,M in zip(averaged,averages)]
  failure=madd((1,eye(len(A))),(-1,effects[0]),(-1,effects[1]))
  measurement={'effects':[pools.mat(M) for M in effects],'failure':pools.mat(failure)}
 return {'n':n,'m':1,'k':k,'mask':mask,'physical_wires':A,
  'rank_state0':len(A)-conditioned[0]['s2_bits'],'logical_response_rank':response_rank(RA),
  'conditioned_classical':conditioned,'averaged_classical':averaged,'conditioned_quantum':qc,
  'quantum_purified':qrec,'descriptive':{'success':not splits,'split_pairs':splits},
  'classical':{'success':ov==0,'cross_class_trace_overlap':str(ov),'measurement':measurement},
  'coherent':{'success':RC==RP}}

def identity_index(group):
 h=group['hole_size'];initial=[row(Pauli(1<<q,0)) if kind==0 else row(Pauli(0,1<<q)) for q in range(h) for kind in range(2)]
 return next(i for i,c in enumerate(group['classes']) if c['frame']==initial)
def walk(group,i,word):
 for g in word:i=group['transitions'][i][g]
 return i

def prime_factors(n):
 out={};p=2
 while p*p<=n:
  while n%p==0:out[p]=out.get(p,0)+1;n//=p
  p+=1
 if n>1:out[n]=out.get(n,0)+1
 return out

def log_fraction(q):
 q=F(q);assert q>0;out=Counter(prime_factors(q.numerator))
 for p,k in prime_factors(q.denominator).items():out[p]-=k
 return {p:F(v) for p,v in out.items() if v}
def addlog(out,other,scale=F(1)):
 for p,v in other.items():out[p]=out.get(p,F(0))+scale*v
 return out
def entropy_counts(counts,total):
 out={}
 for c in counts:addlog(out,log_fraction(F(c,total)),-F(c,total))
 return {p:v for p,v in out.items() if v}
def logrec(out):return {'unit':'nats','prime_coefficients':{str(p):str(v) for p,v in sorted(out.items()) if v}}

def integer_law(values,factor):
 total=len(values)*factor;length=len(values[0]);m=[];j=[]
 for t in range(length):
  c=Counter(v[t] for v in values);m.append({'time':t,'cells':[{'value':s,'count':count*factor} for s,count in sorted(c.items())]})
 for t in range(length):
  for u in range(t,length):
   c=Counter((v[t],v[u]) for v in values)
   j.append({'left_time':t,'right_time':u,'cells':[{'left':a,'right':b,'count':count*factor} for (a,b),count in sorted(c.items())]})
 return {'denominator':total,'marginals':m,'two_time':j}

def entropy_law(trajectories,field,n,k,quantum,factor):
 values=[v[field] for v in trajectories];total=len(values)*factor;integer=integer_law(values,factor);rows=[];cd=[]
 for t in range(n+1):
  u=min(t+1,n);joint=Counter((v[t],v[u]) for v in values);current=Counter(v[t] for v in values);loss={}
  for s,c in sorted(current.items()):
   nxt={z:count for (a,z),count in joint.items() if a==s};H=entropy_counts(nxt.values(),c)
   addlog(loss,H,F(c,len(values)))
   hawk=s if t==n else min(n,s+1)
   island=s if t==n else min(n,min(t+1,n-(t+1)+int(quantum)))
   rows.append({'time':t,'current':s,'current_probability':str(F(c,len(values))),
    'next':[{'value':z,'probability':str(F(count,c))} for z,count in sorted(nxt.items())],
    'true_row_loss_nats':logrec(H),'hawking_target':hawk,'island_target':island,
    'hawking_tv':str(1-F(nxt.get(hawk,0),c)),'island_tv':str(1-F(nxt.get(island,0),c)),
    'hawking_kl':'zero' if nxt.get(hawk,0)==c else 'infinity',
    'island_kl':'zero' if nxt.get(island,0)==c else 'infinity'})
  cd.append({'time':t,'loss_nats':logrec(loss)})
 curve=[min(n,min(t,n-t+int(quantum))) for t in range(n+1)]
 branch='quantum' if quantum else 'classical';sat=Counter(v['saturation'][branch] for v in trajectories)
 return {'integer_process':integer,'catalog_multiplicity':(1<<k) if quantum else (1<<(1+k)),
  'counts_unit':'schedule_classes; catalog multiplicity cancels after checked spectral invariance',
  'supported_rows':rows,'hidden_schedule_cd_nats':cd,
  'known_instance_cd_nats':[{'time':t,'loss_nats':logrec({})} for t in range(n+1)],
  'tropical_curve':curve,'tropical_count':sum(v==curve for v in values)*factor,
  'saturation_counts':[{'value':s,'count':c*factor} for s,c in sorted(sat.items())],
  'hawking_mismatch_counts':[sum(t in v['mismatches'][branch+'_hawking'] for v in trajectories)*factor for t in range(n)],
  'island_mismatch_counts':[sum(t in v['mismatches'][branch+'_island'] for v in trajectories)*factor for t in range(n)]}

def terminal_vector(A):
 return {'entropy_classical':A['conditioned_classical'][0]['s2_bits'],
  'entropy_classical_averaged':A['averaged_classical'][0]['s2_bits'],
  'entropy_quantum':A['conditioned_quantum'][0]['s2_bits'],
  'entropy_quantum_averaged':A['quantum_purified']['access_s2_bits'],
  'rank_state0':A['rank_state0'],'logical_response_rank':A['logical_response_rank'],
  'descriptive_success':A['descriptive']['success'],'classical_success':A['classical']['success'],
  'coherent_success':A['coherent']['success']}

def emission_case(n,k,order,group,suffix,profiles,pools):
 G=len(group['classes']);Gs=len(suffix['classes']);idc=identity_index(group);cuts=[];term=[]
 gate_index={(g['name'],tuple(g['wires'])):i for i,g in enumerate(group['alphabet'])}
 for i in range(G):
  r=[]
  for c in suffix['classes']:
   mapped=[gate_index[(suffix['alphabet'][g]['name'],tuple(order[1+q] for q in suffix['alphabet'][g]['wires']))] for g in c['word']]
   r.append(walk(group,i,mapped))
  term.append(r)
 for j in range(Gs):assert sorted(r[j] for r in term)==list(range(G))
 full=(1<<n)-1;terminal=terminal_vector(pools.accesses[profiles[0]['access_ids'][full]])
 assert all(terminal_vector(pools.accesses[p['access_ids'][full]])==terminal for p in profiles)
 assert all(terminal[x] for x in ['descriptive_success','classical_success','coherent_success'])
 for t in range(n+1):
  R=order[:t];hole=sorted(set(order[t:]));interiors=[list(x) for b in range(len(hole)+1) for x in combinations(hole,b)]
  cuts.append({'time':t,'radiation':R,'hole':hole,'interiors':interiors,
   'access_masks':[sum(1<<q for q in sorted(set(R)|set(I))) for I in interiors],
   'class_selector':'identity' if t==0 else ('terminal_product' if t==n else 'first_draw')})
 trajectories=[]
 for i in range(G):
  ent={key:[] for key in ['entropy_classical','entropy_classical_averaged','entropy_quantum','entropy_quantum_averaged','rank_state0','logical_response_rank']};budgets=[];buyback=[]
  for cut in cuts:
   t=cut['time'];ci=idc if t==0 else (term[i][0] if t==n else i)
   accesses=[pools.accesses[profiles[ci]['access_ids'][mask]] for mask in cut['access_masks']]
   radmask=sum(1<<q for q in cut['radiation']);A=pools.accesses[profiles[ci]['access_ids'][radmask]]
   assert len({r['s2_bits'] for r in A['conditioned_classical']})==1
   assert len({r['s2_bits'] for r in A['conditioned_quantum']})==1
   assert len({r['s2_bits'] for r in A['averaged_classical']})==1
   for key,val in terminal_vector(A).items():
    if key in ent:ent[key].append(val)
   br={}
   for name in ['descriptive','classical','coherent']:
    succeeds=[j for j,a in enumerate(accesses) if a[name]['success']];assert succeeds
    j=min(succeeds,key=lambda j:(len(cut['interiors'][j]),cut['interiors'][j]));minimum=len(cut['interiors'][j])
    excluded=[I for I,a in zip(cut['interiors'],accesses) if len(I)<minimum]
    assert all(not a[name]['success'] for I,a in zip(cut['interiors'],accesses) if len(I)<minimum)
    br[name]={'minimum':minimum,'witness':cut['interiors'][j],'excluded':excluded}
   budgets.append(br);ledger=[]
   for b in range(len(cut['hole'])+1):
    rows=[(len(a['descriptive']['split_pairs']),I) for I,a in zip(cut['interiors'],accesses) if len(I)==b]
    count,I=min(rows);ledger.append({'b':b,'minimum_split_pairs':count,'witness':I})
   buyback.append(ledger)
  hp={name:next(t for t,b in enumerate(budgets) if b[name]['minimum']==0) for name in ['descriptive','classical','coherent']}
  sat={};mixed={};mismatch={}
  for branch,m in [('classical',0),('quantum',1)]:
   s=ent['entropy_'+branch];sat[branch]=next(t for t,v in enumerate(s) if v>=n-t+m-1)
   mixed[branch]=[t for t,v in enumerate(s) if v==t]
   mismatch[branch+'_hawking']=[t for t in range(n) if s[t+1]!=min(n,s[t]+1)]
   mismatch[branch+'_island']=[t for t in range(n) if s[t+1]!=min(n,min(t+1,n-(t+1)+m))]
  trajectories.append({'first_class':i,**ent,'budgets':budgets,'buyback':buyback,'hp':hp,
   'saturation':sat,'maximal_mixed_cuts':mixed,'mismatches':mismatch})
 laws={'primary_classical':entropy_law(trajectories,'entropy_classical',n,k,False,Gs),
  'primary_quantum':entropy_law(trajectories,'entropy_quantum',n,k,True,Gs),
  'classical_averaged_diagnostic':integer_law([t['entropy_classical_averaged'] for t in trajectories],Gs),
  'quantum_averaged_diagnostic':integer_law([t['entropy_quantum_averaged'] for t in trajectories],Gs),
  'rank_state0':integer_law([t['rank_state0'] for t in trajectories],Gs),
  'logical_response_rank':integer_law([t['logical_response_rank'] for t in trajectories],Gs)}
 for name in ['descriptive','classical','coherent']:
  hpcounts=Counter(t['hp'][name] for t in trajectories)
  laws[name]={'integer_process':integer_law([[b[name]['minimum'] for b in t['budgets']] for t in trajectories],Gs),
   'hp_counts':[{'value':s,'count':c*Gs} for s,c in sorted(hpcounts.items())]}
 same=[]
 for t in range(n+1):
  for branch in ['classical','quantum']:
   for name in ['descriptive','classical','coherent']:
    counts=Counter((v['entropy_'+branch][t],v['budgets'][t][name]['minimum']) for v in trajectories)
    same.append({'time':t,'branch':branch,'criterion':name,'cells':[{'left':a,'right':b,'count':c*Gs} for (a,b),c in sorted(counts.items())]})
 laws['same_time_entropy_recovery']=same;laws['total_unsupported_row_rule']='next_clock_same_entropy; terminal_same_clock_same_entropy'
 sizes=list(range(n,0,-1));counts=[len(group['classes'])] if n==1 else [G,Gs]
 return {'emission_order':order,'draw_law':{'hole_sizes':sizes,'class_counts':counts,
  'coordinate_weights':[str(F(1,c)) for c in counts],'schedule_count':prod(counts),
  'schedule_weight':str(F(1,prod(counts))),'identity_class':idc,
  'law':'independent_product_drawn_once_and_retained_across_clocks'},'cuts':cuts,
  'terminal_class_table':term,'suffix_compression':{'kind':'all_full_access_profiles_have_same_terminal_observables',
   'suffix_hole_size':n-1,'suffix_class_count':Gs,'factor':Gs,'compressed_first_class_count':G,
   'expanded_schedule_count':G*Gs,'terminal_observables':terminal},'trajectories':trajectories,'laws':laws}

def fixture(n,k,groups,pools):
 preps,bases=preparations(n,k);group=groups[n];profiles=[]
 for i,c in enumerate(group['classes']):
  frame=[Pauli(p['x'],p['z'],p['phase']) for p in c['frame']]
  states={key:transport(state,frame,n) for key,state in bases.items()}
  profiles.append({'class_index':i,'access_ids':[pools.acc(source_access(n,k,mask,states,pools)) for mask in range(1<<n)]})
 orders=[[0]] if n==1 else [[0,1],[1,0]]
 return {'name':f'n{n}_m1_k{k}','n':n,'m':1,'k':k,'preparations':preps,'source_profiles':profiles,
  'emission_cases':[emission_case(n,k,o,groups[n],groups[n-1],profiles,pools) for o in orders]}

def controls(groups,fixtures,pools):
 byname={f['name']:f for f in fixtures};g=groups[1];id1=identity_index(g);phaseword=[0,1]*3
 assert walk(g,id1,phaseword)==id1
 short=Counter(g['transitions'][id1]);orbits=[]
 for n in [1,2]:
  f=byname[f'n{n}_m1_k0'];fibers={}
  for p in f['source_profiles']:
   A=pools.accesses[p['access_ids'][(1<<n)-1]];key=A['conditioned_classical'][0]['density']
   fibers.setdefault(key,[]).append(p['class_index'])
  orbits.append({'hole_size':n,'state_fibers':[{'density':h,'classes':cs} for h,cs in sorted(fibers.items())],
   'uniform_group_not_replaced_by_state_weights':True})
 g2=groups[2];id2=identity_index(g2);gateidx={(x['name'],tuple(x['wires'])):i for i,x in enumerate(g2['alphabet'])}
 cx=walk(g2,id2,[gateidx['cx',(0,1)]]);f=byname['n2_m1_k0']
 left=pools.accesses[f['source_profiles'][id2]['access_ids'][1]];right=pools.accesses[f['source_profiles'][cx]['access_ids'][1]]
 zeroL=pools.accesses[f['source_profiles'][id2]['access_ids'][3]]['conditioned_classical'][0]['density']
 zeroR=pools.accesses[f['source_profiles'][cx]['access_ids'][3]]['conditioned_classical'][0]['density'];assert zeroL==zeroR
 assert left['coherent']['success']!=right['coherent']['success']
 collision={'fixture_name':f['name'],'emission_order':[0,1],'left_class':id2,'right_class':cx,'access_mask':1,
  'shared_zero_state_density':zeroL,'left_coherent_success':left['coherent']['success'],'right_coherent_success':right['coherent']['success']}
 twirls=[]
 for f in fixtures:
  full=(1<<f['n'])-1;accesses=[pools.accesses[p['access_ids'][full]] for p in f['source_profiles']];avg=[]
  for d in range(2):
   avg.append({'diary':d,'density':pools.mat(average([pools.matrices[A['averaged_classical'][d]['density']] for A in accesses]))})
  Q=average([pools.matrices[A['quantum_purified']['ref_access_density']] for A in accesses])
  R=pools.matrices[accesses[0]['quantum_purified']['ref_density']]
  P=average([pools.matrices[A['quantum_purified']['access_density']] for A in accesses]);RP=tensor_low(R,P)
  allzero=all(all(t['budgets'][-1][name]['minimum']==0 for name in ['descriptive','classical','coherent']) for c in f['emission_cases'] for t in c['trajectories'])
  assert avg[0]['density']==avg[1]['density'] and Q==RP and allzero
  twirls.append({'fixture_name':f['name'],'averaged_classical':avg,'averaged_quantum_ref_physical':pools.mat(Q),
   'ref_product_physical':pools.mat(RP),'classical_diaries_equal':True,'quantum_ref_decoupled':True,
   'all_known_instance_terminal_budgets_zero':allzero})
 f=byname['n2_m1_k1'];czword=[gateidx['h',(1,)],gateidx['cx',(0,1)],gateidx['h',(1,)]];cz=walk(g2,id2,czword)
 _,bases=preparations(2,1);frame=[Pauli(p['x'],p['z'],p['phase']) for p in g2['classes'][cz]['frame']]
 Q=transport(bases['quantum_purified_formation',None,None],frame,2)
 RH=density(Q,[2,1])[0];R=density(Q,[2])[0];H=density(Q,[1])[0];RHprod=tensor_low(R,H)
 RC=density(Q,[2,1,3])[0];C=density(Q,[1,3])[0];RCprod=tensor_low(R,C)
 assert RH==RHprod and RC!=RCprod
 bell=matrix(2,2,[(int(i in [0,3] and j in [0,3]),0) for i in range(4) for j in range(4)])
 corrections=[]
 for formation in range(2):
  Qf=transport(bases['quantum_conditioned',None,formation],frame,2)
  word=[gateidx['s',(0,)]]*(2*formation)
  for w in word:
   gate=g2['alphabet'][w];Qf.gate(gate['name'],*gate['wires'])
  corrected=density(Qf,[2,0])[0];assert corrected==bell
  corrections.append({'formation':formation,'word':word,'corrected_ref_access':pools.mat(corrected)})
 ef={'fixture_name':f['name'],'class_index':cz,'word':czword,'access_mask':1,
  'ref_hole_density':pools.mat(RH),'ref_product_hole_density':pools.mat(RHprod),
  'ref_hole_ef_density':pools.mat(RC),'ref_product_hole_ef_density':pools.mat(RCprod),
  'conditioned_corrections':corrections,'bell_target':pools.mat(bell),
  'hole_only_decoupled':True,'full_complement_decoupled':False}
 hidden=[]
 for f in fixtures:
  if f['n']!=2:continue
  for case in f['emission_cases']:
   for branch in ['classical','quantum']:
    law=case['laws']['primary_'+branch];row=next(r for r in law['supported_rows'] if r['time']==0)
    counts=case['laws']['primary_'+branch]['integer_process']['marginals'][1]['cells']
    assert len(counts)>1 and row['true_row_loss_nats']['prime_coefficients']
    hidden.append({'fixture_name':f['name'],'emission_order':case['emission_order'],'branch':branch,'time':0,
     'next_counts':counts,'true_row_loss_nats':row['true_row_loss_nats'],'known_instance_loss_nats':logrec({})})
 return {'projective_phase':{'hole_size':1,'word':phaseword,'identity_class':id1,'central_phase_power8':1,
  'omitted_from_uniform_class_multiplicity':True},'short_uniform_words':{'hole_size':1,'word_length':1,
  'word_count':len(g['alphabet']),'class_counts':[{'value':i,'count':c} for i,c in sorted(short.items())],
  'uniform_class_weight':g['uniform_class_weight'],'uniform_on_complete_group':False},'state_orbit_fibers':orbits,
  'same_state_different_recovery':collision,'unknown_schedule_twirl':twirls,'formation_ef':ef,
  'hidden_schedule_positive_cd':hidden}

def produce():
 groups=[make_group(h) for h in range(3)];pools=Pools();fixtures=[fixture(n,k,groups,pools) for n,k in [(1,0),(2,0),(2,1)]]
 cs=controls(groups,fixtures,pools);contract=json.loads((B/'P92_UNIFORM_CLIFFORD_SCHEMA_CONTRACT.json').read_text())
 paths=contract['expected_metadata_source_paths'];metadata={
  'producer':str(Path(__file__).relative_to(ROOT)),'producer_sha256':sha(Path(__file__)),
  'protocol':'review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.md','protocol_sha256':sha(B/'P92_UNIFORM_CLIFFORD_PROTOCOL.md'),
  'protocol_manifest':'review/exploration/P92_UNIFORM_CLIFFORD_PROTOCOL.json','protocol_manifest_sha256':sha(B/'P92_UNIFORM_CLIFFORD_PROTOCOL.json'),
  'schema_addon':'review/exploration/P92_UNIFORM_CLIFFORD_SCHEMA.json','schema_addon_sha256':sha(B/'P92_UNIFORM_CLIFFORD_SCHEMA.json'),
  'schema_notes':'review/exploration/P92_UNIFORM_CLIFFORD_SCHEMA_NOTES.md','schema_notes_sha256':sha(B/'P92_UNIFORM_CLIFFORD_SCHEMA_NOTES.md'),
  'source_hashes':{p:sha(ROOT/p) for p in paths},'allowed_reuse':[{
   'path':'src/six_birds_bh/stabilizer.py','sha256':sha(ROOT/'src/six_birds_bh/stabilizer.py'),
   'declarations':['Pauli','StabilizerState','binary_rank'],'mode':'read_only_numerical_import',
   'changes':'none; producer constructs original sources and projectors independently of old ensemble/recovery producers'}],
  'numerical_engine':'signed_pauli_group_and_exact_dyadic_source_projectors',
  'model_phase':'exact_finite_computation; independent_audit_and_formal_normalizer_identification_separate'}
 scope={k:False for k in ['Lean_census_theorem_claim','all_n_uniform_sampler','general_A4_complete',
  'general_P2_rank_distribution_complete','general_python_interpreter_proof','native_runtime_optimality',
  'all_known_schedules_share_one_unknown_schedule_decoder','hidden_schedule_true_law_loss_assumed_zero',
  'state_orbit_measure_substituted','physical_Hawking_or_gravity_claim','full_goal_complete']}
 scope.update({k:True for k in ['tiny_n_le_two_only','known_and_hidden_schedule_hosts_distinct',
  'independent_per_step_uniform_projective_draws','formation_purifier_inaccessible','mandatory_terminal_absorption']})
 return {'schema':'p92-tiny-primary-projective-clifford-v1','metadata':metadata,'groups':groups,
  'matrix_pool':pools.matrices,'access_pool':pools.accesses,'fixtures':fixtures,'controls':cs,'scope':scope}

