#!/usr/bin/env python3
"""Original-source finite corroboration of paid multi-ancilla native words.

Uses the frozen P54 Gaussian-integer primitives/tableau and dense-column engine
with explicit provenance. The additional sparse forward-ket propagation and
bucket partial trace are independent implementations, not a second scalar
arithmetic engine or independent agent audit. No Lean build or all-n claim.
Physical numbering is little endian; Ref and E_F follow the physical wires;
new paid controls follow BOTH inaccessible source registers.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json
ROOT=Path(__file__).resolve().parents[2]
from six_birds_bh import partial_cut_arithmetic as a
P=a.P;ZERO=a.ZERO;ONE=a.ONE

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def lab(p):return dict(phase_index=p.r,x_mask=p.x,z_mask=p.z)
def label_on(p,ws):return P(p.r,sum(((p.x>>j)&1)<<w for j,w in enumerate(ws)),sum(((p.z>>j)&1)<<w for j,w in enumerate(ws)))
def ket(v,h,n):return dict(qubits=n,hadamard_denominator_power=h,numerator=[[i,*z] for i,z in sorted(v.items()) if z!=ZERO])
def dense(v,n):return [v.get(i,ZERO) for i in range(1<<n)]

def sparse_run(v,word,h=0):
    v=dict(v)
    for name,q,*tail in word:
        u={}
        def put(i,z):
            zz=a.add(u.get(i,ZERO),z)
            if zz!=ZERO:u[i]=zz
            elif i in u:del u[i]
        for i,z in v.items():
            bit=(i>>q)&1
            if name=='cx':put(i^((1<<tail[0]) if bit else 0),z)
            elif name=='h':
                put(i&~(1<<q),z);put(i|(1<<q),a.neg(z) if bit else z)
            elif name=='x':put(i^(1<<q),z)
            elif name in ['s','sdg','z']:put(i,a.iphase(z,{'s':1,'sdg':3,'z':2}[name]) if bit else z)
            else:raise ValueError(name)
        v=u;h+=name=='h'
    return v,h

def run_checked(v,word,h,n):
    out,hh=sparse_run(v,word,h)
    dv,dh=a.apply_word(dense(v,n),word)
    assert dense(out,n)==dv and hh==h+dh
    assert sum(x*x+y*y for x,y in out.values())==1<<hh
    return out,hh

def partial(v,h,ws,n):
    other=[i for i in range(n) if i not in ws];buckets={}
    pack=lambda i,ss:sum(((i>>q)&1)<<j for j,q in enumerate(ss))
    for i,z in v.items():buckets.setdefault(pack(i,other),{})[pack(i,ws)]=z
    mat={}
    for cell in buckets.values():
        for i,z in cell.items():
            for j,w in cell.items():mat[i,j]=a.add(mat.get((i,j),ZERO),a.mul(z,a.conj(w)))
    # Independently implemented frozen dense complement-sum partial trace.
    check=a.reduced(dense(v,n),ws,n)
    dim=1<<len(ws)
    assert all(mat.get((i,j),ZERO)==check[i][j] for i,j in product(range(dim),repeat=2))
    return [[(F(mat.get((i,j),ZERO)[0],1<<h),F(mat.get((i,j),ZERO)[1],1<<h)) for j in range(dim)] for i in range(dim)]

def encmat(m):return [[[str(x),str(y)] for x,y in row] for row in m]
def bell_target(k):
    v,h=run_checked({0:ONE},[g for j in range(k) for g in [('h',j),('cx',j,k+j)]],0,2*k)
    return partial(v,h,list(range(2*k)),2*k)

def fidelity(m,k):
    d=1<<k
    return sum(m[i+(i<<k)][j+(j<<k)][0] for i,j in product(range(d),repeat=2))/d

def initial(n,k,f,conditioned=None,diary=None):
    # Reference-less classical catalogue or actual Bell-Ref source.
    word=[]
    if diary is None:
        for j in range(k):word += [('h',n+j),('cx',n+j,j)]
        base=n+k
    else:base=n
    if conditioned is None:
        for j in range(f):word += [('h',base+j),('cx',base+j,k+j)]
        total=base+f
    else:total=base
    index=(diary or 0) | ((conditioned or 0)<<k)
    v,h=run_checked({index:ONE},word,0,total)
    return v,h,total,word

def cp(p,r,control,reverse=False,drop_phase=False):
    word=[] if drop_phase or p.r==0 else [({1:'s',2:'z',3:'sdg'}[p.r],control)]
    for q in range(r):
        zz=[('h',q),('cx',control,q),('h',q)] if p.z>>q&1 else []
        xx=[('cx',control,q)] if p.x>>q&1 else []
        word+=xx+zz if reverse else zz+xx
    return word

def swapword(xs,zs,r,reuse=False,reverse=False,wrong_phase=False):
    out=[]
    for j,(x,z) in enumerate(zip(xs,zs)):
        c=r if reuse else r+j
        if wrong_phase and j==0:x=P((x.r+2)%4,x.x,x.z)
        xp=cp(x,r,c,reverse);zp=cp(z,r,c,reverse)
        out+=xp+[('h',c)]+zp+[('h',c)]+xp
    return out

def classicalword(zs,r):
    return [g for j,p in enumerate(zs) for g in [('h',r+j),*cp(p,r,r+j),('h',r+j)]]

def legal(n,word,order):
    assert sorted(order)==list(range(n));active=set(range(n));steps=[]
    for i,emitted in enumerate(order):
        gs=word if i==0 else []
        assert all(set(g[1:])<=active for g in gs)
        steps.append(dict(emitted=emitted,gates=gs));active.remove(emitted)
    return steps

def enumerate_clean(initial_pauli,word,observed,n,k,f,allow_formation=False):
    blank=list(range(k+f,n));permitted=blank+(list(range(k,k+f)) if allow_formation else [])
    rows=[];selected=None;outside=sum(1<<q for q in range(n) if q not in observed)
    for mask in range(1<<len(permitted)):
        corr=P(0,0,sum(1<<q for j,q in enumerate(permitted) if mask>>j&1))
        corrected=a.pmul(initial_pauli,corr);transport=a.after(corrected,word)
        a.native_intertwines(n,word,corrected,transport)
        supported=not ((transport.x|transport.z)&outside)
        row=dict(mask=mask,initial_correction=lab(corr),initial_corrected=lab(corrected),transported=lab(transport),supported=supported)
        rows.append(row)
        if selected is None and supported:selected=(a.restrict(transport,observed),mask,transport)
    return selected,rows

def decoupling_witness(v,h,n,k,f,observed):
    complement=[q for q in range(n) if q not in observed]+list(range(n+k,n+k+f))
    m=partial(v,h,list(range(n,n+k))+complement,n+k+f);dr=1<<k;dc=1<<len(complement)
    for r,s,c,d in product(range(dr),range(dr),range(dc),range(dc)):
        actual=m[r+(c<<k)][s+(d<<k)]
        marginal=tuple(sum(m[t+(c<<k)][t+(d<<k)][part] for t in range(dr)) for part in range(2))
        expected=tuple(x/dr for x in marginal) if r==s else (F(0),F(0))
        if actual!=expected:return dict(reference_complement_order=list(range(n,n+k))+complement,entry=[r+(c<<k),s+(d<<k)],actual=list(map(str,actual)),required_product=list(map(str,expected)))
    return None

def pauli_action(v,p):
    return {i^p.x:a.iphase(z,p.r+2*(i&p.z).bit_count()) for i,z in v.items()}

def quantum_run(case,localword,conditioned=None,output_permutation=None):
    n,k,f=case['n'],case['k'],case['f'];obs=case['observed'];r=len(obs)
    v,h,total,prep=initial(n,k,f,conditioned=conditioned)
    v,h=run_checked(v,case['word'],h,total);source=ket(v,h,total)
    inaccessible=list(range(n,n+k))+(list(range(n+k,n+k+f)) if conditioned is None else [])
    before_external=partial(v,h,inaccessible,total)
    mapping=obs+list(range(total,total+k));globalword=a.source_word_on(localword,mapping)
    assert all(set(g[1:])<=set(obs+list(range(total,total+k))) for g in globalword)
    out,hh=run_checked(v,globalword,h,total+k)
    perm=list(range(k)) if output_permutation is None else output_permutation
    selected=list(range(n,n+k))+[total+i for i in perm]
    marginal=partial(out,hh,selected,total+k)
    after_external=partial(out,hh,inaccessible,total+k)
    assert after_external==before_external
    return dict(fresh_zero_controls=list(range(total,total+k)),output_wire_chart=[[total+i,j] for j,i in enumerate(perm)],untouched_Ref_EF_order=inaccessible,Ref_EF_marginal_before=encmat(before_external),Ref_EF_marginal_after=encmat(after_external),conditioned_formation=conditioned,initial_preparation=prep,original_full_source=source,global_decoder_word=globalword,full_output=ket(out,hh,total+k),retained_marginal_order=selected,Ref_fresh_output_marginal=encmat(marginal),bell_fidelity=str(fidelity(marginal,k)),matches_Bell=(marginal==bell_target(k))),marginal

def class_runs(case,zs):
    n,k,f=case['n'],case['k'],case['f'];obs=case['observed'];r=len(obs);word=classicalword(zs,r);rows=[]
    assert len(word)<=k*(4*r+3)
    for j,z in enumerate(zs):
        # Exact ALL-column kickback relation, including the fresh +Z factor.
        inp=a.pmul(z,P(0,0,1<<(r+j)))
        a.native_intertwines(r+k,word,inp,P(0,0,1<<(r+j)))
    for d,ff in product(range(1<<k),range(1<<f)):
        v,h,total,prep=initial(n,k,f,conditioned=ff,diary=d);v,h=run_checked(v,case['word'],h,total)
        globalword=a.source_word_on(word,obs+list(range(total,total+k)))
        out,hh=run_checked(v,globalword,h,total+k)
        raw={};law={}
        for i,(x,y) in out.items():
            mass=F(x*x+y*y,1<<hh)
            rb=sum(((i>>q)&1)<<j for j,q in enumerate(obs+list(range(total,total+k))))
            result=sum(((i>>(total+j))&1)<<j for j in range(k))
            raw[rb]=raw.get(rb,F(0))+mass;law[result]=law.get(result,F(0))+mass
        assert law=={d:F(1)}
        rows.append(dict(diary=d,formation=ff,full_output=ket(out,hh,total+k),raw_full_Z_law=[[i,str(q)] for i,q in sorted(raw.items())],decoded_fresh_Z_law=[[i,str(q)] for i,q in sorted(law.items())]))
    return dict(local_word=word,rows=rows,paid_fresh_controls=k,gate_count=len(word),gate_depth=len(word),measurement_rounds=int(r+k>0),total_instruction_depth=len(word)+int(r+k>0),upper_gate_bound=k*(4*r+3),unrestricted_classical_processing=True)

def evaluate(case):
    n,k,f=case['n'],case['k'],case['f'];obs=case['observed'];r=len(obs)
    assert obs==case['order'][:case['cut']]
    schedules=legal(n,case['word'],case['order'])
    frame=[];xs=[];zs=[]
    for j in range(k):
        axis=[]
        for name,p in [('X',P(0,1<<j,0)),('Z',P(0,0,1<<j))]:
            found,enum=enumerate_clean(p,case['word'],obs,n,k,f)
            axis.append(dict(axis=name,correction_candidates=enum,selected=None if found is None else dict(restricted=lab(found[0]),mask=found[1])))
            (xs if name=='X' else zs).append(None if found is None else found[0])
        frame.append(dict(logical=j,axes=axis))
    coherent=all(p is not None for p in xs+zs);classical=all(p is not None for p in zs)
    v,h,total,prep=initial(n,k,f);v,h=run_checked(v,case['word'],h,total)
    witness=decoupling_witness(v,h,n,k,f,obs)
    assert coherent==(witness is None)
    row=dict(name=case['name'],n=n,diary_wires=k,formation_wires=f,blank_wires=list(range(k+f,n)),source_word=case['word'],emission_order=case['order'],cut=case['cut'],radiation_order=obs,hole=[q for q in range(n) if q not in obs],legal_schedule=schedules,frame=frame,cleaning_uses_only_INITIAL_blank_Z=True,quantum_frame_exists=coherent,classical_Z_frame_exists=classical,actual_decoupling_witness=witness)
    if classical:row['classical']=class_runs(case,zs)
    if coherent:
        assert all(a.hermitian(p) for p in xs+zs)
        assert all(a.symp(xs[i],xs[j])==a.symp(zs[i],zs[j])==0 and a.symp(xs[i],zs[j])==(i==j) for i,j in product(range(k),repeat=2))
        # Original signed Ref/frame +1 relations on the full purified source.
        for j,(x,z) in enumerate(zip(xs,zs)):
            for axis,p in [('X',x),('Z',z)]:
                physical=label_on(p,obs)
                ref=P(0,1<<(n+j),0) if axis=='X' else P(0,0,1<<(n+j))
                assert pauli_action(v,a.pmul(ref,physical))==v
        word=swapword(xs,zs,r)
        for j,(x,z) in enumerate(zip(xs,zs)):
            a.native_intertwines(r+k,word,x,P(0,1<<(r+j),0));a.native_intertwines(r+k,word,z,P(0,0,1<<(r+j)))
        runs=[]
        for ff in [None]+list(range(1<<f)):
            out,_=quantum_run(case,word,ff);assert out['matches_Bell'];runs.append(out)
        row['quantum']=dict(local_word=word,paid_fresh_controls=k,gate_count=len(word),gate_depth=len(word),total_instruction_depth=len(word),measurement_rounds=0,T_count=0,upper_gate_bound=k*(12*r+5),same_word_all_conditioned_formation=True,runs=runs)
        assert len(word)<=k*(12*r+5)
    return row,xs,zs

def original_cases():
    swap=[('cx',0,3),('cx',3,0),('cx',0,3)]
    cz=[('h',3),('cx',0,3),('h',3)]
    # ALL gates precede first emission: these are future-radiation wires here.
    mix=[('s',3),('cx',3,1),('h',1)]
    base=dict(n=4,k=2,f=1,word=swap+cz+mix,order=[3,1,2,0])
    return [dict(name='empty_diary_empty_radiation',n=2,k=0,f=1,word=[],order=[1,0],cut=0,observed=[]),
      dict(name='one_diary_blank_correction',n=3,k=1,f=1,word=[('cx',0,2),('cx',2,0),('cx',0,2),('h',2),('cx',0,2),('h',2),('s',2)],order=[2,1,0],cut=1,observed=[2]),
      dict(base,name='two_diary_nonlocal_cut2',cut=2,observed=[3,1]),dict(base,name='two_diary_formation_access_cut3',cut=3,observed=[3,1,2]),
      dict(base,name='too_early_cut1',cut=1,observed=[3]),
      dict(name='unknown_formation_CZ',n=2,k=1,f=1,word=[('h',1),('cx',0,1),('h',1)],order=[0,1],cut=1,observed=[0])]

def negative_controls(cases,frames):
    main=cases[2];xs,zs=frames[2];r=len(main['observed']);k=main['k']
    controls=[]
    for name,word in [('wrong_signed_global_phase',swapword(xs,zs,r,wrong_phase=True)),('wrong_CZ_CX_chronology',swapword(xs,zs,r,reverse=True)),('reuse_one_control_for_two_outputs',swapword(xs,zs,r,reuse=True))]:
        run,_=quantum_run(main,word);assert not run['matches_Bell'];controls.append(dict(name=name,local_word=word,result=run))
    run,_=quantum_run(main,swapword(xs,zs,r),output_permutation=[1,0]);assert not run['matches_Bell'];controls.append(dict(name='incorrect_output_wire_chart',result=run))
    allowed=set(main['observed']+[7,8])
    for name,g in [('hole_gate_rejected',('h',0)),('formation_purifier_gate_rejected',('cx',6,7))]:
        assert not set(g[1:])<=allowed
        controls.append(dict(name=name,forged_gate=g,allowed_physical_and_fresh_wires=sorted(allowed),rejected_by_wire_scope=True))
    bad=cases[-1];found,enum=enumerate_clean(P(0,1,0),bad['word'],bad['observed'],2,1,1,allow_formation=True)
    assert found is not None and found[1]!=0
    z=a.restrict(a.after(P(0,0,1),bad['word']),bad['observed']);word=swapword([found[0]],[z],1)
    run,_=quantum_run(bad,word);assert not run['matches_Bell']
    controls.append(dict(name='formation_Z_is_NOT_blank_correction',forbidden_candidate_enumeration=enum,illegal_word=word,uniform_source_result=run))
    conditional=[]
    for ff in [None,0,1]:
        v,h,total,prep=initial(2,1,1,conditioned=ff);v,h=run_checked(v,bad['word'],h,total)
        marginal=partial(v,h,[2,0],total)
        conditional.append(dict(formation=ff,Ref_diary_marginal=encmat(marginal),identity_decoder_Bell_fidelity=str(fidelity(marginal,1))))
    assert [q['identity_decoder_Bell_fidelity'] for q in conditional]==['1/2','1','0']
    controls.append(dict(name='dropping_unknown_formation_changes_predicate',runs=conditional,conditioned_zero_success_does_not_imply_uniform_success=True))
    return controls

def produce():
    cases=original_cases();rows=[];frames=[]
    for c in cases:
        row,xs,zs=evaluate(c);rows.append(row);frames.append((xs,zs))
    assert rows[1]['frame'][0]['axes'][0]['selected']['mask']==1
    assert rows[2]['frame'][0]['axes'][0]['selected']['mask']==1
    assert not rows[4]['quantum_frame_exists'] and not rows[5]['quantum_frame_exists']
    refs=['review/exploration/P54_PARTIAL_CUT_COMPILER.py','review/exploration/P58_CONTROLLED_PAULI_MODELS.py','review/exploration/P58_CONTROLLED_PAULI_SWAP.lean']
    return dict(schema='p62-original-multi-ancilla-source-exploration-v1',cases=rows,controls=negative_controls(cases,frames),scope=dict(finite_original_source_fixtures=True,all_n_proof_from_enumeration=False,native_QuantumCode_Lean_bridge_claim=False,optimality_claim=False,formation_Z_corrections_allowed=False,Hole_or_EF_decoder_gates_allowed=False,gate_alphabet='owned native OneGate H,S,Sdg,X,Z plus CX; primitiveZ/Sdg price retained',free_classical_processing=True),metadata=dict(producer_sha256=sha(__file__),references={p:sha(ROOT/p) for p in refs},arithmetic_reuse='imports frozen P54 Gaussian-integer scalar primitives, signed-tableau transport and dense native-column/reduced-state engine; no second scalar arithmetic engine claimed',independent_algorithms='new sparse forward propagation/bucket partial trace versus reused dense native-column/complement-sum propagation; controlled-word construction follows frozen P58 chronology',source_clock='all formation word gates act on full hole before first emission; future radiation wires are not gated after emission',compiler_invocations=0))


# P73 metadata-only ownership adapter. Original numerical functions above are unchanged.
_RAW_PRODUCE=produce
def produce_owned():
    data=_RAW_PRODUCE()
    refs=dict(data['metadata']['references'])
    del refs['review/exploration/P54_PARTIAL_CUT_COMPILER.py']
    refs['src/six_birds_bh/partial_cut_arithmetic.py']=sha(ROOT/'src/six_birds_bh/partial_cut_arithmetic.py')
    data['metadata']['references']=refs
    data['metadata']['arithmetic_reuse']='imports owned partial_cut_arithmetic copied byte-exactly from frozen P54 Gaussian-integer scalar/tableau/dense-column engine; no second scalar arithmetic engine claimed'
    return data
produce=produce_owned
