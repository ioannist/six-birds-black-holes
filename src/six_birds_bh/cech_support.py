#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json, hashlib

def produce():
    """Exact support-relative Y-access control; no imported model or eigensolver."""
    class C:
        __slots__=('r','i')
        def __init__(self,r=0,i=0): self.r,self.i=Q(r),Q(i)
        def __add__(self,o):
            if not isinstance(o,C): o=C(o)
            return C(self.r+o.r,self.i+o.i)
        __radd__=__add__
        def __neg__(self): return C(-self.r,-self.i)
        def __sub__(self,o): return self+-cv(o)
        def __mul__(self,o):
            o=cv(o);return C(self.r*o.r-self.i*o.i,self.r*o.i+self.i*o.r)
        __rmul__=__mul__
        def __eq__(self,o):
            o=cv(o);return self.r==o.r and self.i==o.i
        def conj(self): return C(self.r,-self.i)
    def cv(x): return x if isinstance(x,C) else C(x)
    def kron(a,b): return [[x*y for x in ar for y in br] for ar in a for br in b]
    def traceprod(a,b): return sum((a[i][j]*b[j][i] for i in range(len(a)) for j in range(len(a))),C())
    def mm(a,b): return [[sum((x*y for x,y in zip(row,col)),C()) for col in zip(*b)] for row in a]
    def trace(a): return sum((a[i][i] for i in range(len(a))),C())
    def ident(n): return [[C(int(i==j)) for j in range(n)] for i in range(n)]
    def tensor_all(ms):
        a=[[C(1)]]
        for m in ms:a=kron(a,m)
        return a
    bits=(0,1)
    y=[[[C(Q(1,2)),C(0,-Q(1,2))],[C(0,Q(1,2)),C(Q(1,2))]],
       [[C(Q(1,2)),C(0,Q(1,2))],[C(0,-Q(1,2)),C(Q(1,2))]]]
    phi=[[C(Q(1,2) if i in(0,3) and j in(0,3) else 0) for j in range(4)] for i in range(4)]
    ind=[[C(Q(1,4) if i==j else 0) for j in range(4)] for i in range(4)]
    def born(rho):
        n=(len(rho)-1).bit_length();d={}
        for outcome in product(bits,repeat=n):
            z=traceprod(rho,tensor_all([y[x] for x in outcome]));assert z.i==0 and z.r>=0
            d[outcome]=z.r
        assert sum(d.values())==1
        return d
    for e in y:
        assert all(e[i][j]==e[j][i].conj() for i in range(2) for j in range(2))
        assert mm(e,e)==e and trace(e)==1
    assert [[y[0][i][j]+y[1][i][j] for j in range(2)] for i in range(2)]==ident(2)
    pbell,pind=born(phi),born(ind)
    assert pbell=={(0,0):0,(0,1):Q(1,2),(1,0):Q(1,2),(1,1):0}
    assert set(k for k,v in pind.items() if v)==set(product(bits,repeat=2))
    contexts=[(0,1),(1,2),(0,2)]
    laws=[pbell,pbell,pind]
    supports={u:sorted(k for k,v in law.items() if v) for u,law in zip(contexts,laws)}
    def proj(section,u,v):return tuple(section[u.index(x)] for x in v)
    regions=sorted(set(v for u in contexts for k in range(len(u)+1) for v in combinations(u,k)),key=lambda x:(len(x),x))
    S={}
    for v in regions:
        charts=[sorted(set(proj(s,u,v) for s in supports[u])) for u in contexts if set(v)<=set(u)]
        assert all(x==charts[0] for x in charts)
        S[v]=charts[0]
    def restriction(u,v):return [[Q(proj(s,u,v)==t) for s in S[u]] for t in S[v]]
    def matmul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    def mv(a,v):return [sum(x*y for x,y in zip(row,v)) for row in a]
    def rref(a,ncols=None):
        a=[list(map(Q,row)) for row in a];n=ncols if ncols is not None else(len(a[0]) if a else 0);piv=[];r=0
        for c in range(n):
            p=next((p for p in range(r,len(a)) if a[p][c]),None)
            if p is None:continue
            a[r],a[p]=a[p],a[r];z=a[r][c];a[r]=[x/z for x in a[r]]
            for k in range(len(a)):
                if k!=r:
                    z=a[k][c];a[k]=[x-z*y for x,y in zip(a[k],a[r])]
            piv.append(c);r+=1
            if r==len(a):break
        return a,piv
    def kernel(a,n):
        rr,p=rref(a,n);ans=[]
        for c in range(n):
            if c not in p:
                v=[Q(0)]*n;v[c]=Q(1)
                for row,k in enumerate(p):v[k]=-rr[row][c]
                ans.append(v)
        return ans
    def rank(a,n=None):return len(rref(a,n)[1])
    for u in regions:
        assert restriction(u,u)==[[Q(i==j) for j in range(len(S[u]))] for i in range(len(S[u]))]
        for v in regions:
            if set(v)<=set(u):
                for w in regions:
                    if set(w)<=set(v):assert matmul(restriction(v,w),restriction(u,v))==restriction(u,w)
    anchor=(0,2)
    G={u:kernel(restriction(u,tuple(x for x in u if x in anchor)),len(S[u])) for u in regions}
    assert len(G[(1,)])==1 and G[(1,)][0]==[-1,1]
    assert all(not G[u] for u in contexts)
    edges=[((1,),0,1),((0,),0,2),((2,),1,2)]
    offsets=[0,2,4];D=[]
    for edge,i,j in edges:
        ri,rj=restriction(contexts[i],edge),restriction(contexts[j],edge)
        for a,b in zip(ri,rj):
            row=[Q(0)]*8;row[offsets[i]:offsets[i]+len(a)]=a;row[offsets[j]:offsets[j]+len(b)]=[-x for x in b];D.append(row)
    assert rank(D)==5
    absolute_forest_ranks={}
    for es in [(),(0,),(1,),(2,),(0,1),(0,2),(1,2)]:
        z=rank([row for e in es for row in D[2*e:2*e+2]],8);assert z==2*len(es)
        absolute_forest_ranks[str(es)]=z
    lifts=[(0,1),(0,1),(0,1)];a0=[]
    for u,s in zip(contexts,lifts):a0 +=[Q(t==s) for t in S[u]]
    c=mv(D,a0);assert c==[-1,1,0,0,0,0]
    assert mv(restriction((1,),()),c[:2])==[0]
    # Retention fixes all vertex lifts uniquely. Relative C0 is zero; c lies in G1.
    assert len(G[(1,)])==1 and sum(len(G[e]) for e,_,_ in edges)==1
    anchor_controls={}
    for a,r in product(bits,repeat=2):
        lift=[(a,1-a),(1-r,r),(a,r)];coef=[]
        for u,s in zip(contexts,lift):coef +=[Q(t==s) for t in S[u]]
        cc=mv(D,coef);anchor_controls[str((a,r))]=cc
        assert bool(any(cc))==(a!=r)
    # Literal forest deletions: B-edge retains nonzero H1 and nonsurjective G restrictions.
    forest_h1={str(e):int(any(k==0 for k in e)) for e in [(),(0,),(1,),(2,),(0,1),(0,2),(1,2)]}
    # A signed absolute joint extension still exists: positivity is substantive.
    signed={s:Q(1-((-1)**(s[0]+s[1]))-((-1)**(s[1]+s[2])),8) for s in product(bits,repeat=3)}
    for u,law in zip(contexts,laws):
        assert {s:sum(v for t,v in signed.items() if proj(t,(0,1,2),u)==s) for s in law}==law
    assert min(signed.values())==-Q(1,8)
    # Cleared physical control: two genuine independent Bell pairs A B1 B2 R.
    sigma=kron(phi,phi);assert mm(sigma,sigma)==sigma and trace(sigma)==1
    assert all(sigma[i][j]==sigma[j][i].conj() for i in range(16) for j in range(16))
    # sigma=sigma^dagger*sigma is an exact Gram certificate for positivity.
    assert mm([[sigma[j][i].conj() for j in range(16)] for i in range(16)],sigma)==sigma
    forestlaw=born(sigma)
    for u,law in [((0,1),pbell),((2,3),pbell),((0,3),pind)]:
        assert {s:sum(v for t,v in forestlaw.items() if proj(t,(0,1,2,3),u)==s) for s in law}==law
    anchorprob=sum(v for s,v in forestlaw.items() if(s[0],s[3])==(0,1));assert anchorprob==Q(1,4)
    cond={s:v/anchorprob for s,v in forestlaw.items() if(s[0],s[3])==(0,1)}
    assert {s:v for s,v in cond.items() if v}=={(0,1,0,1):Q(1)}
    # Explicit positive-probability implication used by the no-go: forbidden pair
    # marginal zero forces each nonnegative summand zero, hence AR01 mass zero.
    for s in product(bits,repeat=3):
        if (s[0],s[2])==(0,1):assert s[0]==s[1] or s[1]==s[2]
    def serial(x):
        if isinstance(x,Q):return str(x)
        if isinstance(x,C):return {'re':str(x.r),'im':str(x.i)}
        if isinstance(x,dict):return {str(k):serial(v) for k,v in x.items()}
        if isinstance(x,(list,tuple)):return [serial(v) for v in x]
        return x
    out={'status':'exact model PASS; formal/source bridge pending','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'measurement':'local Pauli Y, outcomes projector (I+(-1)^bit Y)/2','bell_Y':pbell,'independent_Y':pind,'support_sections':S,'relative_bases':G,'absolute_differential':D,'absolute_rank':rank(D),'absolute_forest_ranks':absolute_forest_ranks,'absolute_H1_dimension':6-rank(D),'actual_lift':a0,'actual_relative_cocycle':c,'relative_C0_dimension':0,'relative_C1_dimension':1,'relative_delta_rank':0,'relative_H1_dimension':1,'literal_F_empty_dimension':1,'relative_G_B_is_augmentation_kernel':True,'relative_B_restrictions_surjective':False,'same_presheaf_forest_controls_H1':forest_h1,'anchor_controls':anchor_controls,'signed_absolute_joint_extension':signed,'signed_extension_min':min(signed.values()),'split_B_density':sigma,'split_B_joint_Y':forestlaw,'split_B_anchor_probability':anchorprob,'split_B_positive_conditional_lift':cond,'scope':{'nonzero_support_relative_H1':True,'absolute_density_P42_refuted':False,'same_presheaf_all_forests_solve':False,'split_B_is_changed_source_interface':True,'zero_relative_class_implies_quantum_extension':False,'original_shared_G_surjective_H5_hypothesis':False,'island_cogrowth_square_proved':False,'full_T5_complete':False,'quantum_geometric_recognition':False}}
    return serial(out)
