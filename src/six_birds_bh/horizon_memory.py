"""Exact finite open memory interfaces and native three-pass CNOT dilations.

All circuits are source independent. Sparse amplitudes avoid exponential dense
operators; the new record is retained in the dilation and explicitly traced.
"""
from collections import defaultdict
from itertools import product
import sympy as sp
from .recovery import scalar

ID=(0,1,2,3)
R=(0,1,1,1)
A=(0,2,1,3)
B=(0,1,3,2)
CLASSES=['flat','inert','aperiodicActive','transientlyGroupBearing','kernelCoherent']
SCOPE=dict(catalog='four one-hot diary labels; fixed sector cut',
    preparations='one common legal sector-copy schedule per interface; classical original sources',
    controls='open local hole controls at the SAME cut, with four NEW zero record wires traced',
    old_radiation='untouched; complete old-radiation/reference densities compared',
    future='after traced controls, fixed remaining diary emission and terminal Z; new record excluded',
    algebra='identity and composition on catalog actions; no unital all-density quantum functor',
    coherence='complete finite logical matrix-unit chart and explicit outside-H1 states; no general theorem by sampling',
    off_code='actual CNOT parity pushforward; not the earlier arbitrary fallback completion',
    physical_identity='empty circuit is available; raw identity dilation dephases off catalog',
    resources='serial CNOT depth reported; no optimality claim',
    all_five_in_primary_closed_unitary_model=False,closed_unitary_P30_future_class=False,
    general_proof_by_finite_sampling=False,physical_area_law=False,BMS=False,gravitational_closure=False)


def gate(name,*wires):return dict(name=name,wires=list(wires))
def compose(after,before):return tuple(after[x] for x in before)


def closure(generators):
    known={ID,*generators}
    while True:
        enlarged=known|{compose(a,b) for a in known for b in known}
        if enlarged==known:return sorted(known)
        known=enlarged


class SparseKet:
    def __init__(self,n,entries=None):self.n=n;self.amplitudes={0:sp.Integer(1)} if entries is None else dict(entries)
    def gate(self,name,*wires):
        if len(set(wires))!=len(wires) or any(w not in range(self.n) for w in wires):raise ValueError('wire')
        out=defaultdict(lambda:sp.Integer(0));q=wires[0]
        for i,v in self.amplitudes.items():
            bit=(i>>q)&1
            if name=='cx':out[i^(((i>>q)&1)<<wires[1])]+=v
            elif name=='x':out[i^(1<<q)]+=v
            elif name=='z':out[i]+=(-1)**bit*v
            elif name=='s':out[i]+=sp.I**bit*v
            elif name=='h':
                out[i&~(1<<q)]+=v/sp.sqrt(2)
                out[i|(1<<q)]+=(-1)**bit*v/sp.sqrt(2)
            else:raise ValueError(name)
        self.amplitudes={i:sp.expand(v) for i,v in out.items() if sp.expand(v)!=0}
    def word(self,word):
        for g in word:self.gate(g['name'],*g['wires'])
        return self
    def packed(self):return dict(width=self.n,entries=[[i,scalar(v)] for i,v in sorted(self.amplitudes.items())])
    def reduced(self,wires):
        rest=[q for q in range(self.n) if q not in wires]
        pack=lambda i,ws:sum(((i>>q)&1)<<k for k,q in enumerate(ws))
        out=defaultdict(lambda:sp.Integer(0))
        for i,v in self.amplitudes.items():
            for j,w in self.amplitudes.items():
                if pack(i,rest)==pack(j,rest):out[pack(i,wires),pack(j,wires)]+=v*sp.conjugate(w)
        return dict(shape=[1<<len(wires)]*2,entries=[[i,j,scalar(sp.expand(v))] for (i,j),v in sorted(out.items()) if v!=0])
    def zlaw(self,wires):
        out=defaultdict(lambda:sp.Integer(0))
        for i,v in self.amplitudes.items():out[sum(((i>>q)&1)<<k for k,q in enumerate(wires))]+=v*sp.conjugate(v)
        return [[i,str(sp.simplify(v))] for i,v in sorted(out.items()) if v]


def sector_word(q):return [gate('cx',h,4+s) for h,s in enumerate(q)]
def native_word(f,record_start):
    return [gate('cx',h,record_start+h) for h in range(4)]+[
        gate('cx',record_start+h,h) for h in range(4)]+[
        gate('cx',record_start+h,f[h]) for h in range(4)]


def original_schedule(q):
    S=max(q)+1;n=4+S;order=list(range(4,n))+list(range(4))
    return dict(n=n,m=4,k=0,purify_formation=False,quantum_diary=False,emission_order=order,
        schedule=[dict(emitted=w,gates=sector_word(q) if t==0 else []) for t,w in enumerate(order)])


def original_catalog(q):
    n=4+max(q)+1;order=list(range(4,n))+list(range(4));rows=[]
    for h in range(4):
        st=SparseKet(n).word([gate('x',h)]);initial=st.packed();st.word(sector_word(q))
        rows.append(dict(label=h,diary=1<<h,initial=initial,prepared=st.packed(),
            current=st.reduced(list(range(4,n))),terminal_Z=st.zlaw(order)))
    return rows


def power_data(f,actions):
    seen={};powers=[];x=ID
    while x not in seen:seen[x]=len(powers);powers.append(x);x=compose(f,x)
    height=seen[x];period=len(powers)-height
    cycle=powers[height:];unit=next(g for g in cycle if compose(g,g)==g)
    members=[actions.index(g) for g in cycle];e=actions.index(unit)
    return dict(height=height,period=period,powers=[actions.index(g) for g in powers],
        first_repeat=height,cyclic_group=dict(members=members,unit=e,
            inverse=[next(actions.index(b) for b in cycle if compose(a,b)==compose(b,a)==unit) for a in cycle],
            multiplication=[[actions.index(compose(a,b)) for b in cycle] for a in cycle]))


def algebra(q,generators):
    actions=closure(generators);table=[[actions.index(compose(a,b)) for b in actions] for a in actions]
    ranks=[len(set(f)) for f in actions];minimum=min(ranks);ideal=[i for i,r in enumerate(ranks) if r==minimum]
    fibers=[[h for h in range(4) if q[h]==s] for s in range(max(q)+1)]
    profiles=[[len({f[h] for h in fiber}) for fiber in fibers] for f in actions]
    minprofiles=[min(p[s] for p in profiles) for s in range(len(fibers))]
    groups=[]
    for e,f in enumerate(actions):
        if table[e][e]!=e:continue
        members=[i for i in range(len(actions)) if table[e][i]==table[i][e]==i and
            any(table[i][j]==table[j][i]==e for j in range(len(actions)))]
        groups.append(dict(unit=e,members=members,
            inverse=[next(j for j in members if table[i][j]==table[j][i]==e) for i in members],
            multiplication=[[table[i][j] for j in members] for i in members],
            at_minimum_rank=all(i in ideal for i in members)))
    pdata=[power_data(f,actions) for f in actions]
    flat=len(set(q))==4;trivial=len(actions)==1;aperiodic=all(p['period']==1 for p in pdata)
    periodic=any(p['period']>1 for p in pdata);kernel=any(pdata[i]['period']>1 for i in ideal)
    predicates=[flat,not flat and trivial,not flat and not trivial and aperiodic,
        not flat and not trivial and not aperiodic and periodic and not kernel,
        not flat and not trivial and not aperiodic and kernel]
    fiber_actions=[]
    for fiber in fibers:
        restrictions=sorted({tuple(f[h] for h in fiber) for f in actions})
        fiber_actions.append(dict(carrier=fiber,actions=[list(f) for f in restrictions],
            aperiodic=all(pdata[i]['period']==1 for i in range(len(actions))) if len(fiber)>1 else True))
    return dict(generators=[list(g) for g in generators],action_maps=[list(f) for f in actions],
        identity=actions.index(ID),composition_after_before=table,ranks=ranks,fiber_ranks=profiles,
        fiber_minima=minprofiles,simultaneous_minimizers=[i for i,p in enumerate(profiles) if p==minprofiles],
        minimum_rank=minimum,minimum_rank_ideal=ideal,local_groups=groups,powers=pdata,
        noncommuting_pairs=[[i,j] for i in range(len(actions)) for j in range(i+1,len(actions)) if table[i][j]!=table[j][i]],
        panel=dict(flat=flat,trivial=trivial,aperiodic=aperiodic,has_periodic_element=periodic,
            has_nontrivial_local_group=any(len(g['members'])>1 for g in groups),
            has_kernel_group=any(g['at_minimum_rank'] and len(g['members'])>1 for g in groups),
            has_minimum_rank_periodic_element=kernel,fiber_restrictions=fiber_actions,
            class_predicates=dict(zip(CLASSES,predicates)),unique_class=CLASSES[predicates.index(True)]))


def physical_action(q,f):
    S=max(q)+1;n=4+S;word=native_word(f,n);returns=[];columns=[]
    for bits in range(16):
        st=SparseKet(8,{bits:sp.Integer(1)}).word(native_word(f,4))
        columns.append(dict(input=bits,output=next(iter(st.amplitudes)),amplitude=scalar(next(iter(st.amplitudes.values())))))
    for h in range(4):
        st=SparseKet(n+4).word([gate('x',h)]+sector_word(q));before=st.packed();st.word(word)
        returns.append(dict(label=h,target=f[h],input=before,dilation=st.packed(),
            kept=st.reduced(list(range(n))),old_radiation=st.reduced(list(range(4,n))),
            fresh_record=st.reduced(list(range(n,n+4))),terminal_Z=st.zlaw(list(range(4,n))+list(range(4)))))
    chart=[]
    for h,j in product(range(4),repeat=2):
        a=returns[h]['dilation']['entries'][0][0];b=returns[j]['dilation']['entries'][0][0]
        retained=[[a%(1<<n),b%(1<<n),scalar(1)]] if a>>n==b>>n else []
        logical=[[f[h],f[j],scalar(1)]] if h==j else []
        old=[[1<<q[h],1<<q[j],scalar(1)]] if h==j else []
        chart.append(dict(row=h,column=j,logical_output=dict(shape=[4,4],entries=logical),
            kept=dict(shape=[1<<n]*2,entries=retained),old_radiation=dict(shape=[1<<S]*2,entries=old)))
    return dict(action=list(f),word=word,basis_columns=columns,returns=returns,matrix_unit_chart=chart,
        resources=dict(fresh_zero_qubits=4,traced_qubits=4,cx_count=12,serial_gate_depth=12,
            measurement_rounds=0,old_radiation_gates=0),
        terminal_resources=dict(measured_qubits=n,measurement_rounds=1,gate_depth=0,instruction_depth=1))


def coherence_controls():
    q=[0,1,1,1];n=6;rows=[]
    specs=[('plus',1,2,None,False),('minus',1,2,'z',False),('plus_i',1,2,'s',False),
        ('intersector_plus',0,1,None,False),('intersector_minus',0,1,'z',False),
        ('reference',1,2,None,True),('intersector_reference',0,1,None,True)]
    for name,h,j,phase,reference in specs:
        total=n+4+int(reference);ref=n+4
        prep=([gate('x',h),gate('h',ref),gate('cx',ref,h),gate('cx',ref,j)] if reference else
            [gate('x',j),gate('h',h),gate('cx',h,j)]+([gate(phase,h)] if phase else []))
        kept=list(range(n))+([ref] if reference else []);old=list(range(4,n))+([ref] if reference else [])
        for f in [ID,R,A]:
            st=SparseKet(total).word(prep+sector_word(q));before=st.packed();beforekept=st.reduced(kept);oldbefore=st.reduced(old)
            st.word(native_word(f,n))
            rows.append(dict(name=name,action=list(f),width=total,reference_wires=[ref] if reference else [],
                preparation=prep,sector_word=sector_word(q),input=before,dilation=st.packed(),
                kept_before=beforekept,kept_after=st.reduced(kept),old_reference_before=oldbefore,
                old_reference_after=st.reduced(old),record_after=st.reduced(list(range(n,n+4))),
                input_density_scope='explicit coherent one-hot code input, outside H1 classical catalog'))
    idplus=rows[0]
    future=[]
    for f in closure([A,R]):
        laws=[]
        for h in [1,2]:
            st=SparseKet(n+8).word([gate('x',h)]+sector_word(q)+native_word(R,n)+native_word(f,n+4))
            laws.append(st.zlaw(list(range(4,n))+list(range(4))))
        future.append(dict(action=list(f),first= laws[0],second=laws[1]))
    target=SparseKet(n).word([gate('x',1)]+sector_word(q)).reduced(list(range(n)))
    return dict(coherent_rows=rows,identity=dict(source_row=0,empty_word=[],empty_output=idplus['kept_before'],
        raw_dilation_output=idplus['kept_after'],full_density_equal=False,catalog_action_equal=True,
        empty_resources=dict(fresh_zero_qubits=0,traced_qubits=0,gate_depth=0,measurement_rounds=0)),
        q_breaking=dict(q=q,action=[1,1,2,3],label=0,
            actual_kept=SparseKet(n+4).word([gate('x',0)]+sector_word(q)+native_word([1,1,2,3],n)).reduced(list(range(n))),
            claimed_catalog_target=target,catalog_closed=False),
        off_one_hot=dict(action=list(R),input_bits=6,word=native_word(R,4),
            dilation=SparseKet(8,{6:sp.Integer(1)}).word(native_word(R,4)).packed(),
            actual_hole_bits=0,fallback_hole_bits=6,equal=False),
        record_coalescence=dict(interface='aperiodic',action=list(R),labels=[1,2],
            physical_outputs_equal=True,dilations_equal=False,fresh_records_equal=False,
            all_postcontrol_catalog_future_actions_equal=all(r['first']==r['second'] for r in future),
            postcontrol_terminal_laws=future))


def build_models():
    specs=[('flat',list(ID),[]),('inert',[0,1,1,1],[]),('aperiodic',[0,1,1,1],[R]),
        ('transient',[0,1,1,1],[A,R]),('kernel',[0,1,1,1],[A,B])]
    fixtures=[]
    for name,q,gens in specs:
        alg=algebra(q,gens)
        fixtures.append(dict(name=name,q=q,sector_count=max(q)+1,original_schedule=original_schedule(q),
            current_cut=max(q)+1,current_radiation=list(range(4,5+max(q))),current_hole=list(range(4)),
            original_catalog=original_catalog(q),algebra=alg,
            native_actions=[physical_action(q,f) for f in closure(gens)],
            predictive_partition=[[h] for h in range(4)],current_partition=[[h for h in range(4) if q[h]==s] for s in range(max(q)+1)]))
    return dict(version=1,scope=SCOPE,fixtures=fixtures,controls=coherence_controls())
