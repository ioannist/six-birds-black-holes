#!/usr/bin/env python3
"""Independent finite monoid enumeration and signed/sparse native source audit.

No producer, DenseState, or dense full-register operators are imported.
Tableaux independently certify rank-n signed eigenrelations of sparse states;
CNOT bit permutations fix exact columns and all relative amplitudes. Partial
traces group sparse supports by their environment indices.
"""
import hashlib,json,sys
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from six_birds_bh.stabilizer import StabilizerState,binary_rank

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


def require(b,message):
    if not b:raise ValueError(message)


def same(a,b,label):
    require(type(a) is type(b),label+' type')
    if isinstance(b,dict):
        require(a.keys()==b.keys(),label+' fields')
        for k in b:same(a[k],b[k],label+'.'+k)
    elif isinstance(b,list):
        require(len(a)==len(b),label+' coverage')
        for i,v in enumerate(b):same(a[i],v,label+'['+str(i)+']')
    else:require(a==b,label+' independently recomputed value')


def pack(v):
    v=sp.expand(v);real=sp.re(v).expand();imag=sp.im(v).expand()
    coeff=[real.coeff(sp.sqrt(2),0),real.coeff(sp.sqrt(2)),imag.coeff(sp.sqrt(2),0),imag.coeff(sp.sqrt(2))]
    require(all(x.is_Rational for x in coeff),'exact Q(sqrt2,i)')
    return list(map(str,coeff))


def unpack(raw):
    require(type(raw) is list and len(raw)==4,'four exact coefficients')
    values=[]
    for t in raw:
        require(type(t) is str,'coefficient text');f=Fraction(t)
        require(str(f)==t,'canonical fraction');values.append(sp.Rational(f.numerator,f.denominator))
    return values[0]+values[1]*sp.sqrt(2)+sp.I*values[2]+sp.I*values[3]*sp.sqrt(2)


def G(name,*wires):return dict(name=name,wires=list(wires))
def prepare(q):return [G('cx',h,4+q[h]) for h in range(4)]
def word(f,start):
    pairs=[(k,start+k) for k in range(4)]+[(start+k,k) for k in range(4)]+[(start+k,f[k]) for k in range(4)]
    return [G('cx',c,t) for c,t in pairs]


def permute(i,gs):
    for g in gs:
        require(g['name']=='cx','native word consists of CNOTs')
        c,t=g['wires'];require(c!=t,'CNOT has distinct wires')
        if i&(1<<c):i^=1<<t
    return i


def signed_ket(n,amplitudes,gs):
    st=StabilizerState(n)
    for g in gs:st.gate(g['name'],*g['wires'])
    require(binary_rank([p.x|(p.z<<n) for p in st.generators],width=2*n)==n,'independent pure signed rank')
    require(sp.simplify(sum(v*sp.conjugate(v) for v in amplitudes.values()))==1,'normalized sparse ket')
    for p in st.generators:
        transformed={i^p.x:sp.expand(sp.I**p.phase*(-1)**((p.z&i).bit_count())*v) for i,v in amplitudes.items()}
        require(transformed==amplitudes,'all signed Pauli eigenrelations')
    return dict(width=n,entries=[[i,pack(v)] for i,v in sorted(amplitudes.items())])


def trace_support(n,amplitudes,wires):
    complement=[q for q in range(n) if q not in wires];groups=defaultdict(dict)
    def idx(i,ws):return sum((1<<a) for a,q in enumerate(ws) if i&(1<<q))
    for i,v in amplitudes.items():groups[idx(i,complement)][idx(i,wires)]=v
    entries=defaultdict(lambda:sp.Integer(0))
    for group in groups.values():
        for a,v in group.items():
            for b,w in group.items():entries[a,b]+=v*sp.conjugate(w)
    return dict(shape=[2**len(wires),2**len(wires)],entries=[[
        a,b,pack(sp.expand(v))] for (a,b),v in sorted(entries.items()) if sp.expand(v)])


def zlaw(amps,wires):
    values=defaultdict(lambda:sp.Integer(0))
    for i,v in amps.items():values[sum(2**a for a,q in enumerate(wires) if i&(1<<q))]+=sp.expand(v*sp.conjugate(v))
    return [[i,str(v)] for i,v in sorted(values.items()) if v]


def iterate(f,n):
    out=[]
    for h in range(4):
        x=h
        for _ in range(n):x=f[x]
        out.append(x)
    return tuple(out)


def graph_height_period(f,carrier=range(4)):
    height=0;period=1
    for h in carrier:
        orbit=[];x=h
        while x not in orbit:orbit.append(x);x=f[x]
        tail=orbit.index(x);height=max(height,tail);period=lcm(period,len(orbit)-tail)
    return height,period


def monoid(q,generators):
    identity=tuple(range(4));reachable={identity};frontier=[identity]
    while frontier:
        before=frontier.pop()
        for gen in generators:
            result=tuple(gen[before[h]] for h in range(4))
            if result not in reachable:reachable.add(result);frontier.append(result)
    # Exhaust the finite ambient carrier as an independent membership universe.
    actions=[f for f in product(range(4),repeat=4) if f in reachable]
    table=[[actions.index(tuple(after[before[h]] for h in range(4))) for before in actions] for after in actions]
    identity_idx=actions.index(identity);ranks=[len(set(f)) for f in actions];minimum=min(ranks)
    ideal=[i for i,r in enumerate(ranks) if r==minimum];groups=[]
    for e in range(len(actions)):
        if table[e][e]!=e:continue
        subgroups=[]
        for mask in range(1,1<<len(actions)):
            members=[i for i in range(len(actions)) if mask>>i&1]
            if e not in members:continue
            if not all(table[e][i]==table[i][e]==i for i in members):continue
            if not all(table[i][j] in members for i in members for j in members):continue
            if not all(any(table[i][j]==table[j][i]==e for j in members) for i in members):continue
            subgroups.append(members)
        members=max(subgroups,key=len)
        require(all(set(g)<=set(members) for g in subgroups),'unique maximal local group per idempotent')
        groups.append(dict(unit=e,members=members,inverse=[next(j for j in members if table[i][j]==table[j][i]==e) for i in members],
            multiplication=[[table[i][j] for j in members] for i in members],at_minimum_rank=all(i in ideal for i in members)))
    powers=[]
    for f in actions:
        height,period=graph_height_period(f);ps=[actions.index(iterate(f,n)) for n in range(height+period)]
        cycle=ps[height:];unit=next(i for i in cycle if table[i][i]==i)
        require(iterate(f,height+period)==iterate(f,height),'canonical recurrence')
        require(all(len(set(iterate(f,n)))>len(set(iterate(f,n+1))) for n in range(height)),'minimal image stabilization')
        powers.append(dict(height=height,period=period,powers=ps,first_repeat=height,
            cyclic_group=dict(members=cycle,unit=unit,inverse=[next(j for j in cycle if table[i][j]==table[j][i]==unit) for i in cycle],
                multiplication=[[table[i][j] for j in cycle] for i in cycle])))
    fibers=[[h for h in range(4) if q[h]==s] for s in range(max(q)+1)]
    profiles=[[len(set(f[h] for h in fiber)) for fiber in fibers] for f in actions]
    minima=list(map(min,zip(*profiles)));simultaneous=[i for i,p in enumerate(profiles) if p==minima]
    require(bool(simultaneous) and minimum==sum(minima),'simultaneous fiber erasure and sum rank')
    for a,b in product(range(len(actions)),repeat=2):
        require(all(profiles[table[a][b]][s]<=min(profiles[a][s],profiles[b][s]) for s in range(len(fibers))),'both fiber rank contraction inequalities')
        if a in ideal or b in ideal:require(table[a][b] in ideal,'nonempty two-sided minimum rank ideal')
    restrictions=[dict(carrier=fiber,actions=[list(r) for r in sorted({tuple(f[h] for h in fiber) for f in actions})],
        aperiodic=all(graph_height_period(f,fiber)[1]==1 for f in actions)) for fiber in fibers]
    flat=len(set(q))==4;trivial=actions==[identity];aperiodic=all(x['period']==1 for x in powers)
    periodic=any(x['period']>1 for x in powers);kernel=any(powers[i]['period']>1 for i in ideal)
    hasgroup=any(len(g['members'])>1 for g in groups);kernelgroup=any(len(g['members'])>1 and g['at_minimum_rank'] for g in groups)
    require(hasgroup==periodic and kernelgroup==kernel,'actual local groups and periodic element routes agree')
    require(aperiodic==all(r['aperiodic'] for r in restrictions),'full fiber-restriction aperiodicity panel')
    holds=[flat,not flat and trivial,not flat and not trivial and aperiodic,
        not flat and not trivial and not aperiodic and periodic and not kernel,
        not flat and not trivial and not aperiodic and kernel]
    require(sum(holds)==1,'exactly one semantic class')
    return dict(generators=[list(g) for g in generators],action_maps=[list(f) for f in actions],identity=identity_idx,
        composition_after_before=table,ranks=ranks,fiber_ranks=profiles,fiber_minima=minima,simultaneous_minimizers=simultaneous,
        minimum_rank=minimum,minimum_rank_ideal=ideal,local_groups=groups,powers=powers,
        noncommuting_pairs=[[a,b] for a in range(len(actions)) for b in range(a+1,len(actions)) if table[a][b]!=table[b][a]],
        panel=dict(flat=flat,trivial=trivial,aperiodic=aperiodic,has_periodic_element=periodic,
            has_nontrivial_local_group=hasgroup,has_kernel_group=kernelgroup,has_minimum_rank_periodic_element=kernel,
            fiber_restrictions=restrictions,class_predicates=dict(zip(CLASSES,holds)),unique_class=CLASSES[holds.index(True)]))


def catalog(q):
    n=5+max(q);rows=[];radiation=list(range(4,n));order=radiation+list(range(4))
    for h in range(4):
        prep=[G('x',h)];initial={1<<h:sp.Integer(1)};prepared={permute(1<<h,prepare(q)):sp.Integer(1)}
        rows.append(dict(label=h,diary=1<<h,initial=signed_ket(n,initial,prep),prepared=signed_ket(n,prepared,prep+prepare(q)),
            current=trace_support(n,prepared,radiation),terminal_Z=zlaw(prepared,order)))
    return rows


def native(q,f):
    n=5+max(q);radiation=list(range(4,n));gs=word(f,n);returns=[];columns=[]
    for bits in range(16):
        out=permute(bits,word(f,4));push=0
        for h in range(4):
            if bits>>h&1:push^=1<<f[h]
        require(out==(push|(bits<<4)),'all-native-basis parity pushforward and retained record')
        columns.append(dict(input=bits,output=out,amplitude=['1','0','0','0']))
    require(len({c['output'] for c in columns})==16,'orthonormal full-hole input columns: total Stinespring isometry and trace preservation')
    require(all(set(g['wires'])<=set(range(4))|set(range(n,n+4)) for g in gs),'only hole and NEW record touched')
    for h in range(4):
        inp={((1<<h)|(1<<(4+q[h]))):sp.Integer(1)};out={permute(i,gs):v for i,v in inp.items()}
        prep=[G('x',h)]+prepare(q)
        require(next(iter(out))==((1<<f[h])|(1<<(4+q[h]))|(1<<(n+h))),'actual complete unit-amplitude source return')
        require(q[f[h]]==q[h],'independently declared action preserves q')
        kept=trace_support(n+4,out,list(range(n)))
        expected={(1<<f[h])|(1<<(4+q[f[h]])):sp.Integer(1)}
        require(kept==trace_support(n,expected,list(range(n))),'actual catalog source diagram after tracing record')
        returns.append(dict(label=h,target=f[h],input=signed_ket(n+4,inp,prep),dilation=signed_ket(n+4,out,prep+gs),
            kept=kept,old_radiation=trace_support(n+4,out,radiation),fresh_record=trace_support(n+4,out,list(range(n,n+4))),
            terminal_Z=zlaw(out,radiation+list(range(4)))))
    chart=[]
    for h,j in product(range(4),repeat=2):
        before_h=(1<<h)|(1<<(4+q[h]));before_j=(1<<j)|(1<<(4+q[j]))
        a=permute(before_h,gs);b=permute(before_j,gs)
        # Trace the OUTER PRODUCT of two exact columns, not just basis densities.
        kept_entries=[[a&((1<<n)-1),b&((1<<n)-1),pack(sp.Integer(1))]] if a>>n==b>>n else []
        logical_entries=[[f[h],f[j],pack(sp.Integer(1))]] if h==j else []
        diagram_entries=[[(1<<f[h])|(1<<(4+q[f[h]])),(1<<f[j])|(1<<(4+q[f[j]])),pack(sp.Integer(1))]] if h==j else []
        require(kept_entries==diagram_entries,'complete logical operator basis native channel/code diagram')
        old_entries=[[1<<q[h],1<<q[j],pack(sp.Integer(1))]] if h==j else []
        # Every matrix unit's old-R partial trace is preserved, including off-diagonal units.
        old_after=[[sum(1<<k for k,w in enumerate(radiation) if a>>w&1),
            sum(1<<k for k,w in enumerate(radiation) if b>>w&1),pack(sp.Integer(1))]] if a%16==b%16 and a>>n==b>>n else []
        require(old_after==old_entries,'complete finite logical matrix-unit old-radiation return')
        chart.append(dict(row=h,column=j,logical_output=dict(shape=[4,4],entries=logical_entries),
            kept=dict(shape=[1<<n]*2,entries=kept_entries),old_radiation=dict(shape=[1<<len(radiation)]*2,entries=old_entries)))
    return dict(action=list(f),word=gs,basis_columns=columns,returns=returns,matrix_unit_chart=chart,
        resources=dict(fresh_zero_qubits=4,traced_qubits=4,cx_count=12,serial_gate_depth=12,measurement_rounds=0,old_radiation_gates=0),
        terminal_resources=dict(measured_qubits=n,measurement_rounds=1,gate_depth=0,instruction_depth=1))


SPECS=[('flat',[0,1,2,3],[]),('inert',[0,1,1,1],[]),('aperiodic',[0,1,1,1],[(0,1,1,1)]),
    ('transient',[0,1,1,1],[(0,2,1,3),(0,1,1,1)]),('kernel',[0,1,1,1],[(0,2,1,3),(0,1,3,2)])]


@lru_cache(maxsize=5)
def reconstruct(index):
    name,q,gens=SPECS[index];S=max(q)+1;n=4+S;order=list(range(4,n))+list(range(4));active=set(range(n))
    schedule=[dict(emitted=w,gates=prepare(q) if t==0 else []) for t,w in enumerate(order)]
    for step in schedule:
        require(all(set(g['wires'])<=active for g in step['gates']),'legal original preparation before emission')
        require(step['emitted'] in active,'legal emission');active.remove(step['emitted'])
    alg=monoid(q,gens);cat=catalog(q)
    require(len({json.dumps(r['terminal_Z']) for r in cat})==4,'one fixed actual terminal Z family separates original labels')
    return dict(name=name,q=q,sector_count=S,original_schedule=dict(n=n,m=4,k=0,purify_formation=False,quantum_diary=False,
        emission_order=order,schedule=schedule),current_cut=S,current_radiation=list(range(4,n)),current_hole=list(range(4)),
        original_catalog=cat,algebra=alg,native_actions=[native(q,f) for f in alg['action_maps']],
        predictive_partition=[[h] for h in range(4)],current_partition=[[h for h in range(4) if q[h]==s] for s in range(S)])


@lru_cache(maxsize=1)
def controls():
    q=[0,1,1,1];n=6;rows=[]
    descriptors=[('plus',1,2,None,False),('minus',1,2,'z',False),('plus_i',1,2,'s',False),
        ('intersector_plus',0,1,None,False),('intersector_minus',0,1,'z',False),
        ('reference',1,2,None,True),('intersector_reference',0,1,None,True)]
    for name,h,j,phase,ref in descriptors:
        total=10+int(ref);reference=[10] if ref else []
        prep=([G('x',h),G('h',10),G('cx',10,h),G('cx',10,j)] if ref else
            [G('x',j),G('h',h),G('cx',h,j)]+([G(phase,h)] if phase else []))
        # Analytical two-amplitude source, checked against n independent signed generators.
        bases=([(1<<h,sp.sqrt(2)/2),((1<<j)|(1<<10),sp.sqrt(2)/2)] if ref else
            [(1<<j,sp.sqrt(2)/2),(1<<h,(-1 if phase=='z' else sp.I if phase=='s' else 1)*sp.sqrt(2)/2)])
        inp={permute(i,prepare(q)):v for i,v in bases};kept=list(range(n))+reference;old=list(range(4,n))+reference
        for f in [(0,1,2,3),(0,1,1,1),(0,2,1,3)]:
            out={permute(i,word(f,n)):v for i,v in inp.items()};before=trace_support(total,inp,old);after=trace_support(total,out,old)
            require(before==after,'full old-radiation/reference density preserved, including correlations')
            # Independently form measure/prepare output: eliminate unequal input diary labels.
            logical=defaultdict(lambda:sp.Integer(0))
            for i,v in inp.items():
                for k,w in inp.items():
                    if i%16==k%16:
                        ai=permute(i,word(f,n));ak=permute(k,word(f,n))
                        compact=lambda x:(x%64)|((x>>10)<<6)
                        logical[compact(ai),compact(ak)]+=v*sp.conjugate(w)
            measured=dict(shape=[2**len(kept)]*2,entries=[[a,b,pack(sp.expand(v))] for (a,b),v in sorted(logical.items()) if v])
            require(measured==trace_support(total,out,kept),'complete kept density equals logical measure/prepare with all complement retained')
            rows.append(dict(name=name,action=list(f),width=total,reference_wires=reference,preparation=prep,sector_word=prepare(q),
                input=signed_ket(total,inp,prep+prepare(q)),dilation=signed_ket(total,out,prep+prepare(q)+word(f,n)),
                kept_before=trace_support(total,inp,kept),kept_after=measured,old_reference_before=before,old_reference_after=after,
                record_after=trace_support(total,out,list(range(6,10))),input_density_scope='explicit coherent one-hot code input, outside H1 classical catalog'))
    require(rows[0]['kept_before']!=rows[0]['kept_after'],'raw identity channel dephases off catalog')
    require(rows[1]['kept_after']==rows[4]['kept_after'] and rows[1]['dilation']!=rows[4]['dilation'],'reset coalesces physical plus/minus but record retains phase')
    bad=[1,1,2,3];badindex=permute((1<<0)|(1<<4),word(bad,6));badamps={badindex:sp.Integer(1)}
    require(q[bad[0]]!=q[0],'q-breaking control leaves catalog')
    off=permute(6,word([0,1,1,1],4));require(off%16==0 and off%16!=6,'offcode parity differs from fallback')
    reset=reconstruct(2)['native_actions'][0];r1,r2=reset['returns'][1:3]
    require(r1['kept']==r2['kept'] and r1['dilation']!=r2['dilation'] and r1['fresh_record']!=r2['fresh_record'],'actual discarded record is essential for coalescence')
    future=[]
    for f in reconstruct(3)['algebra']['action_maps']:
        laws=[]
        for h in [1,2]:
            gates=prepare(q)+word([0,1,1,1],6)+word(f,10)
            index=permute(1<<h,gates)
            signed_ket(14,{index:sp.Integer(1)},[G('x',h)]+gates)
            laws.append(zlaw({index:sp.Integer(1)},list(range(4,6))+list(range(4))))
        require(laws[0]==laws[1],'actual subsequent native control and terminal law coalesce after discarded reset record')
        future.append(dict(action=f,first=laws[0],second=laws[1]))
    return dict(coherent_rows=rows,identity=dict(source_row=0,empty_word=[],empty_output=rows[0]['kept_before'],
        raw_dilation_output=rows[0]['kept_after'],full_density_equal=False,catalog_action_equal=True,
        empty_resources=dict(fresh_zero_qubits=0,traced_qubits=0,gate_depth=0,measurement_rounds=0)),
        q_breaking=dict(q=q,action=bad,label=0,actual_kept=trace_support(10,badamps,list(range(6))),
            claimed_catalog_target=trace_support(6,{(1<<1)|(1<<5):sp.Integer(1)},list(range(6))),catalog_closed=False),
        off_one_hot=dict(action=[0,1,1,1],input_bits=6,word=word([0,1,1,1],4),
            dilation=signed_ket(8,{off:sp.Integer(1)},[G('x',1),G('x',2)]+word([0,1,1,1],4)),actual_hole_bits=0,fallback_hole_bits=6,equal=False),
        record_coalescence=dict(interface='aperiodic',action=[0,1,1,1],labels=[1,2],physical_outputs_equal=True,
            dilations_equal=False,fresh_records_equal=False,all_postcontrol_catalog_future_actions_equal=True,
            postcontrol_terminal_laws=future))


def check_fixture(row,index):same(row,reconstruct(index),'memory fixture '+str(index))
def check_payload(data):
    require(type(data) is dict and data.keys()=={'version','scope','fixtures','controls'},'exact memory payload fields')
    same(data['version'],1,'version');same(data['scope'],SCOPE,'exact open memory scope')
    require(type(data['fixtures']) is list and len(data['fixtures'])==5,'all five nonempty interfaces')
    for i,r in enumerate(data['fixtures']):check_fixture(r,i)
    same(data['controls'],controls(),'source/record/coherence/identity controls')
    require([r['algebra']['panel']['unique_class'] for r in data['fixtures']]==CLASSES,'five different semantic classes')
    return dict(interfaces=5,original_sources=20,admitted_actions=14,catalog_source_returns=56,
        phase_fixed_native_columns=224,complete_logical_matrix_unit_returns=224,coherent_reference_channel_controls=21,postcontrol_native_terminal_returns=8,
        actual_quantum_identity_controls=1,q_breaking_controls=1,offcode_completion_controls=1,
        exact_classes=CLASSES,open_controls=True,all_five_in_primary_closed_unitary_model=False)


def check_manifest(manifest):
    require(type(manifest) is dict and set(manifest)=={'sources','artifacts'},'manifest fields')
    sources=['src/six_birds_bh/horizon_memory.py','scripts/run_horizon_memory_models.py',
        'scripts/check_horizon_memory_models.py','tests/test_horizon_memory.py',
        'src/six_birds_bh/__init__.py','src/six_birds_bh/recovery.py','src/six_birds_bh/circuits.py',
        'src/six_birds_bh/stabilizer.py']
    require(set(manifest['sources'])==set(sources),'complete memory source provenance')
    require(set(manifest['artifacts'])=={'certificates/horizon_memory_v1/models.json'},'complete artifact provenance')
    for group in ['sources','artifacts']:
        for path,digest in manifest[group].items():require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'memory provenance '+path)


def main():
    base=ROOT/'certificates/horizon_memory_v1'
    check_manifest(json.loads((base/'manifest.json').read_text()))
    print('PASS independent signed/sparse horizon memory audit: '+json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
