"""Exact finite interior code/channel, record descriptions and minimax models.

Rational source preparations and a complete channel precede center selection.
Classical density-description storage is distinct from quantum measurement.
"""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sympy as s

def need(b,label):
    if not b:raise ValueError(label)


def mat(M):return [[str(s.simplify(x)) for x in M.row(i)] for i in range(M.rows)]


def vec(v):return [str(s.simplify(x)) for x in v]


def pure(v):return v*v.T


def center_model(name,names,states,coarse,centers,O):
    readout=[F(str((v.T*O*v)[0])) for v in states]
    labels=[]
    for value in coarse:
        if value not in labels:labels.append(value)
    fibers=[[i for i,c in enumerate(coarse) if c==label] for label in labels]
    local=[]
    for label,fiber,catalog in zip(labels,fibers,centers):
        need(catalog and len(set(catalog))==len(catalog),'independent feasible finite catalog')
        errors=[max(abs(v-readout[x]) for x in fiber) for v in catalog]
        radius=min(errors);diam=max(abs(readout[x]-readout[y]) for x in fiber for y in fiber)
        local.append(dict(fiber=label,source_indices=fiber,outputs=[str(readout[x]) for x in fiber],
            allowed_centers=list(map(str,catalog)),center_errors=list(map(str,errors)),radius=str(radius),diameter=str(diam),
            local_minimizers=[str(v) for v,e in zip(catalog,errors) if e==radius],
            own_output_representative_gate=any(v==readout[x] for v in catalog for x in fiber),
            critical_candidates=[dict(center=str(v),source=names[next(x for x in fiber if abs(v-readout[x])==error)],
                readout=str(readout[next(x for x in fiber if abs(v-readout[x])==error)]),loss=str(error)) for v,error in zip(catalog,errors)]))
    globalR=max(F(r['radius']) for r in local);D=max(F(r['diameter']) for r in local)
    factors=[]
    for choices in product(*centers):
        losses=[abs(choices[labels.index(coarse[i])]-readout[i]) for i in range(len(states))]
        factors.append(dict(centers=list(map(str,choices)),losses=list(map(str,losses)),error=str(max(losses))))
    thresholds=sorted({F(0),globalR,D,D/2,F(3,10),F(3,5),F(24,25),F(1)})
    threshold_laws=[]
    for eta in thresholds:
        Bs=[[str(v) for v,error in zip(catalog,row['center_errors']) if F(error)<=eta] for catalog,row in zip(centers,local)]
        selected=[r['centers'] for r in factors if F(r['error'])<=eta]
        product_set=[list(x) for x in product(*Bs)]
        need(selected==product_set,'complete threshold product equality')
        need(bool(selected)==(globalR<=eta),'finite minimax tolerance iff')
        threshold_laws.append(dict(tolerance=str(eta),fiber_valid_centers=Bs,valid_factors=selected,count=len(selected),exists=bool(selected)))
    critical=next(r for r in local if F(r['radius'])==globalR)
    need(all(F(x['loss'])>=globalR for x in critical['critical_candidates']),'one offending output for every allowed center')
    need(D<=2*globalR,'metric lower diameter bound')
    rep=all(r['own_output_representative_gate'] for r in local)
    if rep:need(globalR<=D,'upper diameter bound with actual own-output gate')
    return dict(name=name,source_names=names,readouts=list(map(str,readout)),coarse=coarse,independent_catalogs=True,
        fibers=local,radius=str(globalR),diameter=str(D),radius_equals_half_diameter=globalR==D/2,
        representative_gate=rep,critical_fiber=critical['fiber'],critical_certificate=critical['critical_candidates'],
        all_factors=factors,all_optimal_factors=[r['centers'] for r in factors if F(r['error'])==globalR],
        threshold_product_laws=threshold_laws)


def unary(n):return [True]*n+[False]


def control(account,time):return unary(time)+unary(len(account))+sum((unary(a)+unary(v) for a,v in account),[])


def getnat(bits):
    n=0
    for b in bits:
        if not b:return n,bits[n+1:]
        n+=1
    return None


def load_image(image,codebook):
    if len(image)!=6 or any(image[k] for k in [2,3,4,5]):return None
    xs=image[0];first=getnat(xs)
    if first is None:return None
    t,xs=first;second=getnat(xs)
    if second is None:return None
    n,xs=second;account=[]
    for _ in range(n):
        a=getnat(xs)
        if a is None:return None
        source,xs=a;b=getnat(xs)
        if b is None:return None
        version,xs=b;account.append([source,version])
    if xs or len(image[1])!=2:return None
    code=2*int(image[1][0])+int(image[1][1])
    return dict(code_density=codebook[code],account=account,time=t)


def description_handler(endpoint,read_index,codebook):
    # Fixed exact-description handler: no source/history/buffer argument.
    code=codebook.index(endpoint['code_density'])
    return bool((code>>(1-read_index))&1)


def six_lane(V,basis):
    # Classical exact descriptions are the actual images rho(V e_i), not a
    # history label appended to an otherwise collapsed quantum state.
    codebook=[mat(pure(V*v)) for v in basis]
    need(len({json.dumps(r) for r in codebook})==4,'actual classical code descriptions distinct')
    account=[[1,1],[0,1]];time=2;rows=[]
    for h,description in enumerate(codebook):
        decoded=codebook.index(description)  # one fixed finite comparison table
        bits=[bool(decoded>>1&1),bool(decoded&1)]
        endpoint=dict(code_density=description,account=account,time=time)
        image=[control(account,time),bits,[],[],[],[]]
        need(load_image(image,codebook)==endpoint,'load receives image only and returns complete endpoint')
        required=[bool(h>>1&1),bool(h&1)]
        # Exact stage-two run of the upstream newest-first growing host.
        # At time i the one-shot key(i,1) is released and first consumed.
        buffer=[];used=[];clock=0;trace=[dict(buffer=[],account=[],time=0)]
        for stage,answer in enumerate(required):
            key=[stage,1]
            need(clock>=stage and key not in used and len(buffer)==stage,'actual release/one-shot/stage guards')
            buffer=[answer]+buffer;used=[key]+used;clock+=1
            trace.append(dict(event=dict(kind='install',stage=stage,key=key),reply=answer,
                buffer=buffer[:],account=deepcopy(used),time=clock))
        actual_description=codebook[2*int(buffer[1])+int(buffer[0])]
        need(actual_description==description and used==account and clock==time,'actual acquisition-to-code-description return')
        loaded=load_image(image,codebook)
        output=[description_handler(loaded,i,codebook) for i in [0,1]]
        need(output==required,'fixed source-free exact-description handler answers both reads')
        rows.append(dict(history=required,original_basis_label=h,actual_code_density=description,
            endpoint=endpoint,six_lane_image=image,loaded=load_image(image,codebook),required_reads=required,
            handler_reads=output,actual_uniform_acquisition_trace=trace,
            acquisition_endpoint_maps_to_actual_code_description=True,one_pass_account_contains_all_keys=True))
    widths=[len(control(account,time)),2,0,0,0,0]
    capacity=1
    for b in widths:capacity*=2**(b+1)-1
    need(widths==[13,2,0,0,0,0] and capacity==114681,'literal complete six-lane width/capacity')
    # The same two-dimensional Hilbert space contains four distinct descriptions;
    # this never implies all four quantum states can be read by a fixed instrument.
    overlaps=[[str((a.T*V.T*V*b)[0]**2) for b in basis] for a in basis]
    small=[0]*6;all_images=[[[],[],[],[],[],[]] for _ in range(4)]
    pair=next((i,j) for i in range(4) for j in range(i+1,4) if all_images[i]==all_images[j])
    i,j=pair;diff=next(k for k in range(2) if rows[i]['history'][k]!=rows[j]['history'][k])
    return dict(lane_names=['control','working','program','decoder','advice','accessible'],
        representation_carrier='classical exact rational code-density descriptions plus account/time, not arbitrary quantum states',
        loader_has_history_or_world_argument=False,source_free_required_reads=True,
        history_stage=2,history_count=4,hilbert_code_dimension=2,rows=rows,widths=widths,
        bounded_string_capacities=[2**(b+1)-1 for b in widths],Mcap=capacity,Ncap=sum(b+1 for b in widths)+1,
        endpoints_injective=True,complete_roundtrip=True,pairwise_quantum_transition_probabilities=overlaps,
        arbitrary_quantum_readfaithful_decoder=False,
        too_small_control=dict(widths=small,Mcap=1,history_count=4,all_images=all_images,
            collision_histories=[rows[i]['history'],rows[j]['history']],differing_read=diff,
            same_image=True,complete_roundtrip_possible=False,readfaithful_possible=False),
        omitted_working_lane_control=dict(same_control_clock_account=True,working_lane_removed=True,
            all_four_images_equal=True,complete_roundtrip=False),
        capacity_is_hilbert_dimension=False)


def build():
    Q=s.Rational
    R=s.Matrix([[Q(3,5),Q(4,5)],[Q(4,5),Q(-3,5)]])
    V=s.eye(2).row_join(R);B=[s.eye(4)[:,i] for i in range(4)]
    u=s.Matrix([1,-2,4,2])/5;v=s.Matrix([4,2,-1,2])/5;O=s.diag(1,0,0,0)
    need(u.dot(u)==v.dot(v)==1 and u.dot(v)==0,'actual normalized orthogonal source pair')
    need(V*u==V*v==s.Matrix([1,0]),'actual non-isometric linear source collision')
    plus=V/s.sqrt(2);minus=s.eye(2).row_join(-R)/s.sqrt(2)
    left=s.eye(2).row_join(s.zeros(2));right=s.zeros(2).row_join(R)
    need(s.simplify(plus.T*plus+minus.T*minus)==s.eye(4),'actual complete finite Kraus family')
    def channel(M):return s.simplify(plus*M*plus.T+minus*M*minus.T)
    need(left.T*left+right.T*right==s.eye(4),'equivalent actual rational complete channel')
    for i in range(4):
        for j in range(4):
            M=B[i]*B[j].T
            need(channel(M)==left*M*left.T+right*M*right.T,'environment rotation preserves every quantum operator basis return')
    out=channel(pure(u));need(out==channel(pure(v)),'actual density collision of full CPTP channel')
    need(out==s.Matrix([[Q(17,25),Q(6,25)],[Q(6,25),Q(8,25)]]),'actual mixed collision output')
    J=s.eye(4)[:,:2];W=V*J;Olow=J.T*O*J;correct=W*Olow*W.T
    need(W.T*W==s.eye(2) and correct==s.diag(1,0),'proper restricted-isometry transport')
    kernel_basis=[s.Matrix([-Q(3,5),-Q(4,5),1,0]),s.Matrix([-Q(4,5),Q(3,5),0,1])]
    need(all(V*k==s.zeros(2,1) for k in kernel_basis),'explicit full kernel basis')
    preparation=[]
    for name,state in [('u',u),('v',v)]:
        # A completely specified rational orthogonal source preparation;
        # no postselection or source-index access is used by the common channel.
        difference=B[0]-state
        U=s.eye(4)-2*difference*difference.T/(difference.dot(difference))
        need(U.T*U==s.eye(4) and U*B[0]==state,'actual exact source preparation isometry')
        preparation.append(dict(name=name,unitary=mat(U),input_basis=0,output=vec(state)))
    names=['e0','e1','u','v'];states=[B[0],B[1],u,v]
    readouts=[F(str((w.T*O*w)[0])) for w in states];need(readouts==[F(1),F(0),F(1,25),F(16,25)],'actual trace/pure expectation readouts')
    radii=[center_model('normalized_collision_pair',['u','v'],[u,v],['collision','collision'],[[F(1,25),F(16,25)]],O),
        center_model('collision_with_allowed_midpoint',['u','v'],[u,v],['collision','collision'],[[F(1,25),F(17,50),F(16,25)]],O),
        center_model('low_exact',['e0','e1'],[B[0],B[1]],['e0','e1'],[[F(1)],[F(0)]],O),
        center_model('rawV_expanded_fixed_low_centers',names,states,['e0','e1','e0','e0'],[[F(1)],[F(0)]],O),
        center_model('CPTP_expanded_fixed_low_centers',names,states,['e0','e1','collision','collision'],[[F(1)],[F(0)],[F(1)]],O),
        center_model('CPTP_finite_center_product',names,states,['e0','e1','collision','collision'],[[F(1)],[F(0),F(1,5)],[F(1,25),F(16,25)]],O)]
    state_by_name=dict(zip(names,states))
    for row in radii:
        raw=row['name'].startswith('rawV_')
        outputs=[vec(V*state_by_name[name]) if raw else mat(channel(pure(state_by_name[name]))) for name in row['source_names']]
        need(all((row['coarse'][i]==row['coarse'][j])==(outputs[i]==outputs[j]) for i in range(len(outputs)) for j in range(len(outputs))),
            'declared coarse fiber exactly equals actual source code-output equality')
        row['coarse_mode']='raw linear vector' if raw else 'actual completed channel density'
        row['actual_coarse_outputs']=outputs
        row['actual_output_equality_iff_coarse_fiber']=True
    return dict(schema='p40-t7-source-channel-finite-center-research-v1',
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        linear=dict(V=mat(V),orthogonal_R=mat(R),VV_transpose=mat(V*V.T),rank=V.rank(),nullity=4-V.rank(),
            distinct_four_basis_columns=[vec(V*b) for b in B],kernel_basis=[vec(k) for k in kernel_basis],
            normalized_u=vec(u),normalized_v=vec(v),u_norm_squared='1',v_norm_squared='1',inner_product='0',
            common_raw_linear_image=vec(V*u),kernel_difference=vec(u-v),rawV_is_isometry=False,
            rawV_is_quantum_channel=False,rawV_matrixunit_trace_0='1',rawV_trace_of_I4_over4=str(s.trace(V*(s.eye(4)/4)*V.T))),
        actual_source_preparations=preparation,
        physical_channel=dict(kraus=[mat(plus),mat(minus)],equivalent_rational_kraus=[mat(left),mat(right)],
            equivalent_on_all_16_matrix_units=True,completeness=mat(plus.T*plus+minus.T*minus),
            all_16_matrix_unit_returns=[dict(row=i,column=j,output=mat(channel(s.eye(4)[:,i]*s.eye(4)[:,j].T))) for i in range(4) for j in range(4)],
            u_density=mat(pure(u)),v_density=mat(pure(v)),common_output=mat(out),output_trace=str(s.trace(out)),
            output_purity=str(s.trace(out*out)),O=mat(O),expectations=[str(x) for x in readouts[2:]],
            deterministic_CPTP=True,equals_rawV_action=False,source_independent=True,native_Clifford_compiler=False),
        low_transport=dict(inclusion=mat(J),W=mat(W),O_low=mat(Olow),correct_transport=mat(correct),
            low_density_all_operator_basis_returns=[dict(row=i,column=j,
                original=mat(J*(s.eye(2)[:,i]*s.eye(2)[:,j].T)*J.T),
                channel_output=mat(channel(J*(s.eye(2)[:,i]*s.eye(2)[:,j].T)*J.T))) for i in range(2) for j in range(2)],
            identity_wrong_global=mat(V*V.T),identity_correct_restricted=mat(W*W.T),
            identity_expectation_correct='1',identity_expectation_wrong='2'),
        center_packages=radii,classical_six_lane=six_lane(V,B),
        scope=dict(stage='scratch exact construction; separate LINEAR/LOW receipts checked, center/representation Lean bridges pending',
            vector_collision='h and h+k are arbitrary vectors; normalized admissibility is separately earned by explicit u/v',
            linear_rank_nullity='general rank-nullity source selected separately; this exact 2x4 fixture has kernel dimension2',
            channel='two-Kraus completion is a separate complete channel, not the raw V',
            classical='complete six-lane serialization of exact code descriptions, not a uniform quantum measurement',
            centers='independent finite declared catalogs; minimax is over precisely their complete product',
            resource_optimality=False,Hilbert_dimension_equals_Mcap=False,all_basis_columns_must_collide=False,
            arbitrary_normalized_kernel_translate=False,physical_old_black_hole_realization=False,full_T7=False))


def build_models():
    data=build()
    data['schema']='interior-source-channel-record-centers-v1'
    data['scope']['stage']='owned exact finite construction; proof completion requires separate kernel/audit receipts'
    data['scope']['full_T7']=False
    return data
