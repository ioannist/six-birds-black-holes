#!/usr/bin/env python3
"""Independent rational reconstruction of source/channel/record/minimax data.
No producer or SymPy import. The frozen baseline audit is strengthened below
with exact fixture coverage, original readouts and complete certificate checks.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import re
from copy import deepcopy
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/interior_v1'

def need(b,message):
    if not b:raise ValueError(message)


def M(raw):return [[Q(v) for v in row] for row in raw]


def T(A):return list(map(list,zip(*A)))


def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in T(B)] for row in A]


def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]


def I(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]


def outer(a):return [[x*y for y in a] for x in a]


def trace(A):return sum(A[i][i] for i in range(len(A)))


def MV(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]


def audit(data):
    V=M(data['linear']['V']);u=list(map(Q,data['linear']['normalized_u']));v=list(map(Q,data['linear']['normalized_v']))
    need(sum(x*x for x in u)==sum(x*x for x in v)==1 and sum(x*y for x,y in zip(u,v))==0,'normalized orthogonal actual states')
    need(MV(V,u)==MV(V,v)==[1,0],'actual raw linear collision')
    need(mul(V,T(V))==[[2,0],[0,2]],'wrong global identity transport')
    need(M(data['linear']['VV_transpose'])==mul(V,T(V)),'claimed VV adjoint')
    for row in data['linear']['kernel_basis']:need(MV(V,list(map(Q,row)))==[0,0],'actual explicit kernel')
    k0,k1=map(M,data['physical_channel']['equivalent_rational_kraus'])
    need(add(mul(T(k0),k0),mul(T(k1),k1))==I(4),'actual channel complete')
    def channel(A):return add(mul(mul(k0,A),T(k0)),mul(mul(k1,A),T(k1)))
    need(channel(outer(u))==channel(outer(v))==M(data['physical_channel']['common_output']),'actual whole-density channel collision')
    need(outer(u)!=outer(v),'actual physical states distinct beyond vector/global phase')
    need(trace(channel(outer(u)))==1,'actual CPTP output trace')
    for row in data['physical_channel']['all_16_matrix_unit_returns']:
        A=[[Q(int(i==row['row'] and j==row['column'])) for j in range(4)] for i in range(4)]
        need(channel(A)==M(row['output']),'complete quantum operator basis return')
    for row in data['actual_source_preparations']:
        U=M(row['unitary']);need(mul(T(U),U)==I(4),'actual source preparation unitary')
        need(MV(U,[1,0,0,0])==list(map(Q,row['output'])),'actual source preparation output')
    states={'e0':[Q(1),Q(0),Q(0),Q(0)],'e1':[Q(0),Q(1),Q(0),Q(0)],'u':u,'v':v}
    rows=data['center_packages']
    for row in rows:
        outputs=[states[name][0]**2 for name in row['source_names']]
        raw=row['name'].startswith('rawV_')
        actual=[list(map(str,MV(V,states[name]))) if raw else [[str(v) for v in r] for r in channel(outer(states[name]))] for name in row['source_names']]
        need(row['actual_coarse_outputs']==actual,'independent actual source code-output diagram')
        need(row['coarse_mode']==('raw linear vector' if raw else 'actual completed channel density'),'coarse view typing')
        need(all((row['coarse'][i]==row['coarse'][j])==(actual[i]==actual[j]) for i in range(len(actual)) for j in range(len(actual))),
            'actual code-output equality iff coarse fiber')
        need(row['actual_output_equality_iff_coarse_fiber'] is True,'actual coarse chart flag')
        need(list(map(Q,row['readouts']))==outputs,'actual Tr(rho O) source readout')
        radii=[];diameters=[];catalogs=[];labels=[];local=[];representatives=[]
        for fiber in row['fibers']:
            c=fiber['fiber'];labels.append(c);indices=[i for i,v in enumerate(row['coarse']) if v==c]
            need(fiber['source_indices']==indices,'actual coarse fibers')
            K=list(map(Q,fiber['allowed_centers']));catalogs.append(K)
            errs=[max(abs(k-outputs[i]) for i in indices) for k in K]
            r=min(errs);D=max(abs(outputs[i]-outputs[j]) for i in indices for j in indices)
            radii.append(r);diameters.append(D);local.append(errs)
            rep=any(center==outputs[x] for center in K for x in indices);representatives.append(rep)
            need(fiber['own_output_representative_gate']==rep,'actual finite own-output representative gate')
            need(list(map(Q,fiber['center_errors']))==errs and Q(fiber['radius'])==r and Q(fiber['diameter'])==D,'true finite per-fiber minmax')
            for cert in fiber['critical_candidates']:
                x=row['source_names'].index(cert['source']);k=Q(cert['center'])
                need(x in indices and Q(cert['loss'])==abs(k-outputs[x])==errs[K.index(k)],'offending source for actual allowed center')
        R=max(radii);D=max(diameters)
        need(Q(row['radius'])==R and Q(row['diameter'])==D,'global exact radius/diameter')
        assignments=[]
        for choices in product(*catalogs):
            errors=[abs(choices[labels.index(row['coarse'][i])]-h) for i,h in enumerate(outputs)]
            assignments.append((list(map(str,choices)),max(errors)))
        need(min(e for _,e in assignments)==R,'exhaustive independent catalog product minimax')
        need(row['all_optimal_factors']==[f for f,e in assignments if e==R],'complete global optimizer set')
        for threshold in row['threshold_product_laws']:
            eta=Q(threshold['tolerance']);truef=[f for f,e in assignments if e<=eta]
            valid=[[str(k) for k,e in zip(K,es) if e<=eta] for K,es in zip(catalogs,local)]
            need(truef==threshold['valid_factors']==[list(f) for f in product(*valid)],'all-tolerance finite product equality')
            need(threshold['exists']==(R<=eta),'existence iff declared tolerance reaches exact R')
        critical=row['fibers'][labels.index(row['critical_fiber'])]
        need(Q(critical['radius'])==R and all(Q(c['loss'])>=R for c in row['critical_certificate']),'critical-fiber universal lower bound')
        need(D<=2*R,'actual metric lower sandwich')
        need(row['representative_gate']==all(representatives),'actual global own-output gate')
        if all(representatives):need(R<=D,'upper sandwich with declared gate')
    need(rows[0]['radius']=='3/5' and not rows[0]['radius_equals_half_diameter'],'endpoint-center radius is diameter, not assumedhalf')
    need(rows[1]['radius']=='3/10','adding allowed midpoint actually changes radius')
    need(rows[2]['radius']=='0','low source exact surrogate')
    need(rows[4]['radius']=='24/25' and rows[4]['diameter']=='3/5' and not rows[4]['representative_gate'],'actual own-output-gate failure')
    need(len(rows[5]['all_optimal_factors'])==4,'complete optimizer product includes locally nonminimizing loose fiber')
    six=data['classical_six_lane'];need(six['Mcap']==114681 and six['hilbert_code_dimension']==2,'classical capacity not Hilbert dimension')
    codebook=[outer([V[j][i] for j in range(2)]) for i in range(4)]
    def decode_image(image):
        need(len(image)==6 and all(not image[i] for i in [2,3,4,5]),'all six lanes parsed')
        control=list(image[0]);pos=0
        def get_nat():
            nonlocal pos
            n=0
            while pos<len(control) and control[pos]:n+=1;pos+=1
            need(pos<len(control),'terminated unary control integer');pos+=1;return n
        time=get_nat();count=get_nat();used=[[get_nat(),get_nat()] for _ in range(count)]
        need(pos==len(control),'complete control parse, no omitted trailing artifact')
        need(len(image[1])==2,'working lane fixed two-bit density description code')
        index=2*int(image[1][0])+int(image[1][1])
        return dict(code_density=[[str(v) for v in row] for row in codebook[index]],account=used,time=time)
    def handle_density(endpoint,read_index):
        # Recompute the code index by equality of ACTUAL rational density matrices.
        index=next(i for i,rho in enumerate(codebook) if rho==M(endpoint['code_density']))
        return bool((index>>(1-read_index))&1)
    for row in six['rows']:
        trace_=row['actual_uniform_acquisition_trace'];buf=[];account=[];clock=0
        for history_index,bit in enumerate(row['history']):
            buf.insert(0,bit);account.insert(0,[history_index,1]);clock+=1
            need(trace_[history_index+1]['buffer']==buf and trace_[history_index+1]['account']==account and trace_[history_index+1]['time']==clock,'actual uniform acquire run')
        h=2*int(buf[1])+int(buf[0]);code=[V[j][h] for j in range(2)]
        need(M(row['endpoint']['code_density'])==outer(code),'classical endpoint has actual density description')
        loaded=decode_image(row['six_lane_image'])
        need(loaded==row['loaded']==row['endpoint'],'independently parsed complete six-lane endpoint roundtrip')
        actual_reads=[handle_density(loaded,i) for i in [0,1]]
        need(actual_reads==row['handler_reads']==row['history'],'actual loaded-density handler uniform classical reads')
        need([len(lane) for lane in row['six_lane_image']]==six['widths'],'all six lanes counted')
    tiny=six['too_small_control'];i,j=tiny['collision_histories'];read=tiny['differing_read']
    need(i!=j and i[read]!=j[read] and tiny['Mcap']==1,'actual finite collision checker read witness')
    need(six['pairwise_quantum_transition_probabilities'][0][2]=='9/25','nonorthogonal quantum code sources forbid inherited quantum decoder claim')
    return dict(actual_normalized_source_pair=True,actual_CPTP=True,all_matrix_unit_returns=16,
        finite_center_packages=len(rows),radius_cases=[r['radius'] for r in rows],classical_complete_images=4,
        pure_quantum_readfaithful_claim=False,new_Lean_kernel_check='separate LINEAR/LOW receipts; this audit is exact Fraction computation')


def adversarial_checks(data):
    tests=[]
    for fraud in ['working_code','control_clock','control_account','hidden_program','trailing_control','coarse_code','representative_gate']:
        bad=deepcopy(data)
        if fraud=='working_code':bad['classical_six_lane']['rows'][0]['six_lane_image'][1][0]=True
        elif fraud=='control_clock':bad['classical_six_lane']['rows'][0]['six_lane_image'][0][0]=False
        elif fraud=='control_account':bad['classical_six_lane']['rows'][0]['six_lane_image'][0][6]=False
        elif fraud=='hidden_program':bad['classical_six_lane']['rows'][0]['six_lane_image'][2]=[True]
        elif fraud=='trailing_control':bad['classical_six_lane']['rows'][0]['six_lane_image'][0].append(False)
        elif fraud=='coarse_code':bad['center_packages'][4]['actual_coarse_outputs'][2]=bad['center_packages'][4]['actual_coarse_outputs'][0]
        else:
            p=bad['center_packages'][4];p['representative_gate']=True
            for f in p['fibers']:f['own_output_representative_gate']=True
        try:audit(bad)
        except (ValueError,StopIteration):tests.append(fraud)
        else:raise ValueError('independent audit accepted '+fraud)
    return tests


PACKAGE_NAMES = ['normalized_collision_pair','collision_with_allowed_midpoint',
    'low_exact','rawV_expanded_fixed_low_centers','CPTP_expanded_fixed_low_centers',
    'CPTP_finite_center_product']
CATALOGS = [[[Q(1,25),Q(16,25)]],[[Q(1,25),Q(17,50),Q(16,25)]],
    [[Q(1)],[Q(0)]],[[Q(1)],[Q(0)]],[[Q(1)],[Q(0)],[Q(1)]],
    [[Q(1)],[Q(0),Q(1,5)],[Q(1,25),Q(16,25)]]]


def check_payload(data):
    """Reconstruct the declared fixtures before trusting supplied summaries."""
    need(set(data)=={'schema','source_sha256','linear','actual_source_preparations','physical_channel','low_transport','center_packages','classical_six_lane','scope'},'complete top-level schema')
    need(data['schema']=='interior-source-channel-record-centers-v1','schema')
    linear=data['linear'];ch=data['physical_channel'];low=data['low_transport']
    V=[[Q(1),Q(0),Q(3,5),Q(4,5)],[Q(0),Q(1),Q(4,5),Q(-3,5)]]
    need(M(linear['V'])==V,'fixed independent nonisometric matrix')
    u=[Q(1,5),Q(-2,5),Q(4,5),Q(2,5)]
    v=[Q(4,5),Q(2,5),Q(-1,5),Q(2,5)]
    need(list(map(Q,linear['normalized_u']))==u and list(map(Q,linear['normalized_v']))==v,'fixed source pair')
    need(linear['rank']==linear['nullity']==2,'surjective two-row matrix and nullity two')
    need(M(linear['orthogonal_R'])==[r[2:] for r in V],'fixed R block')
    kernel=M(linear['kernel_basis'])
    need(len(kernel)==2 and all(len(k)==4 for k in kernel),'complete two-dimensional kernel basis')
    need(kernel[0][2]*kernel[1][3]-kernel[0][3]*kernel[1][2]!=0,'independent kernel vectors')
    need(list(map(Q,linear['common_raw_linear_image']))==[1,0],'actual common raw linear image')
    need([list(map(Q,k)) for k in linear['distinct_four_basis_columns']]==[[V[j][i] for j in range(2)] for i in range(4)],'actual complete basis-column images')
    need(len({tuple(k) for k in linear['distinct_four_basis_columns']})==4,'basis-column distinctness')
    need(Q(linear['rawV_matrixunit_trace_0'])==Q(linear['rawV_trace_of_I4_over4'])==1,'actual raw trace controls')
    need(linear['rawV_is_isometry'] is False and linear['rawV_is_quantum_channel'] is False,'raw V scope')
    need(Q(linear['u_norm_squared'])==Q(linear['v_norm_squared'])==1 and Q(linear['inner_product'])==0,'normalization fields')
    need(list(map(Q,linear['kernel_difference']))==[a-b for a,b in zip(u,v)],'actual kernel difference')
    k0=[[Q(1),Q(0),Q(0),Q(0)],[Q(0),Q(1),Q(0),Q(0)]]
    k1=[[Q(0),Q(0),Q(3,5),Q(4,5)],[Q(0),Q(0),Q(4,5),Q(-3,5)]]
    need(list(map(M,ch['equivalent_rational_kraus']))==[k0,k1],'fixed complete channel')
    def sqrt_two_coefficient(text):
        if text=='0':return Q(0)
        found=re.fullmatch(r'(-?)(?:(\d+)\*)?sqrt\(2\)(?:/(\d+))?',text)
        need(found is not None,'exact quadratic coefficient syntax')
        sign,numerator,denominator=found.groups()
        return (-1 if sign else 1)*Q(int(numerator or '1'),int(denominator or '1'))
    quadratic=[[[sqrt_two_coefficient(x) for x in row] for row in op] for op in ch['kraus']]
    plus=[[x/2 for x in row] for row in V]
    minus=[[x/2 if j<2 else -x/2 for j,x in enumerate(row)] for row in V]
    need(quadratic==[plus,minus],'actual quadratic two-Kraus family and environment rotation')
    need(ch['equivalent_on_all_16_matrix_units'] is True,'full quantum equivalence flag')
    def channel(A):return add(mul(mul(k0,A),T(k0)),mul(mul(k1,A),T(k1)))
    need(M(ch['completeness'])==I(4),'completeness payload')
    need(M(ch['u_density'])==outer(u) and M(ch['v_density'])==outer(v),'actual full source densities')
    output=channel(outer(u))
    need(Q(ch['output_trace'])==trace(output)==1 and Q(ch['output_purity'])==trace(mul(output,output)),'mixed output invariants')
    O=[[Q(int(i==j==0)) for j in range(4)] for i in range(4)]
    need(M(ch['O'])==O and list(map(Q,ch['expectations']))==[Q(1,25),Q(16,25)],'actual fixed observable')
    units=ch['all_16_matrix_unit_returns']
    need(len(units)==16 and {(r['row'],r['column']) for r in units}==set(product(range(4),repeat=2)),'complete operator-unit coverage')
    need(ch['deterministic_CPTP'] is True and ch['source_independent'] is True and ch['equals_rawV_action'] is False,'channel typing')
    need(ch['native_Clifford_compiler'] is False,'unearned native compiler')
    preparations=data['actual_source_preparations']
    need([r['name'] for r in preparations]==['u','v'],'complete source-preparation coverage')
    for row,state in zip(preparations,[u,v],strict=True):
        need(row['input_basis']==0 and list(map(Q,row['output']))==state,'preparation returns actual named state')
    J=[[Q(1),Q(0)],[Q(0),Q(1)],[Q(0),Q(0)],[Q(0),Q(0)]]
    need(M(low['inclusion'])==J and M(low['W'])==I(2),'actual low restriction')
    compression=mul(mul(T(J),O),J)
    need(M(low['O_low'])==M(low['correct_transport'])==compression,'compressed observable transport')
    need(M(low['identity_wrong_global'])==[[2,0],[0,2]] and M(low['identity_correct_restricted'])==I(2),'wrong global transport control')
    need(Q(low['identity_expectation_correct'])==1 and Q(low['identity_expectation_wrong'])==2,'wrong transport scalar return')
    low_units=low['low_density_all_operator_basis_returns']
    need(len(low_units)==4 and {(r['row'],r['column']) for r in low_units}==set(product(range(2),repeat=2)),'phase-sensitive low operator coverage')
    for row in low_units:
        A=[[Q(int(i==row['row'] and j==row['column'])) for j in range(2)] for i in range(2)]
        encoded=mul(mul(J,A),T(J))
        need(M(row['original'])==encoded and M(row['channel_output'])==channel(encoded)==A,'all-operator low return')
        need(trace(mul(encoded,O))==trace(mul(A,compression)),'actual observable trace return')
    packages=data['center_packages']
    need([r['name'] for r in packages]==PACKAGE_NAMES,'all six declared center fixtures')
    for row,catalogs in zip(packages,CATALOGS,strict=True):
        need(row['independent_catalogs'] is True,'independent product-catalog declaration')
        names=['u','v'] if row['name'] in PACKAGE_NAMES[:2] else ['e0','e1'] if row['name']=='low_exact' else ['e0','e1','u','v']
        coarse=['collision','collision'] if names==['u','v'] else ['e0','e1'] if len(names)==2 else ['e0','e1','e0','e0'] if row['name'].startswith('rawV_') else ['e0','e1','collision','collision']
        need(row['source_names']==names and row['coarse']==coarse,'actual fixture carrier and fibers')
        labels=list(dict.fromkeys(coarse))
        need([f['fiber'] for f in row['fibers']]==labels,'complete reached-fiber coverage')
        need([list(map(Q,f['allowed_centers'])) for f in row['fibers']]==catalogs,'independent fixed admissible catalogs')
        for fiber,K in zip(row['fibers'],catalogs,strict=True):
            outputs=[Q(row['readouts'][i]) for i in fiber['source_indices']]
            errors=[max(abs(k-h) for h in outputs) for k in K]
            need(list(map(Q,fiber['outputs']))==outputs,'fiber readout coverage')
            need(list(map(Q,fiber['local_minimizers']))==[k for k,e in zip(K,errors) if e==min(errors)],'complete local minimizers')
            panel=fiber['critical_candidates']
            need(len(panel)==len(K) and list(map(Q,[c['center'] for c in panel]))==K,'complete critical center panel')
            for cert in panel:
                need(cert['source'] in row['source_names'],'critical witness belongs to actual source carrier')
                x=row['source_names'].index(cert['source'])
                need(x in fiber['source_indices'] and Q(cert['readout'])==Q(row['readouts'][x]),'critical witness actual readout return')
        assignments=list(product(*catalogs));actual=[]
        for factor in assignments:
            losses=[abs(factor[labels.index(c)]-Q(h)) for c,h in zip(coarse,row['readouts'],strict=True)]
            actual.append(dict(centers=list(map(str,factor)),losses=list(map(str,losses)),error=str(max(losses))))
        need(row['all_factors']==actual,'complete factor table with actual losses')
        radius=Q(row['radius']);diameter=Q(row['diameter'])
        need(row['radius_equals_half_diameter']==(radius==diameter/2),'half-diameter flag')
        expected_thresholds=sorted({Q(0),radius,diameter,diameter/2,Q(3,10),Q(3,5),Q(24,25),Q(1)})
        need(list(map(Q,[r['tolerance'] for r in row['threshold_product_laws']]))==expected_thresholds,'finite threshold panel coverage')
        for threshold in row['threshold_product_laws']:
            eta=Q(threshold['tolerance']);valid=[r['centers'] for r in actual if Q(r['error'])<=eta]
            need(threshold['count']==len(valid) and threshold['valid_factors']==valid,'threshold factor cardinality')
            expected_valid=[[str(k) for k in K if max(abs(k-Q(row['readouts'][i])) for i in fiber['source_indices'])<=eta] for K,fiber in zip(catalogs,row['fibers'],strict=True)]
            need(threshold['fiber_valid_centers']==expected_valid,'threshold fiber center product')
        critical=next(f for f in row['fibers'] if f['fiber']==row['critical_fiber'])
        need(row['critical_certificate']==critical['critical_candidates'],'critical panel actual source return')
    six=data['classical_six_lane'];rows=six['rows']
    need(six['representation_carrier']=='classical exact rational code-density descriptions plus account/time, not arbitrary quantum states','classical representation semantics')
    need(six['lane_names']==['control','working','program','decoder','advice','accessible'],'complete six-lane interpretation')
    need(six['widths']==[13,2,0,0,0,0] and six['bounded_string_capacities']==[16383,7,1,1,1,1],'variable-length string capacities')
    need(six['history_stage']==2 and six['history_count']==len(rows)==4,'concrete two-stage carrier')
    need([r['history'] for r in rows]==[list(b) for b in product([False,True],repeat=2)],'complete unknown-history family')
    need(six['Ncap']==sum(w+1 for w in six['widths'])+1==22 and 2**22>six['Mcap'],'sufficient universal capacity exclusion stage')
    for h,row in enumerate(rows):
        need(row['original_basis_label']==h and row['required_reads']==row['history'],'actual source label and required reads')
        need(row['actual_code_density']==row['endpoint']['code_density'],'complete description return')
        need(row['endpoint']['account']==[[1,1],[0,1]] and row['endpoint']['time']==2,'sealed complete endpoint')
        steps=row['actual_uniform_acquisition_trace']
        need(len(steps)==3 and steps[0]==dict(buffer=[],account=[],time=0),'actual acquisition start')
        for i,step in enumerate(steps[1:]):
            need(step['event']==dict(kind='install',stage=i,key=[i,1]) and step['reply']==row['history'][i],'actual released source event')
        need(row['acquisition_endpoint_maps_to_actual_code_description'] is True and row['one_pass_account_contains_all_keys'] is True,'earned acquisition flags')
    codebook=[outer([V[j][i] for j in range(2)]) for i in range(4)]
    overlaps=[[str(trace(mul(a,b))) for b in codebook] for a in codebook]
    need(six['pairwise_quantum_transition_probabilities']==overlaps,'all nonorthogonal transition probabilities')
    need(len({json.dumps(r['six_lane_image']) for r in rows})==4 and six['endpoints_injective'] is True and six['complete_roundtrip'] is True,'actual complete image injection')
    need(six['loader_has_history_or_world_argument'] is False and six['arbitrary_quantum_readfaithful_decoder'] is False and six['capacity_is_hilbert_dimension'] is False,'record vs quantum access boundary')
    need(six['source_free_required_reads'] is True,'source-free required read claim')
    tiny=six['too_small_control']
    need(tiny['widths']==[0]*6 and tiny['all_images']==[[[] for _ in range(6)] for _ in range(4)],'actual too-small image table')
    need(tiny['complete_roundtrip_possible'] is False and tiny['readfaithful_possible'] is False,'incomplete-control scope')
    need(tiny['history_count']==4 and tiny['same_image'] is True,'too-small family and collision assertion')
    collision=tiny['collision_histories'];read=tiny['differing_read']
    need(len(collision)==2 and all(type(read) is int and read in range(2) and len(h)==2 and all(type(b) is bool for b in h) and h in [r['history'] for r in rows] for h in collision),'collision belongs to two-bit source and required Fin2 reads')
    need(collision[0]!=collision[1] and collision[0][read]!=collision[1][read],'actual required read separates collision')
    omitted=six['omitted_working_lane_control']
    need(omitted==dict(same_control_clock_account=True,working_lane_removed=True,all_four_images_equal=True,complete_roundtrip=False),'omitted readable working-lane control')
    need(len({json.dumps([r['six_lane_image'][0]]+[[]]+r['six_lane_image'][2:]) for r in rows})==1,'actual image collision after working-lane deletion')
    for name in ['resource_optimality','Hilbert_dimension_equals_Mcap','all_basis_columns_must_collide','arbitrary_normalized_kernel_translate','physical_old_black_hole_realization','full_T7']:
        need(data['scope'][name] is False,'scientific scope boundary: '+name)
    expected_scope=dict(
        stage='owned exact finite construction; proof completion requires separate kernel/audit receipts',
        vector_collision='h and h+k are arbitrary vectors; normalized admissibility is separately earned by explicit u/v',
        linear_rank_nullity='general rank-nullity source selected separately; this exact 2x4 fixture has kernel dimension2',
        channel='two-Kraus completion is a separate complete channel, not the raw V',
        classical='complete six-lane serialization of exact code descriptions, not a uniform quantum measurement',
        centers='independent finite declared catalogs; minimax is over precisely their complete product',
        resource_optimality=False,Hilbert_dimension_equals_Mcap=False,all_basis_columns_must_collide=False,
        arbitrary_normalized_kernel_translate=False,physical_old_black_hole_realization=False,full_T7=False)
    need(data['scope']==expected_scope,'exact scientific scope contract')
    result=audit(data)
    result['new_Lean_kernel_check']='not asserted by JSON checker; proof claims require separate owned Lean/audit receipts'
    result['quantum_readout_vs_classical_description_distinct']=True
    result['threshold_scope']='exact finite certificate panel; all nonnegative rational thresholds proved separately in Lean'
    return result


def expected_manifest_sources():
    return set(['src/six_birds_bh/interior.py','scripts/run_interior_models.py',
        'scripts/check_interior_models.py','scripts/check_interior_sources.py',
        'tests/test_interior.py','docs/sources/P41_INTERIOR_SOURCE_SELECTION.json',
        'docs/sources/P41_INTERIOR_PROMOTION.json','docs/sources/P41_INTERIOR_TOY_CONSTRUCTION.json',
        'review/exploration/P40_T7_MODELS.py','review/exploration/P40_T7_AUDIT.py']+
        [str(p.relative_to(ROOT)) for p in (ROOT/'lean/SixBirdsBH/Interior').rglob('*.lean')]+
        [str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/flattening').rglob('*.lean')])


def check_manifest(data,manifest=None):
    if manifest is None:manifest=json.loads((BASE/'manifest.json').read_text())
    need(set(manifest)=={'sources','artifacts'},'manifest schema')
    need(set(manifest['sources'])==expected_manifest_sources(),'complete independent source manifest coverage')
    need(set(manifest['artifacts'])=={'certificates/interior_v1/models.json'},'complete artifact manifest coverage')
    for name,digest in manifest['sources'].items():
        need(sha256((ROOT/name).read_bytes()).hexdigest()==digest,'source hash: '+name)
    for name,digest in manifest['artifacts'].items():
        need(sha256((ROOT/name).read_bytes()).hexdigest()==digest,'artifact hash: '+name)
    need(data['source_sha256']==sha256((ROOT/'src/six_birds_bh/interior.py').read_bytes()).hexdigest(),'model source binding')


def main():
    data=json.loads((BASE/'models.json').read_text())
    check_manifest(data)
    print(json.dumps(check_payload(data),sort_keys=True))


if __name__=='__main__':main()

