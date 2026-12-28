#!/usr/bin/env python3
"""Independent finite quantum projector/route/F36 certificate checker.

The all-resolution and theorem statements require separate Lean receipts.
No source producer or symbolic eigensolver is imported.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha256
from copy import deepcopy
import json
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/singularity_v1'
SOURCE=ROOT/'src/six_birds_bh/singularity.py'

SCHEMA_KEYS={'F36': ['limit', 'schema', 'scope', 'slices'], 'balanced': ['Cap_sym', 'T', 'cell_size', 'cell_trace_values', 'cells', 'depth', 'diagonal_dispersion_squared', 'eta', 'eta_is_all_complex_coefficient_supremum', 'eta_witness', 'every_cell_gram', 'no_fully_cell_localized_nonzero_vector', 'normalized_basis', 'projector', 'projector_diagonal', 'projector_dimension', 'rank_one_uniform_control', 'raw_frame', 'raw_frame_gram', 'sites', 'strict_capacity'], 'coincident': ['actual_span_dimension', 'actual_span_eta', 'actual_span_projector', 'delta', 'depth', 'difference_is_zero', 'rank2_span_or_division_by_delta_claim', 'routes_equal', 'two_route_gram_determinant'], 'geometry': ['analytic_ladder', 'coherent_route_failure_cases', 'coincident_route_controls', 'coordinate_needle_controls', 'physical_coordinate_chart', 'safe_cases', 'schema', 'scope', 'source_sha256'], 'geometry_scope': ['Cap_equals_one_implies_needle', 'F36', 'actual_unknown_quantum_route_combiner', 'all_complex_direction_readout', 'finite_capacity_alone_implies_AL', 'full_T9', 'full_route_quantifier_theorem', 'matrix_computations', 'physical_curvature_or_continuum'], 'limit': ['chart', 'classical_embedding', 'completed_zero_vector_norm_sq', 'ell', 'joint_ambient_carrier', 'joint_catalog_product_size', 'joint_missing_ambient_value', 'joint_reached', 'joint_surjective_onto_ambient', 'joint_surjective_onto_catalog_product', 'p0', 'prelimit_route_norm_sq', 'raw_factors', 'raw_obstruction_pairs', 'raw_removable', 'section_minus', 'section_plus', 'squared_factors', 'squared_removable', 'squared_signature', 'surjective', 'target', 'target_catalog'], 'needle': ['Cap_sym_expression', 'T', 'actual_dimension', 'actual_fully_localized_witness', 'cells', 'clipped_bound', 'depth', 'diagonal_dispersion_squared', 'eta', 'finite_capacity', 'projector', 'raw_frame', 'raw_frame_gram', 'sites', 'source_vector', 'strict_capacity_below_one'], 'route': ['Cap_route_expression', 'Cap_span_at_least_one', 'Cap_span_expression', 'actual_Cap_route_upper_bound', 'actual_incoherent_mixture', 'actual_population_expectations', 'actual_population_observable_diagonal', 'actual_route_dispersion_squared', 'actual_route_frame_gram', 'actual_route_frame_inverse_gram', 'actual_route_gram_determinant', 'actual_span_earned_from_route_frame', 'actual_span_projector', 'broad', 'cells', 'clipped_span_bound', 'coherent_combination_coefficients', 'coherent_span_projector_trace', 'common_norm_squared', 'delta', 'depth', 'eta_coherent_span', 'eta_route', 'eta_set_union', 'incoherent_mixture_cell_probabilities', 'incoherent_mixture_max_cell_probability', 'incoherent_mixture_probability_of_normalized_needle', 'incoherent_mixture_trace', 'minus_projector', 'mixture_probabilities_are_not_worst_direction_localization', 'needle', 'plus_projector', 'population_operator_norm', 'population_probe_unbounded_on_ladder', 'projector_difference', 'projector_difference_cubic', 'projector_difference_lambda_squared', 'projector_difference_spectrum', 'projector_difference_trace', 'projector_difference_trace_square', 'projector_mismatch_convention', 'projector_mismatch_squared', 'projector_operator_norm_difference_squared', 'raw_minus', 'raw_plus', 'route_capacity_strict', 'route_dimension', 'route_selection_does_not_allow_these_coherent_combinations', 'sites', 'span_T', 'span_dimension', 'span_dispersion_squared', 'span_needle_witness', 'strict_uniform_Cap_bound', 'unknown_quantum_state_description_or_free_postselection', 'vanishing_ladder_Cap_envelope'], 'slice': ['cells', 'delta', 'native_depth', 'observable_diagonal', 'observable_weight', 'resolution', 'route_norm_sq', 'sites', 'sources'], 'source': ['cell_masses', 'coordinate_square_upper_bound', 'density', 'localization_line', 'norm_sq', 'population_probe', 'process', 'raw', 'trace'], 'uniform': ['Cap_sym', 'T', 'eta', 'projector']}

def need(ok,label):
    if not ok:raise ValueError(label)


def schema(label,obj):need(isinstance(obj,dict) and set(obj)==set(SCHEMA_KEYS[label]),'exact record schema: '+label)


def mat(raw):return [[Q(x) for x in row] for row in raw]


def enc(a):return [[str(x) for x in row] for row in a]


def tr(a):return sum(a[i][i] for i in range(len(a)))


def adj(a):return list(map(list,zip(*a)))


def mm(a,b):return [[sum((x*y for x,y in zip(row,col,strict=True)),Q()) for col in zip(*b)] for row in a]


def ms(a,b,c=Q(1)):return [[x+c*y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]


def scale(a,c):return [[c*x for x in row] for row in a]


def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Q())


def outer(a):return [[x*y for y in a] for x in a]


def projection(columns):
    basis=[]
    for col in columns:
        v=list(col)
        for b in basis:
            coefficient=dot(v,b)/dot(b,b)
            v=[x-coefficient*y for x,y in zip(v,b,strict=True)]
        if any(v):basis.append(v)
    n=len(columns[0]);p=[[Q() for _ in range(n)] for _ in range(n)]
    for b in basis:p=ms(p,scale(outer(b),1/dot(b,b)))
    need(p==adj(p) and mm(p,p)==p,'reconstructed orthogonal projector')
    need(tr(p)==len(basis),'actual projection rank')
    return p,len(basis)


def masses(p,cells):return [sum((p[i][i] for i in cell),Q()) for cell in cells]


def dispersion(p,dimension):
    mean=Q(dimension,len(p))
    return sum(((p[i][i]-mean)**2 for i in range(len(p))),Q())


def field(row,name,value):need(row[name]==value,name)


def rational(row,name,value):need(Q(row[name])==value,name)


def matrix(row,name,value):need(mat(row[name])==value,name)


def vector(row,name,value):need(list(map(Q,row[name]))==value,name)


def chart(row,depth):
    k=2**depth;n=2*k;cells=[list(range(a,a+2)) for a in range(0,n,2)]
    field(row,'depth',depth);field(row,'sites',n);field(row,'cells',cells)
    return k,n,cells


def audit_projectors(data):
    schema('geometry',data)
    need(data['analytic_ladder']==dict(K='2^j',ambient_sites='2*K',balanced_eta='1/K',balanced_Cap='2/K ->0',route_eta='(K^2+1)/(K^3+1) ->0',delta='1/K',projector_mismatch_squared='8*delta^2*K/(K+delta^2)^2 ->0',coherent_span_eta='1 at every depth',coherent_span_Cap='2/K+sqrt(1-1/K) ->1, not0'),'exact declared ladder formulas; all-depth proof separate')
    field(data,'schema','p43-t9-projector-cell-route-v1')
    field(data,'physical_coordinate_chart','(r,s) -> 2*r+s; K=2^depth contiguous cells of size2')
    field(data,'source_sha256',sha256(SOURCE.read_bytes()).hexdigest())
    need([r['depth'] for r in data['safe_cases']]==[0,1,2,3,4],'complete balanced case coverage')
    need([r['depth'] for r in data['coherent_route_failure_cases']]==[2,3,4],'complete route case coverage')
    for row in data['safe_cases']:
        schema('balanced',row)
        schema('uniform',row['rank_one_uniform_control'])
        k,n,cells=chart(row,row['depth'])
        columns=[[Q(i%2==c) for i in range(n)] for c in range(2)]
        frame=adj(columns);p,dimension=projection(columns)
        matrix(row,'raw_frame',frame);matrix(row,'raw_frame_gram',mm(columns,frame))
        matrix(row,'projector',p);field(row,'projector_dimension',dimension)
        vector(row,'projector_diagonal',[p[i][i] for i in range(n)])
        field(row,'cell_size',2);field(row,'normalized_basis','raw_frame/sqrt(K)')
        for cell in cells:
            restricted=[frame[i] for i in cell]
            gram=scale(mm(adj(restricted),restricted),Q(1,k))
            matrix(row,'every_cell_gram',gram)
            need(gram==[[Q(1,k),0],[0,Q(1,k)]],'all complex coefficient directions have fixed ratio')
        rational(row,'eta',Q(1,k));vector(row,'eta_witness',[Q(1)]*n)
        field(row,'eta_is_all_complex_coefficient_supremum',True)
        cell_values=masses(p,cells);vector(row,'cell_trace_values',cell_values)
        rational(row,'T',max(cell_values));rational(row,'diagonal_dispersion_squared',dispersion(p,dimension))
        rational(row,'Cap_sym',Q(dimension,k));field(row,'strict_capacity',Q(dimension,k)<1)
        field(row,'no_fully_cell_localized_nonzero_vector',Q(1,k)<1)
        uniform,_=projection([[Q(1)]*n]);control=row['rank_one_uniform_control']
        matrix(control,'projector',uniform)
        for name in ['eta','T','Cap_sym']:rational(control,name,Q(1,k))
    for row in data['coherent_route_failure_cases']:
        schema('route',row)
        k,n,cells=chart(row,row['depth']);d=Q(1,k)
        a=[Q(1)]*n;w=[Q(1),Q(-1)]+[Q()]*(n-2)
        plus=[x+d*y for x,y in zip(a,w,strict=True)];minus=[x-d*y for x,y in zip(a,w,strict=True)]
        norm=dot(plus,plus);pp,_=projection([plus]);pm,_=projection([minus]);union,rank=projection([plus,minus])
        vector(row,'broad',a);vector(row,'needle',w);vector(row,'raw_plus',plus);vector(row,'raw_minus',minus)
        rational(row,'delta',d);rational(row,'common_norm_squared',norm)
        matrix(row,'plus_projector',pp);matrix(row,'minus_projector',pm);matrix(row,'actual_span_projector',union)
        frame=adj([plus,minus]);gram=mm(adj(frame),frame)
        determinant=gram[0][0]*gram[1][1]-gram[0][1]*gram[1][0]
        need(determinant>0,'actual route independence')
        inverse=scale([[gram[1][1],-gram[0][1]],[-gram[1][0],gram[0][0]]],1/determinant)
        matrix(row,'actual_route_frame_gram',gram);matrix(row,'actual_route_frame_inverse_gram',inverse)
        rational(row,'actual_route_gram_determinant',determinant)
        need(mm(mm(frame,inverse),adj(frame))==union,'source frame returns actual span projector')
        field(row,'actual_span_earned_from_route_frame',True);field(row,'route_dimension',1);field(row,'span_dimension',rank)
        eta=max(masses(pp,cells));need(eta==max(masses(pm,cells))<1,'two safe actual rays')
        rational(row,'eta_route',eta);rational(row,'eta_set_union',eta)
        q=dispersion(pp,1);rational(row,'actual_route_dispersion_squared',q)
        need(q==dispersion(pm,1) and 2*q<(1-Q(1,k))**2,'strict capacity computed without square-root rounding')
        field(row,'Cap_route_expression',f'{Q(1,k)}+sqrt(2)*sqrt({q})')
        rational(row,'actual_Cap_route_upper_bound',Q(1,k)+Q(3,k*k))
        need(2*q<=Q(9,k**4),'capacity envelope bound')
        rational(row,'strict_uniform_Cap_bound',Q(7,16));field(row,'route_capacity_strict',True)
        rational(row,'vanishing_ladder_Cap_envelope',Q(4,k))
        rational(row,'eta_coherent_span',1);vector(row,'span_needle_witness',w)
        need(mm(union,[[x] for x in w])==[[x] for x in w],'actual union contains needle')
        need(sum((w[i]*w[i] for i in cells[0]),Q())==dot(w,w)>0,'sharp fully localized direction')
        rational(row,'span_T',max(masses(union,cells)));rational(row,'span_dispersion_squared',dispersion(union,rank))
        field(row,'Cap_span_expression',f'{Q(2,k)}+sqrt({Q(k-1,k)})')
        field(row,'Cap_span_at_least_one',True);rational(row,'clipped_span_bound',1)
        mixture=scale(ms(pp,pm),Q(1,2));matrix(row,'actual_incoherent_mixture',mixture)
        rational(row,'incoherent_mixture_trace',tr(mixture));vector(row,'incoherent_mixture_cell_probabilities',masses(mixture,cells))
        rational(row,'incoherent_mixture_max_cell_probability',max(masses(mixture,cells)))
        needle_probability=tr(mm(mixture,scale(outer(w),1/dot(w,w))))
        rational(row,'incoherent_mixture_probability_of_normalized_needle',needle_probability)
        need(tr(mixture)==1 and tr(union)==2 and max(masses(mixture,cells))<1,'incoherent mixture differs from coherent span')
        field(row,'coherent_span_projector_trace','2');field(row,'mixture_probabilities_are_not_worst_direction_localization',True)
        delta=ms(pp,pm,Q(-1));square=mm(delta,delta);lam=4*k*d*d/(k+d*d)**2
        need(delta==adj(delta) and mm(square,delta)==scale(delta,lam),'actual cubic spectral certificate')
        need(tr(delta)==0 and tr(square)==2*lam and lam>0,'one positive/one negative spectral root, rest zero')
        matrix(row,'projector_difference',delta)
        for name in ['projector_operator_norm_difference_squared','projector_difference_lambda_squared']:rational(row,name,lam)
        for name in ['projector_mismatch_squared','projector_difference_trace_square']:rational(row,name,tr(square))
        rational(row,'projector_difference_trace',0)
        field(row,'projector_difference_cubic','Delta^3=lambda2*Delta')
        field(row,'projector_difference_spectrum','sqrt(lambda2),-sqrt(lambda2),0^(N-2)')
        field(row,'projector_mismatch_convention','Hilbert-Schmidt/Frobenius squared trace; NOT squared operator norm')
        weight=norm/(4*d);diag=[weight,-weight]+[Q()]*(n-2)
        vector(row,'actual_population_observable_diagonal',diag)
        values=[sum((rho[i][i]*diag[i] for i in range(n)),Q()) for rho in [pp,pm]]
        vector(row,'actual_population_expectations',values);need(values==[1,-1],'original density-observable trace signature')
        rational(row,'population_operator_norm',weight);field(row,'population_probe_unbounded_on_ladder',True)
        coefficients=[Q(1)/(2*d),Q(-1)/(2*d)];vector(row,'coherent_combination_coefficients',coefficients)
        need([coefficients[0]*x+coefficients[1]*y for x,y in zip(plus,minus,strict=True)]==w,'actual coherent combination returns needle')
        field(row,'route_selection_does_not_allow_these_coherent_combinations',True)
        field(row,'unknown_quantum_state_description_or_free_postselection',False)
    for key in ['coincident_route_controls','coordinate_needle_controls']:
        need([r['depth'] for r in data[key]]==[2,3],'complete boundary controls')
    for row in data['coincident_route_controls']:
        schema('coincident',row)
        k=2**row['depth'];p,rank=projection([[Q(1)]*(2*k)])
        field(row,'delta','0');field(row,'routes_equal',True);matrix(row,'actual_span_projector',p)
        field(row,'actual_span_dimension',rank);rational(row,'actual_span_eta',Q(1,k))
        field(row,'difference_is_zero',True);field(row,'two_route_gram_determinant','0')
        field(row,'rank2_span_or_division_by_delta_claim',False)
    for row in data['coordinate_needle_controls']:
        schema('needle',row)
        k,n,cells=chart(row,row['depth']);v=[Q(1)]+[Q()]*(n-1);p,rank=projection([v])
        vector(row,'source_vector',v);matrix(row,'raw_frame',adj([v]));matrix(row,'raw_frame_gram',[[Q(1)]])
        matrix(row,'projector',p);field(row,'actual_dimension',rank)
        rational(row,'eta',1);rational(row,'T',max(masses(p,cells)))
        q=dispersion(p,rank);rational(row,'diagonal_dispersion_squared',q)
        field(row,'Cap_sym_expression',f'{Q(1,k)}+sqrt(2)*sqrt({q})')
        need(2*q>=(1-Q(1,k))**2,'finite capacity fails the strict gate')
        field(row,'finite_capacity',True);field(row,'strict_capacity_below_one',False)
        field(row,'clipped_bound','1');field(row,'actual_fully_localized_witness',True)
    scope=data['scope'];schema('geometry_scope',scope)
    for key in ['finite_capacity_alone_implies_AL','Cap_equals_one_implies_needle','actual_unknown_quantum_route_combiner','physical_curvature_or_continuum','full_T9']:field(scope,key,False)
    field(scope,'matrix_computations','exact Fraction')
    field(scope,'all_complex_direction_readout','actual cell Gram identity; Lean bridge pending')
    field(scope,'full_route_quantifier_theorem','pending general actual projector localization proof')
    field(scope,'F36','separate P43_T9_F36 packet')
    return dict(balanced_cases=5,route_cases=3,boundary_controls=4,actual_span_not_mixture=True,operator_vs_HS_factor_two=True)


def audit_f36(data,geometry):
    schema('F36',data)
    schema('limit',data['limit'])
    field(data,'schema','p43-t9-f36-exact-v1')
    need(data['scope']==dict(
        carrier='finite family of actual normalized source trajectories; resolution j uses native depth j+2',
        completion='reached product/coordinatewise limits in Nat->Real; not normalized quantum states or a CPTP completion',
        readout='actual finite normalized-density expectation of the same source-independent scaled diagonal population observable',
        probe_bound='observable weights diverge; no uniformly bounded observable or finite-shot exact discrimination claim',
        geometry='declared regular subcarrier only; no curvature or smooth-spacetime recognition claim',
        ladder='same a+/-delta*w normalized native routes; finite slices do not substitute for all-resolution Lean proof',
        repair='joint limit/target records preserve original target; squaring is a distinct lossy changed-target control'),
        'F36 physical/topology/resource scope')
    slices=data['slices'];need([r['resolution'] for r in slices]==[0,1,2,3],'four actual resolution slices')
    targets=None
    by_depth={r['depth']:r for r in geometry['coherent_route_failure_cases']}
    for j,row in enumerate(slices):
        schema('slice',row)
        k=2**(j+2);n=2*k;d=Q(1,k);norm=2*k+2*d*d;weight=norm/(4*d)
        field(row,'native_depth',j+2);field(row,'cells',k);field(row,'sites',n)
        rational(row,'delta',d);rational(row,'route_norm_sq',norm);rational(row,'observable_weight',weight)
        diag=[weight,-weight]+[Q()]*(n-2);vector(row,'observable_diagonal',diag)
        need([s['process'] for s in row['sources']]==['smooth','plus','minus'],'complete actual process family')
        values=[]
        for index,source in enumerate(row['sources']):
            schema('source',source)
            if index==0:v=[Q(i==2) for i in range(n)]
            else:v=[Q(1)+(1 if index==1 else -1)*d*(int(i==0)-int(i==1)) for i in range(n)]
            p,rank=projection([v]);need(rank==1,'actual normalized pure density')
            vector(source,'raw',v);rational(source,'norm_sq',dot(v,v));matrix(source,'density',p)
            rational(source,'trace',tr(p));need(tr(p)==1,'normalized density')
            cells=[list(range(i,i+2)) for i in range(0,n,2)]
            vector(source,'cell_masses',masses(p,cells));rational(source,'localization_line',max(masses(p,cells)))
            value=sum((p[i][i]*diag[i] for i in range(n)),Q());values.append(value)
            rational(source,'population_probe',value)
            bound=Q(1) if index==0 else Q(2,k)
            rational(source,'coordinate_square_upper_bound',bound)
            need(max(p[i][i] for i in range(n))<=bound,'actual coordinate escape bound')
            if j+2 in by_depth and index:
                key='plus_projector' if index==1 else 'minus_projector'
                need(enc(p)==by_depth[j+2][key],'same density in localization and singular-limit packets')
        need(values==[0,1,-1],'source-derived signature')
        if targets is None:targets=values
        else:need(values==targets,'exact target constant at every recorded resolution')
    limit=data['limit'];ell=[1,0,0]
    field(limit,'ell',ell);field(limit,'surjective',True);need(set(ell)=={0,1},'onto reached limit chart')
    vector(limit,'target',targets);field(limit,'chart',['allzero-local-vector-data','basis-e2'])
    obstruction=[[a,b] for a in range(3) for b in range(3) if ell[a]==ell[b] and targets[a]!=targets[b]]
    field(limit,'raw_obstruction_pairs',obstruction)
    factors=[f for f in product(targets,repeat=2) if all(f[ell[i]]==targets[i] for i in range(3))]
    field(limit,'raw_factors',[list(map(str,f)) for f in factors]);need(not factors,'original target cannot descend')
    squared=[v*v for v in targets];vector(limit,'squared_signature',squared)
    square_factors=[list(map(str,f)) for f in product([Q(),Q(1)],repeat=2) if all(f[ell[i]]==squared[i] for i in range(3))]
    field(limit,'squared_factors',square_factors)
    field(limit,'classical_embedding',[1]);field(limit,'p0','plus')
    field(limit,'raw_removable',False);field(limit,'squared_removable',True)
    for key,section in [('section_plus',[1,0]),('section_minus',[2,0])]:
        field(limit,key,section);need(all(ell[section[q]]==q for q in range(2)),'section right inverse')
    reached=[[ell[i],str(targets[i])] for i in range(3)];field(limit,'joint_reached',reached)
    need(len({tuple(x) for x in reached})==3,'repair retains all three target histories')
    vector(limit,'target_catalog',targets)
    field(limit,'joint_catalog_product_size',len(set(ell))*len(set(targets)))
    field(limit,'joint_ambient_carrier','Bool x Real')
    field(limit,'joint_surjective_onto_catalog_product',False)
    field(limit,'joint_surjective_onto_ambient',False)
    missing=limit['joint_missing_ambient_value']
    need(missing==[1,'1'] and missing not in reached and missing[0] in ell and Q(missing[1]) in targets,
        'actual missing tuple in finite catalogue and infinite ambient')
    field(limit,'prelimit_route_norm_sq','1');field(limit,'completed_zero_vector_norm_sq','0')
    return dict(resolutions=4,full_densities=12,actual_quantum_readout_targets=list(map(str,targets)),same_source_cross_checks=6,all_resolution_limit_claim=False)


def mutation_checks(geometry,f36):
    cases=[
        ('geometry',('full_T9_verified',),True),
        ('geometry',('analytic_ladder','route_eta'),'1 at every depth'),
        ('geometry',('analytic_ladder','coherent_span_Cap'),'0 ->0'),
        ('geometry',('safe_cases',0,'physical_curvature_verified'),True),
        ('geometry',('safe_cases',2,'projector',0,0),'0'),
        ('geometry',('safe_cases',1,'strict_capacity'),True),
        ('geometry',('coherent_route_failure_cases',0,'actual_route_gram_determinant'),'0'),
        ('geometry',('coherent_route_failure_cases',0,'projector_operator_norm_difference_squared'),'0'),
        ('geometry',('coherent_route_failure_cases',0,'actual_population_observable_diagonal',0),'0'),
        ('geometry',('coherent_route_failure_cases',0,'incoherent_mixture_trace'),'2'),
        ('geometry',('coherent_route_failure_cases',0,'eta_coherent_span'),'1/4'),
        ('geometry',('coincident_route_controls',0,'actual_span_dimension'),2),
        ('geometry',('coordinate_needle_controls',0,'strict_capacity_below_one'),True),
        ('geometry',('scope','physical_curvature_or_continuum'),True),
        ('f36',('slices',0,'native_depth'),0),
        ('f36',('slices',0,'sources',1,'density',0,1),'0'),
        ('f36',('slices',0,'observable_diagonal',0),'0'),
        ('f36',('limit','surjective'),False),
        ('f36',('limit','raw_removable'),True),
        ('f36',('limit','joint_reached'),[[1,'0'],[0,'1'],[0,'1']]),
        ('f36',('limit','completed_zero_vector_norm_sq'),'1'),
        ('f36',('limit','joint_ambient_carrier'),'finite Bool x three-element target catalogue'),
        ('f36',('limit','joint_surjective_onto_ambient'),True),
        ('f36',('scope','geometry'),'physical curvature singularity resolved'),
    ]
    rejected=[]
    for which,path,value in cases:
        bad=deepcopy(geometry if which=='geometry' else f36);node=bad
        for key in path[:-1]:node=node[key]
        node[path[-1]]=value
        try:
            if which=='geometry':audit_projectors(bad)
            else:audit_f36(bad,geometry)
        except (ValueError,KeyError,IndexError,TypeError):rejected.append([which,list(path)])
        else:raise AssertionError('false certificate accepted: '+str(path))
    return rejected


F=Q

def require(ok, why):
    if not ok: raise ValueError(why)


def law(raw):
    require(isinstance(raw,list) and all(isinstance(x,str) for x in raw),"exact rational array")
    p=list(map(F,raw))
    require(len(p)==2 and min(p)>=0 and sum(p)==1,'actual normalized nonnegative law')
    return p


def distance(p,q):
    # For two normalized rows, TV equals the one-coordinate absolute gap.
    value=abs(p[0]-q[0])
    require(2*value==sum(abs(p[a]-q[a]) for a in range(2)),'TV normalization identity')
    return value


def evolve(p,k): return [p[0]*k[0][a]+p[1]*k[1][a] for a in range(2)]


def closed_keys(value, expected, label):
    require(isinstance(value,dict) and set(value)==set(expected),label+' closed keyset')


def audit(data):
    closed_keys(data, {'schema','scope','kernel','row_TV','dobrushin','strict','uniform','laws','transitions','all_pairs','sharp_biases','identity_control'}, 'model')
    def no_floats(value):
        require(not isinstance(value,float),'no floating point as exact certificate')
        if isinstance(value,dict):
            for item in value.values(): no_floats(item)
        elif isinstance(value,list):
            for item in value: no_floats(item)
    no_floats(data)
    require(data['schema']=='p43-t9-crowding-v1','schema')
    require(data['scope']=={
        'probabilities':'actual nonnegative normalized finite real laws; exact rational fixture values',
        'generic':'Lean contraction/separation/uniqueness quantifies over all finite nonempty real-law carriers',
        'kernel':'independently declared two-state Markov control; not derived inward focusing or geometry',
        'physical':'no singularity, curvature, or quantum-channel identification',
        'stationarity':'generic theorem asserts at most one stationary law under strict contraction; this fixture constructs uniform'},'scope')
    k=[law(row) for row in data['kernel']]
    require(k==[[F(3,4),F(1,4)],[F(1,4),F(3,4)]],'actual independent kernel')
    rows=[[distance(a,b) for b in k] for a in k]
    require([[F(v) for v in r] for r in data['row_TV']]==rows,'actual row TV')
    coeff=max(v for r in rows for v in r)
    require(F(data['dobrushin'])==coeff==F(1,2) and data['strict'] is True,'actual max-row coefficient')
    uniform=law(data['uniform'])
    require(uniform==[F(1,2),F(1,2)] and evolve(uniform,k)==uniform,'constructed stationary law')
    laws=[law(row) for row in data['laws']]
    require(laws==[[F(a,16),F(16-a,16)] for a in range(17)],'complete finite law grid')
    steps=[evolve(p,k) for p in laws]
    require([law(row) for row in data['transitions']]==steps,'actual stochastic updates')
    require([i for i,p in enumerate(laws) if p==steps[i]]==[8],'only uniform stationary on finite grid')
    require(len(data['all_pairs'])==17**2,'complete pair coverage')
    for index,row in enumerate(data['all_pairs']):
        closed_keys(row, {'p','q','before','after','coefficient_times_before'}, 'contraction pair')
        i,j=divmod(index,17)
        require((row['p'],row['q'])==(i,j),'pair source indexing')
        before,after=distance(laws[i],laws[j]),distance(steps[i],steps[j])
        require(F(row['before'])==before and F(row['after'])==after,'actual pair distances')
        require(F(row['coefficient_times_before'])==coeff*before==after,'returned exact contraction')
    require(len(data['sharp_biases'])==17,'sharp family coverage')
    for index,row in enumerate(data['sharp_biases']):
        closed_keys(row, {'delta','p','q','p_step','q_step','p_epsilon','q_epsilon','separation','theorem_floor','saturates'}, 'bias pair')
        delta=F(index,32)
        p,q=law(row['p']),law(row['q'])
        require(F(row['delta'])==delta and p==[F(1,2)+delta,F(1,2)-delta] and q==p[::-1],'actual opposite biases')
        ps,qs=evolve(p,k),evolve(q,k)
        require(law(row['p_step'])==ps and law(row['q_step'])==qs,'actual bias evolution')
        ep,eq=distance(p,ps),distance(q,qs)
        sep=distance(p,q)
        require(F(row['p_epsilon'])==ep==delta/2 and F(row['q_epsilon'])==eq==delta/2,'true epsilon stability')
        require(F(row['separation'])==sep==2*delta,'true stable-law separation')
        require(1-coeff>0,'strict division gate')
        floor=2*ep/(1-coeff)
        require(F(row['theorem_floor'])==floor==sep and row['saturates'] is True,'actual sharp theorem return')
    control=data['identity_control']
    closed_keys(control, {'kernel','dobrushin','strict','stationary_laws','transitions','separation','epsilon','theorem_applicable','positive_denominator','counterfactual_totalized_zero_floor'}, 'identity control')
    ik=[law(row) for row in control['kernel']]
    require(ik==[[F(1),F()],[F(),F(1)]],'actual identity process')
    lam=max(distance(a,b) for a in ik for b in ik)
    require(F(control['dobrushin'])==lam==1 and control['strict'] is False,'identity strict-gate failure')
    fixed=[law(row) for row in control['stationary_laws']]
    require(fixed==ik and [law(row) for row in control['transitions']]==[evolve(p,ik) for p in fixed]==fixed,'two actual distinct stationary laws')
    require(F(control['separation'])==distance(*fixed)==1 and F(control['epsilon'])==0,'identity statistical counterexample')
    require(control['theorem_applicable'] is False and control['positive_denominator'] is False,'no division by zero theorem use')
    require(F(control['counterfactual_totalized_zero_floor'])==0,'Lean totalized-division control')


def mutations(model):
    attacks=[
        lambda p:p.__setitem__('dobrushin','1/4'),
        lambda p:p['kernel'][0].__setitem__(0,'1'),
        lambda p:p['all_pairs'][1].__setitem__('after','0'),
        lambda p:p['sharp_biases'][-1].__setitem__('p_epsilon','0'),
        lambda p:p['sharp_biases'][3].__setitem__('separation','0'),
        lambda p:p['sharp_biases'][1]['p_step'].__setitem__(0,'1/2'),
        lambda p:p['identity_control'].__setitem__('strict',True),
        lambda p:p['identity_control'].__setitem__('theorem_applicable',True),
        lambda p:p['identity_control']['transitions'][1].__setitem__(0,'1'),
        lambda p:p['scope'].__setitem__('kernel','derived inward focusing geometry'),
        lambda p:p.__setitem__('full_T9_verified',True),
        lambda p:p['sharp_biases'][1].__setitem__('physical_quantum_completion',True)]
    for attack in attacks:
        wrong=deepcopy(model);attack(wrong)
        try: audit(wrong)
        except (ValueError,TypeError,KeyError,IndexError): pass
        else: raise AssertionError('accepted corruption')
    return len(attacks)


def check_payload(data):
    def exact_numbers(value):
        need(not isinstance(value,float),'no floating-point certificate values')
        if isinstance(value,dict):
            for item in value.values():exact_numbers(item)
        elif isinstance(value,list):
            for item in value:exact_numbers(item)
    exact_numbers(data)
    need(set(data)=={'schema','geometry','completion','crowding','scope'},'closed outer certificate schema')
    field(data,'schema','finite-singularity-models-v1')
    need(data['scope']==dict(finite_quantum_substrate=True,physical_curvature_map=False,
        normalized_quantum_state_completion=False,uniformly_bounded_probe=False,
        exact_finite_shot_signature_discrimination=False,full_T9=False,
        proof_claim='all-resolution and generic claims require separate audited Lean returns'),
        'finite certificate scientific scope')
    audit(data['crowding'])
    return dict(geometry=audit_projectors(data['geometry']),completion=audit_f36(data['completion'],data['geometry']),
        statistical_crowding=dict(laws=17,contraction_pairs=289,sharp_biases=17,identity_gate_control=True),full_T9=False)


def expected_sources():
    return set(['src/six_birds_bh/singularity.py','src/six_birds_bh/crowding.py','scripts/run_singularity_models.py',
        'scripts/check_singularity_models.py','scripts/check_t9_sources.py','tests/test_singularity.py',
        'docs/sources/P43_T9_SOURCE_SELECTION.json','docs/sources/P43_T9_PROMOTION.json',
        'docs/sources/P43_T9_TOY_CONSTRUCTION.json','docs/sources/P43_T9_CHECKER_CONSTRUCTION.json',
        'lean/SixBirdsBH/Singularity/Crowding.lean','lean/SixBirdsBH/Singularity/TheoryReturn.lean']+
        [str(p.relative_to(ROOT)) for folder in ['Localization','Completion'] for p in (ROOT/'lean/SixBirdsBH/Singularity'/folder).rglob('*.lean')]+
        [str(p.relative_to(ROOT)) for p in (ROOT/'lean/vendor/antilocalization').rglob('*.lean')])


def check_manifest(data,manifest=None):
    if manifest is None:manifest=json.loads((BASE/'manifest.json').read_text())
    need(set(manifest)=={'sources','artifacts'},'manifest schema')
    need(set(manifest['sources'])==expected_sources(),'source coverage')
    need(set(manifest['artifacts'])=={'certificates/singularity_v1/models.json'},'artifact coverage')
    for name,digest in (manifest['sources']|manifest['artifacts']).items():
        need(sha256((ROOT/name).read_bytes()).hexdigest()==digest,'hash: '+name)
    field(data['geometry'],'source_sha256',sha256(SOURCE.read_bytes()).hexdigest())


def main():
    data=json.loads((BASE/'models.json').read_text());check_manifest(data)
    print(json.dumps(check_payload(data),sort_keys=True))
if __name__=='__main__':main()
