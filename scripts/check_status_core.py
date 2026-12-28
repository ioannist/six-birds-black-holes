#!/usr/bin/env python3
"""Independent exact P51 audit. Stdlib/Fraction only; never imports producer/SymPy.

Arithmetic is Q(sqrt(2),i). Source columns are propagated by amplitude-pair
updates, and partial traces scan equal discarded coordinates. The universal
code/cap exclusions are source-bound Lean claims, not extrapolation from the
finite ancillary samples. CLI audits a model then exercises corruptions.
"""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import argparse
import copy
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
LEAVES = ('STATUS_CORE','NONORTHOGONAL','READOUT','SOURCE','SOURCE_NATIVE',
          'SOURCE_WORD','NATIVE_LANGUAGE','HIDDEN_SOURCE','HADAMARD_SOURCE',
          'ORIGINAL_HIDDEN','STATUS_ASSEMBLY')
CHECKPOINTS = ('P51_IMPLEMENTATION_CHECKPOINT.json','P51_STATUS_ACCEPTANCE_CHECKPOINT.json',
               'P51_CHANNEL_SOURCE_SELECTION.json','P51_STATUS_BINDINGS.json')
STATUSES = ['noSemantic','noCode','overBudget','accessible']

class AuditError(ValueError): pass

def require(ok, where):
    if not ok: raise AuditError(where)

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()

# Tuple arithmetic; no symbolic simplifier or floating approximation.
def q(a=0,b=0,c=0,d=0): return tuple(map(F,(a,b,c,d)))
Z,O,S2,J = q(),q(1),q(0,1),q(0,0,1)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def rp(x,y): return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def mul(x,y):
    a,b=rp(x[:2],y[:2]),rp(x[2:],y[2:])
    c,d=rp(x[:2],y[2:]),rp(x[2:],y[:2])
    return (a[0]-b[0],a[1]-b[1],c[0]+d[0],c[1]+d[1])
def conj(x): return (x[0],x[1],-x[2],-x[3])
def scale(x,r): return tuple(a*F(r) for a in x)
def total(xs):
    t=Z
    for x in xs: t=add(t,x)
    return t

def zeros(r,c=None): return [[Z for _ in range(r if c is None else c)] for _ in range(r)]
def eye(n):
    m=zeros(n)
    for i in range(n):m[i][i]=O
    return m

def dag(m): return [[conj(m[i][j]) for i in range(len(m))] for j in range(len(m[0]))]
def mm(a,b):
    require(len(a[0])==len(b),'internal matrix dimensions')
    return [[total(mul(a[i][k],b[k][j]) for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
def ma(a,b): return [[add(x,y) for x,y in zip(r,s)] for r,s in zip(a,b)]
def ms(a,r): return [[scale(x,r) for x in row] for row in a]
def tr(m):return total(m[i][i] for i in range(len(m)))
def ket(n,i):
    a=zeros(n,1);a[i][0]=O;return a

def pure(v):
    require(mm(dag(v),v)==[[O]],'internal vector normalization')
    return mm(v,dag(v))
def col(m,j):return [[r[j]] for r in m]
def enc(m):return [[[str(x) for x in z] for z in row] for row in m]
def es(x):return [str(a) for a in x]
def rat(x):
    require(x[1:]==(F(0),F(0),F(0)),'expected rational scalar')
    return str(x[0])
def bit(i,n,w):return (i>>(n-1-w))&1
def projected(i,n,ws):
    out=0
    for w in ws:out=out*2+bit(i,n,w)
    return out

def partial(m,n,keep):
    lost=[w for w in range(n) if w not in keep]
    a=zeros(1<<len(keep))
    for i in range(1<<n):
        for j in range(1<<n):
            if projected(i,n,lost)==projected(j,n,lost):
                r,s=projected(i,n,keep),projected(j,n,keep)
                a[r][s]=add(a[r][s],m[i][j])
    return a

def gram(ops):
    g=zeros(len(ops[0][0]))
    for k in ops:g=ma(g,mm(dag(k),k))
    return g

def channel(ops,rho):
    out=zeros(len(ops[0]))
    for k in ops:out=ma(out,mm(mm(k,rho),dag(k)))
    return out

H=[[q(0,F(1,2)),q(0,F(1,2))],[q(0,F(1,2)),q(0,F(-1,2))]]
X=[[Z,O],[O,Z]]
ZZ=[[O,Z],[Z,q(-1)]]
G={'h':H,'x':X,'z':ZZ,'s':[[O,Z],[Z,J]],'sdg':[[O,Z],[Z,neg(J)]],
   't':[[O,Z],[Z,q(0,F(1,2),0,F(1,2))]],
   'tdg':[[O,Z],[Z,q(0,F(1,2),0,F(-1,2))]]}
SWAP=[['cx',0,1],['cx',1,0],['cx',0,1]]
OVER=SWAP+[['sdg',0],['h',0],['tdg',0],['h',0],['s',0],
           ['h',0],['cx',1,0],['h',0],
           ['sdg',0],['h',0],['t',0],['h',0],['s',0]]

def propagate(n,word):
    columns=[]
    for c in range(1<<n):
        v=[O if i==c else Z for i in range(1<<n)]
        for tok in word:
            if tok[0]=='cx':
                u=[Z]*(1<<n)
                for i,z in enumerate(v):u[i^((1<<(n-1-tok[2])) if bit(i,n,tok[1]) else 0)]=z
            else:
                g=G[tok[0]];mask=1<<(n-1-tok[1]);u=v[:]
                for i in range(1<<n):
                    if not i&mask:
                        u[i]=add(mul(g[0][0],v[i]),mul(g[0][1],v[i|mask]))
                        u[i|mask]=add(mul(g[1][0],v[i]),mul(g[1][1],v[i|mask]))
            v=u
        columns.append(v)
    return [[columns[c][r] for c in range(1<<n)] for r in range(1<<n)]

def inverse(word):
    inv={'h':'h','s':'sdg','sdg':'s','t':'tdg','tdg':'t','x':'x','z':'z'}
    return [t[:] if t[0]=='cx' else [inv[t[0]],t[1]] for t in reversed(word)]

# Structural comparison forbids unknown fields and bool/int type confusion.
def equal(got,want,path='model'):
    require(type(got) is type(want),path+': type')
    if isinstance(want,dict):
        require(set(got)==set(want),path+': closed keys')
        for k in want:equal(got[k],want[k],path+'.'+k)
    elif isinstance(want,list):
        require(len(got)==len(want),path+': list length')
        for i,(a,b) in enumerate(zip(got,want)):equal(a,b,f'{path}[{i}]')
    else:require(got==want,path+': value')

def source(sid,n,word,primary,formal):
    u=propagate(n,word)
    require(mm(dag(u),u)==eye(1<<n),'source word unitarity')
    # Independent closed-form phase check, including unused original columns.
    if sid=='overlapping':
        h=q(0,F(1,2));target=[[O,Z,Z,Z],[Z,Z,h,h],[Z,O,Z,Z],[Z,Z,h,neg(h)]]
        require(u==target,'sixteen-gate controlled-H-after-SWAP phases')
    rows=[];dens=[]
    for d in range(2):
        v=col(u,d<<(n-1));p=pure(v);cur=partial(p,n,[0]);dens.append(cur)
        rows.append({'original_diary':d,'input_basis_index':d<<(n-1),
            'input_ket':enc(ket(1<<n,d<<(n-1))),'input_density':enc(pure(ket(1<<n,d<<(n-1)))),
            'evolved_ket':enc(v),'evolved_density':enc(p),'current_radiation_density':enc(cur),
            'inaccessible_complement_density':enc(partial(p,n,list(range(1,n))))})
    blocks=[[0,1]] if dens[0]==dens[1] else [[0],[1]];sem=len(blocks)==2
    cp=mm(dens[0],dens[1]);gp=mm(pure(col(u,0)),pure(col(u,1<<(n-1))))
    require(gp==zeros(1<<n),'global diary sources orthogonal')
    return {'id':sid,'qubits':n,'basis_order':'big endian, wire0=A diary; wire1=B fixed0 when present',
        'original_diary_wire':0,'formation_qubits':0,'fixed_zero_wires':list(range(1,n)),
        'emission_order':list(range(n)),'current_cut':1,'current_radiation_wires':[0],
        'current_hole_wires':list(range(1,n)),'primary_Clifford_LegalSchedule':primary,
        'formal_original_source':formal,'word':word,'source_bill':{'serial_primitives':len(word),
        'T_or_Tdg':sum(t[0] in ('t','tdg') for t in word),'CX':sum(t[0]=='cx' for t in word)},
        'unitary':enc(u),'unitary_gram':enc(mm(dag(u),u)),
        'all_phase_fixed_columns':[enc(col(u,j)) for j in range(1<<n)],'original_rows':rows,
        'current_density_fibers':blocks,'semantic_factor_exists':sem,
        'reached_density_factor':[{'density':enc(dens[i]),'original_target':i} for i in range(2)] if sem else None,
        'semantic_split_pair':None if sem else [0,1],'current_pair_product':enc(cp),
        'current_trace_overlap':rat(tr(cp)),'global_pair_product':enc(gp)},dens,u

def decoder(hrows):
    effects=[pure(col(H,b)) for b in range(2)]
    require(ma(*effects)==eye(2),'X projectors complete')
    instr=[]
    for b,o in product(range(2),repeat=2):instr.append([[effects[b][o][i] for i in range(2)]])
    ops=[];labels=[]
    for b,o,r,c in product(range(2),repeat=4):
        k=zeros(2)
        if b==r==c:k[r]=effects[b][o][:]
        ops.append(k);labels.append({'label':[b,o,r,c],'operator':enc(k)})
    require(gram(instr)==gram(ops)==eye(2),'actual instrument/readout complete')
    resp=[]
    for d,rho in enumerate(hrows):
        branch=[mm(mm(p,rho),p) for p in effects];probs=[tr(b) for b in branch]
        record=zeros(2)
        for b in range(2):record[b][b]=probs[b]
        require(channel(ops,rho)==record==pure(ket(2,d)),'actual X decoder source return')
        resp.append({'original_diary':d,'program_branches_before_output_trace':[enc(p) for p in branch],
        'visible_history_law':[rat(p) for p in probs],'recorded_after_output_discard':enc(record),
        'complete_readout_channel_output':enc(channel(ops,rho))})
    handlers=[]
    for f in product(range(2),repeat=2):
        laws=[[str(int(f[d]==b)) for b in range(2)] for d in range(2)]
        handlers.append({'function_table':list(f),'laws_by_original_diary':laws,
                         'correct_for_all_original_diaries':f==(0,1)})
    units=[]
    for i,j in product(range(2),repeat=2):
        e=zeros(2);e[i][j]=O
        units.append({'input_matrix_unit':[i,j],'output':enc(channel(ops,e))})
    return {'id':'xCode','listing_cap':0,'listing_depth':1,'actual_ancillas':0,
        'word':[['measure',[[0,'x']]]],'quantum_output_selected':[],'free_history_handler':[0,1],
        'history_convention':'native (one measured qubit outcome, PUnit tail); charted by outcome0/1',
        'actual_bill':{'fresh_ancillas':0,'instructions':1,'gate_layers':0,'measurement_rounds':1,'T_count':0},
        'measurement_effects':[enc(p) for p in effects],'measurement_completeness':enc(ma(*effects)),
        'realized_instrument_operators':[{'label':list(label),'operator':enc(k)} for label,k in zip(product(range(2),repeat=2),instr)],
        'realized_instrument_gram':enc(gram(instr)),'complete_readout_operators':labels,
        'complete_readout_gram':enc(gram(ops)),
        'readout_channel_is_a_denotational_representation_not_an_extra_runtime_bill':True,
        'original_H_responses':resp,'all_four_single_round_free_handlers':handlers,
        'all_four_logical_matrix_unit_returns':units}

def zero_cases(rows):
    cases=[]
    for a in range(3):
        n=a+1;prep=zeros(1<<n,2);prep[0][0]=O;prep[1<<a][1]=O
        for sz in range(n+1):
            for keep in combinations(range(n),sz):
                lost=[w for w in range(n) if w not in keep];ops=[]
                # Compose restrictions directly on the two prepared basis columns.
                for t in range(1<<len(lost)):
                    k=zeros(1<<sz,2)
                    for d in range(2):
                        idx=d<<a
                        if projected(idx,n,lost)==t:k[projected(idx,n,keep)][d]=O
                    ops.append(k)
                require(gram(ops)==eye(2),'zero-word trace channel complete')
                returns=[]
                for sid,rr in rows.items():
                    for d,rho in enumerate(rr):
                        joint=mm(mm(prep,rho),dag(prep));out=partial(joint,n,keep)
                        require(channel(ops,rho)==out and tr(out)==O,'zero-word output physical return')
                        returns.append({'source_id':sid,'original_diary':d,'quantum_output_density':enc(out),
                            'visible_empty_history_law':['1'],'all_two_free_unit_history_handlers':[
                                {'handler_value':b,'output_law':[str(int(v==b)) for v in range(2)],
                                 'correct_for_this_original_diary':b==d} for b in range(2)]})
                cases.append({'actual_ancillas':a,'actual_instructions':0,'output_selected':list(keep),
                    'complement_order':lost,'fresh_zero_preparation_isometry':enc(prep),
                    'output_trace_after_preparation_operators':[enc(k) for k in ops],
                    'completeness_gram':enc(gram(ops)),'source_returns':returns})
    return {'finite_ancilla_widths':[0,1,2],'cases':cases,'visible_history_cardinality':1,
        'all_free_handlers_of_this_history':[[0],[1]],
        'free_handler_may_read_quantum_output_density_description':False,
        'finite_caps_exhaust_all_unbounded_caps':False,
        'all_cap_authority':'SixBirdsBH.Research.P51NativeStatus.zero_depth_constant'}

def controls(rr,u):
    bad=[[Z,Z],[Z,q(2)]];fac=[[Z,Z],[Z,S2]];comp=[[O,Z],[Z,q(-1)]]
    require(mm(dag(fac),fac)==bad,'PSD fake effect factor')
    e0=ma(ms(eye(2),F(1,2)),[[mul(sub(ZZ[i][j],X[i][j]),q(0,F(1,4))) for j in range(2)] for i in range(2)])
    e1=ma(eye(2),ms(e0,-1));eset=[e0,e1]
    require(all(mm(e,e)==e and dag(e)==e for e in eset),'approximate projectors')
    success=[tr(mm(eset[d],rr[d])) for d in range(2)]
    require(success==[q(F(1,2),F(1,4))]*2,'approximate exact probabilities')
    require(F(2)>F(1)**2,'sqrt(2)>1 exact squared certificate')
    inv=propagate(2,inverse(OVER));require(inv==dag(u),'global inverse word')
    returns=[]
    for d in range(2):
        restored=mm(mm(inv,pure(col(u,2*d))),dag(inv))
        require(restored==pure(ket(4,2*d)),'global inverse original return')
        returns.append({'original_diary':d,'returned_full_density':enc(restored)})
    return {'nonpositive_complement':{'candidate_effect':enc(bad),'positive_effect_factor':enc(fac),
        'claimed_exact_scalar_readings':[rat(tr(mm(bad,r))) for r in rr],'complement':enc(comp),
        'negative_witness_basis_index':1,'negative_witness_expectation':'-1','valid_complete_binary_effect':False},
        'exact_is_not_approximate':{'predicate':'per-input classical correct-label probability >=1-epsilon',
        'epsilon':'1/4','effects':[enc(e) for e in eset],'positive_Gram_factors':[enc(e) for e in eset],
        'complete_effect_sum':enc(ma(*eset)),'per_diary_success':[es(v) for v in success],
        'success_minus_threshold':[es(sub(v,q(F(3,4)))) for v in success],
        'strict_gap_certificate':'(sqrt(2)-1)/4>0 since sqrt(2)>1',
        'native_program_or_depth_claim':False,'coherent_fidelity_claim':False},
        'global_inverse_is_not_current_radiation_decoder':{'word':inverse(OVER),'inverse_unitary':enc(inv),
        'required_accessible_wires':[0,1],'current_accessible_wires':[0],'current_cut_admissible':False,
        'full_original_returns':returns}}


def bindings():
    out={}
    for name in LEAVES:
        sp=f'review/exploration/P51_{name}.lean';cp=f'review/exploration/P51_{name}_CHECK.json'
        d=json.loads((ROOT/cp).read_text())
        require(d['terminal_exit']==0 and d['source_sha256']==sha(ROOT/sp),cp+': current checked source')
        for key in ('log','olean'):
            require(sha(ROOT/d[key])==d[key+'_sha256'],cp+': '+key+' hash')
        require(set(d['axioms_subset'])<= {'propext','Classical.choice','Quot.sound'},cp+': axioms')
        log=(ROOT/d['log']).read_text()
        require('sorryAx' not in log and 'Lean.ofReduceBool' not in log and '\nerror:' not in log,cp+': clean log')
        require(len(d['queried_roots'])==log.count('depends on axioms')+log.count('does not depend on any axioms'),cp+': actual root count')
        out[sp]={'sha256':sha(ROOT/sp),'check_receipt':cp,'check_sha256':sha(ROOT/cp),'queried_roots':d['queried_roots']}
    require(sum(len(x['queried_roots']) for x in out.values())==70,'70 checked roots')
    return out

SCOPE={
 'four_actual_exact_classical_status_fixtures':True,'same_unbounded_native_language_for_all_four':True,
 'source_preparation_in_decoder_budget':False,'quantum_gate_depth_equals_instruction_depth':False,
 'full_history_functions_are_free':True,'zero_instruction_free_handler_can_read_quantum_density_description':False,
 'NoCode_source_is_primary_Clifford_LegalSchedule':False,'unbounded_no_code_inferred_from_bounded_enumeration':False,
 'positive_tolerance_readout_excluded':False,'approximate_control_is_coherent_fidelity':False,
 'unknown_is_fifth_mathematical_status':False,'bounded_failure_decides_no_code_or_over_budget':False,
 'all_primary_partial_cut_decoders_compiled':False,'complete_Theorem_C_or_ensemble_status_sequence':False,
 'certificate_alone_proves_full_P3_STATUS':False,'full_goal_complete':False}
MATH_SCOPE={
 'branch':'exact classical original-diary readout at one fixed current-radiation cut',
 'semantic':'factor on actual reached radiation-density labels; not physical density-description access',
 'code_type':'Sigma cap Nat, Sigma depth Nat, MultiCode Unit Bool cap depth',
 'budget':'actual fresh-zero ancilla width and actual charged instruction count',
 'instructions':'gate layers plus nonempty local X/Z measurement rounds',
 'free_processing':'every fixed function of the whole retained native history',
 'unbounded_authority':'checked structural proof-source roots; finite arithmetic is corroboration',
 'NoCode_source':'explicit Clifford+T extension; not primary Clifford LegalSchedule',
 'epistemic_unknown':'None means no accepted status assertion at that evidence grade'}


def expected():
    specs=[('hidden_swap',2,SWAP,True,'P51_ORIGINAL_HIDDEN: ClassicalWires(Unit,Fin0,Unit), hiddenSchedule, actual cut1 accessSet={A}'),
           ('overlapping',2,OVER,False,'P51_SOURCE_WORD: original|d,0>, common16primitive source extension, emitA retainB'),
           ('hadamard',1,[['h',0]],True,'Decoding.oneDiarySchedule/oneClassicalRadiation: original terminal classical diary')]
    sources=[];rows={};us={}
    for sid,n,w,p,desc in specs:
        s,r,u=source(sid,n,w,p,desc);sources.append(s);rows[sid]=r;us[sid]=u
    cases=[]
    ss=[('hidden_swap',False,False,False,0,'original_no_semantic_status','original equal-density split plus actual code soundness'),
        ('overlapping',True,False,False,0,'no_code_example','complete positive-effect obstruction plus actual all-cap/depth native channel'),
        ('hadamard',True,True,False,0,'over_budget_example','explicit xCode exists; actual zero-instruction history is singleton'),
        ('hadamard',True,True,True,1,'accessible_example','same explicit xCode fits actual0fresh/1instruction bill')]
    for label,(sid,sem,has,within,d,root,evidence) in zip(STATUSES,ss):
        flags={'noSemantic':not sem,'noCode':sem and not has,'overBudget':has and not within,'accessible':within}
        require(sum(flags.values())==1,'partition exclusivity')
        cases.append({'mathematical_status':label,'source_id':sid,'budget':{'fresh_ancillas':0,'instructions':d},
        'semantic_factor':sem,'has_unbounded_native_code':has,'has_native_code_within_actual_budget':within,
        'exclusive_status_flags':flags,'code_witness':'xCode' if has else None,'evidence_kind':evidence,
        'structural_root':'SixBirdsBH.Research.P51NativeStatus.'+root,'accepted_report_may_be_unknown':None})
    limited={'semantic_established':True,'budget':{'fresh_ancillas':0,'instructions':0},'bounded_feasible':False,
             'included_finite_existence_witness':None,'included_unbounded_exclusion_certificate':None}
    return {'schema':'p51-native-status-models-v1','field':'Q(sqrt(2),i)',
        'entry_encoding':'[a,b,c,d] rational strings = a+b*sqrt(2)+i*(c+d*sqrt(2))',
        'mathematical_scope':MATH_SCOPE,'sources':sources,'x_decoder':decoder(rows['hadamard']),
        'zero_instruction_controls':zero_cases(rows),'four_status_fixtures':cases,
        'H_budget_grid':[{'fresh_ancilla_budget':a,'instruction_budget':d,'within_budget':d>=1,
        'mathematical_status':'accessible' if d>=1 else 'overBudget'} for a,d in product(range(4),range(5))],
        'H_all_Nat_budget_return':{'formula':'AtBudget(A,D) iff1<=D for all A,D:Nat',
        'root':'SixBirdsBH.Research.P51NativeStatus.h_at_budget_iff','finite_grid_proves_universal_formula':False},
        'outer_listing_bounds_controls':[{'word':[],'listing_cap':4,'listing_depth':7,'actual_ancillas':0,
        'actual_instructions':0,'fits_budget_0_0':True,'correct_on_H':False},
        {'word':[['measure',[[0,'x']]]],'listing_cap':3,'listing_depth':7,'actual_ancillas':0,
        'actual_instructions':1,'fits_budget_0_0':False,'fits_budget_0_1':True,'correct_on_H':True}],
        'epistemic_bounded_failure_control':[{'source_id':sid,'same_limited_report':dict(limited),
        'accepted_status_report':None,'actual_mathematical_status':label} for sid,label in [('hadamard','overBudget'),('overlapping','noCode')]],
        'mathematical_statuses':STATUSES,'physical_controls':controls(rows['overlapping'],us['overlapping']),
        'coverage':{'actual_source_families':3,'original_source_returns':6,'full_matrix_columns':10,
        'complete_readout_matrix_units':4,'X_round_free_handlers':4,'zero_instruction_output_selections':14,
        'zero_instruction_actual_source_outputs':84,'H_budget_grid_rows':20,'mathematical_outcomes':4},
        'scope':SCOPE,'metadata':{'producer_path':'src/six_birds_bh/statuses.py',
        'producer_sha256':sha(ROOT/'src/six_birds_bh/statuses.py'),'proof_sources':bindings(),
        'checkpoint_sources':{'review/exploration/'+n:sha(ROOT/'review/exploration'/n) for n in CHECKPOINTS}}}


def audit(model,want=None):
    equal(model,expected() if want is None else want)
    return model['coverage']

def corruptions(model,want):
    tests=[]
    def test(name,edit):
        m=copy.deepcopy(model);edit(m)
        try:audit(m,want)
        except AuditError as e:tests.append({'name':name,'rejected':True,'diagnostic':str(e)})
        else:raise AuditError('mutation accepted: '+name)
    def phase(m):
        # Flip UNUSED source column1 coherently; Gram and original columns unchanged.
        s=m['sources'][1]
        for row in s['unitary']:
            row[1]=[str(-F(x)) for x in row[1]]
        s['all_phase_fixed_columns'][1]=[[row[1]] for row in s['unitary']]
    test('unused_source_column_phase_not_just_original_densities',phase)
    test('current_cut_cannot_read_inaccessible_B',lambda m:m['sources'][1]['original_rows'][1].update(current_radiation_density=m['sources'][1]['original_rows'][1]['inaccessible_complement_density']))
    test('drop_zero_private_Kraus_labels_changes_actual_typed_family',lambda m:m['x_decoder']['complete_readout_operators'].pop())
    test('nonzero_readout_Kraus_entry_corruption',lambda m:m['x_decoder']['complete_readout_operators'][0]['operator'][0].__setitem__(0,['1','0','0','0']))
    test('free_constant_handler_falsely_correct',lambda m:m['x_decoder']['all_four_single_round_free_handlers'][0].update(correct_for_all_original_diaries=True))
    test('quantum_output_description_side_channel',lambda m:m['zero_instruction_controls'].update(free_handler_may_read_quantum_output_density_description=True))
    test('measurement_not_charged_as_instruction',lambda m:m['x_decoder']['actual_bill'].update(instructions=0))
    test('outer_listing_bound_not_actual_budget',lambda m:m['outer_listing_bounds_controls'][0].update(fits_budget_0_0=False))
    test('secondary_CT_source_inflated_to_primary_Clifford',lambda m:m['sources'][1].update(primary_Clifford_LegalSchedule=True))
    test('finite_zero_samples_misused_as_all_cap_proof',lambda m:m['zero_instruction_controls'].update(finite_caps_exhaust_all_unbounded_caps=True))
    test('PSD_effect_without_PSD_complement',lambda m:m['physical_controls']['nonpositive_complement'].update(valid_complete_binary_effect=True))
    test('approximate_classical_readout_is_not_coherent_claim',lambda m:m['physical_controls']['exact_is_not_approximate'].update(coherent_fidelity_claim=True))
    test('global_inverse_has_inaccessible_wire',lambda m:m['physical_controls']['global_inverse_is_not_current_radiation_decoder'].update(current_cut_admissible=True))
    test('epistemic_unknown_is_not_fifth_status',lambda m:m['mathematical_statuses'].append('unknown'))
    test('bounded_failure_cannot_classify_unbounded_exclusion',lambda m:m['epistemic_bounded_failure_control'][0].update(accepted_status_report='noCode'))
    test('strict_closed_schema_unknown_scientific_field',lambda m:m['sources'][0].update(hidden_access=True))
    return tests


