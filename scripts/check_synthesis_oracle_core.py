#!/usr/bin/env python3
"""Independent P53 numerical auditor: stdlib exact rationals, no producer import.

This implementation independently assembles physical permutation columns,
projective records and full-source correctness, and uses a recursive tuple-tree
interpreter. Ordered finite vocabularies corroborate the bound; only the frozen
Lean proofs provide all-depth/all-n authority. The author implemented the P53
proofs but did not implement the producer audited here.
"""
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import argparse
import copy
import hashlib
import json
import re
import tempfile

ROOT=Path(__file__).resolve().parents[1]
PRODUCER='src/six_birds_bh/synthesis_oracle.py'
STANDARD={'propext','Classical.choice','Quot.sound'}
CHART=((True,True),(True,False),(False,True),(False,False))
PARITY=(2,1,0,3);IDENTITY=(0,1,2,3);SWAP=(0,2,1,3)
MASKS=tuple(product((False,True),repeat=2))

class AuditError(ValueError):pass

def need(p,where):
    if not p:raise AuditError(where)

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read_json(path):
    def obj(pairs):
        out={}
        for k,v in pairs:
            need(k not in out,'duplicate JSON field: '+k);out[k]=v
        return out
    def bad(x):raise AuditError('nonfinite JSON constant: '+x)
    return json.loads(Path(path).read_text(),object_pairs_hook=obj,parse_constant=bad)

def same(got,want,path='model'):
    need(type(got) is type(want),path+': exact type')
    if type(want) is dict:
        need(set(got)==set(want),path+': closed keys')
        for k in want:same(got[k],want[k],path+'.'+k)
    elif type(want) is list:
        need(len(got)==len(want),path+': length')
        for i,(a,b) in enumerate(zip(got,want)):same(a,b,f'{path}[{i}]')
    else:need(got==want,path+': value')

def matrix(n,m=None):return [[Fraction(0) for _ in range(n if m is None else m)] for _ in range(n)]
def unit(n):
    a=matrix(n)
    for i in range(n):a[i][i]=Fraction(1)
    return a

def adj(a):return [list(col) for col in zip(*a)]
def compose(a,b):
    need(len(a[0])==len(b),'internal matrix shape')
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))),Fraction(0)) for j in range(len(b[0]))] for i in range(len(a))]
def outer(v):return [[x*y for y in v] for x in v]
def strings(a):return [[str(x) for x in row] for row in a]
def tr(a):return sum((a[i][i] for i in range(len(a))),Fraction(0))
def physical(pair):return 2*int(pair[0])+int(pair[1])
def coord(z,q):return CHART[z][q]


def build_sources():
    zops=[outer([Fraction(int(i==j)) for i in range(4)]) for j in range(4)]
    gram=matrix(4)
    for op in zops:
        g=compose(adj(op),op)
        for i,j in product(range(4),repeat=2):gram[i][j]+=g[i][j]
    need(gram==unit(4),'full-Z completeness')
    rows_all=[]
    for p in permutations(range(4)):
        inv=tuple(p.index(z) for z in range(4));u=matrix(4)
        # physical->original catalogue->inverse original encoding->physical
        for input_basis in range(4):
            original=CHART.index((bool(input_basis//2),bool(input_basis%2)))
            output_basis=physical(CHART[inv[original]])
            u[output_basis][input_basis]=Fraction(1)
        need(compose(adj(u),u)==unit(4),'source permutation isometry')
        rows=[];responses=[[],[]]
        for z,(diary,formation) in enumerate(CHART):
            index=physical((diary,formation));vin=[Fraction(int(i==index)) for i in range(4)]
            vout=[sum((u[i][j]*vin[j] for j in range(4)),Fraction(0)) for i in range(4)]
            rho=outer(vout);rho_in=outer(vin)
            need(rho==compose(compose(u,rho_in),adj(u)),'independent permutation density return')
            probs=[tr(compose(compose(op,rho),adj(op))) for op in zops]
            need(sum(probs)==1 and all(x in (0,1) for x in probs),'actual deterministic Z law')
            saved=next(i for i,x in enumerate(probs) if x==1)
            laws=[];outs=[]
            for q in range(2):
                law=[sum((probs[r] for r in range(4) if bool((r>>(1-q))&1)==b),Fraction(0)) for b in (False,True)]
                out=law[1]==1;outs.append(out);responses[q].append(out);laws.append([str(x) for x in law])
            rows.append({'original_catalogue':z,'original_diary':diary,'original_formation':formation,
             'input_physical_basis':index,'encoded_catalogue':inv[z],'input_density':strings(rho_in),
             'encoded_density':strings(rho),'full_Z_record_law':[str(x) for x in probs],
             'saved_physical_record':saved,'projection_output_laws':laws,'projection_outputs':outs,
             'projection_matches_original_diary':[out==diary for out in outs]})
        good=[all(r['projection_output_laws'][q]==[str(int(not r['original_diary'])),str(int(r['original_diary']))] for r in rows) for q in range(2)]
        first=[next((r['original_catalogue'] for r in rows if r['projection_outputs'][q]!=r['original_diary']),None) for q in range(2)]
        rows_all.append({'permutation':list(p),'inverse_permutation':list(inv),'source_unitary':strings(u),
         'source_gram':strings(compose(adj(u),u)),'rows':rows,'projection_responses':responses,
         'whole_source_membership_mask':good,'first_failure_catalogue_by_projection':first,
         'original_diary_target':[pair[0] for pair in CHART],
         'induced_reached_target':[CHART[p[x]][0] for x in range(4)]})
    return rows_all,{'operators':[strings(z) for z in zops],'completeness_gram':strings(gram)}

# The internal tree is a tuple; JSON is only its external code serialization.
def leaf(x):return ('L',x)
def ask(q,lo,hi):return ('Q',q,lo,hi)
def tree_json(t):
    return {'tag':'leaf','value':t[1]} if t[0]=='L' else {'tag':'oracle','coordinate':t[1],'on_false':tree_json(t[2]),'on_true':tree_json(t[3])}

def parse_tree(d,n,option=False):
    need(type(d) is dict,'tree object')
    if d.get('tag')=='leaf':
        need(set(d)=={'tag','value'},'leaf closed schema');v=d['value']
        need((v is None or type(v) is int and 0<=v<n) if option else type(v) is bool,'leaf exact output type')
        return leaf(v)
    need(d.get('tag')=='oracle' and set(d)=={'tag','coordinate','on_false','on_true'},'oracle-only closed tree')
    q=d['coordinate'];need(type(q) is int and 0<=q<n,'query coordinate exact integer')
    return ask(q,parse_tree(d['on_false'],n,option),parse_tree(d['on_true'],n,option))

def walk(t,mask):
    if t[0]=='L':return t[1],[]
    _,i,lo,hi=t;value,tail=walk(hi if mask[i] else lo,mask)
    return value,[(i,mask[i])]+tail

def eval_record(t,mask):
    value,trace=walk(t,mask)
    return {'output':value,'transcript':[{'kind':'oracle','coordinate':i,'answer':answer} for i,answer in trace],
     'events':[{'oracle':i} for i,_ in trace],'oracle_queries':len(trace),'non_oracle_input_queries':0}

def works(task,mask,out):
    if task=='decide':return type(out) is bool and out==any(mask)
    return not any(mask) if out is None else type(out) is int and 0<=out<len(mask) and mask[out]

def run(t,mask,task):
    d=eval_record(t,mask)
    return {'mask':list(mask),**d,'specification_satisfied':works(task,mask,d['output'])}

def scan(n,finder=False):
    t=leaf(None if finder else False)
    for i in reversed(range(n)):t=ask(i,t,leaf(i if finder else True))
    return t

def check_tree(i):return ask(i,leaf(False),leaf(True))
def digest(d):return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def vocabulary():
    records=[]
    for option,task in ((False,'decide'),(True,'find_or_none')):
        leaves=[leaf(None),leaf(0),leaf(1)] if option else [leaf(False),leaf(True)]
        ts=leaves[:]
        for depth in range(2):ts=leaves+[ask(q,lo,hi) for q,lo,hi in product(range(2),ts,ts)]
        expected_count=885 if option else 202;need(len(ts)==expected_count,'ordered depth2 syntax count')
        correct=[];flow=[]
        for k,t in enumerate(ts):
            # Independently validate actual external tree serialization too.
            need(parse_tree(tree_json(t),2,option)==t,'typed tree code roundtrip')
            value,trace=walk(t,(False,False));positions=[i for i,_ in trace]
            agreeing=[m for m in MASKS if all(not m[q] for q in positions)]
            need(all(walk(t,m)==(value,trace) for m in agreeing),'finite transcript information flow')
            flow.append({'tree_index':k,'zero_coordinates':positions,'agreeing_masks':[list(m) for m in agreeing]})
            rr=[run(t,m,task) for m in MASKS]
            if all(r['specification_satisfied'] for r in rr):
                correct.append({'tree_index':k,'zero_trace':positions,'zero_queries':len(trace),
                 'worst_queries':max(r['oracle_queries'] for r in rr)})
        need(len(correct)==(12 if option else 8),'exact correct syntax count')
        need(all(set(c['zero_trace'])=={0,1} for c in correct),'correct finite-tree coverage')
        records.append({'output_type':'OptionFin' if option else 'Bool','task':task,'n':2,'depth_bound':2,
         'tree_count':len(ts),'ordered_tree_vocabulary_sha256':digest([tree_json(t) for t in ts]),
         'information_flow_checks':len(flow),'information_flow_records_sha256':digest(flow),
         'exact_correct_count':len(correct),'correct_tree_records':correct,
         'minimum_zero_trace_queries_among_correct':min(c['zero_queries'] for c in correct),
         'minimum_worst_queries_among_correct':min(c['worst_queries'] for c in correct),
         'finite_depth_enumeration_proves_unbounded_lower_bound':False})
    return records


def generic():
    examples=[]
    for n in range(7):
        masks=tuple(product((False,True),repeat=n));scans=[];certs=[]
        for finder,task in ((False,'decide'),(True,'find_or_none')):
            t=scan(n,finder);rr=[run(t,m,task) for m in masks]
            need(all(r['specification_satisfied'] for r in rr),'all finite scan responses')
            need(max(r['oracle_queries'] for r in rr)==n,'finite sharp scan')
            scans.append({'task':task,'tree':tree_json(t),'all_mask_runs':rr,
             'zero_trace_covers_all_coordinates':[i for i,_ in walk(t,(False,)*n)[1]]==list(range(n)),
             'worst_oracle_queries':n})
        for mask,i in product(masks,range(n)):
            t=check_tree(i);r=eval_record(t,mask)
            need(r['output']==mask[i] and r['oracle_queries']==1,'one membership check')
            certs.append({'mask':list(mask),'supplied_index':i,'checker_tree':tree_json(t),**r,
                         'acceptance_is_named_membership':r['output']==mask[i]})
        examples.append({'n':n,'scans':scans,'supplied_positive_candidate_checks':certs,
                         'positive_certificate_type_empty':n==0,'native_decoder_mask_realization_claim':False})
    return examples


def native(sources):
    ss=[]
    for source in sources:
        mask=source['whole_source_membership_mask'];certs=[]
        for i in range(2):certs.append({'supplied_code_index':i,**eval_record(check_tree(i),mask),
                                      'checked_whole_source_rows':4,'membership_query_is_not_one_decoder_execution':True})
        ss.append({'permutation':source['permutation'],'mask':mask,'decision':run(scan(2),mask,'decide'),
                   'finder':run(scan(2,True),mask,'find_or_none'),'supplied_code_checks':certs})
    return {'fixed_decider_tree':tree_json(scan(2)),'fixed_finder_tree':tree_json(scan(2,True)),
     'tree_varies_with_hidden_permutation':False,'non_oracle_input_type':'Empty',
     'coordinate_chart':{'0':'projection false / input0 / physical wireA','1':'projection true / input1 / physical wireB'},
     'membership_specification':'good(p,q) iff the SAME code returns original diary for ALL4 original diary/formation inputs',
     'runs_on_all_24_actual_sources':ss}

XOR=['disj',['conj',['input',0],['neg',['input',1]]],['conj',['neg',['input',0]],['input',1]]]

def post(expr,bits):
    if expr[0]=='input':return bits[expr[1]],0
    if expr[0]=='neg':
        out,cost=post(expr[1],bits);return not out,cost+1
    lo,lc=post(expr[1],bits);hi,hc=post(expr[2],bits)
    return (lo and hi if expr[0]=='conj' else lo or hi),1+lc+hc

def controls(sources):
    by_p={tuple(s['permutation']):s for s in sources}
    named=[{'name':name,'permutation':list(p),'mask':by_p[p]['whole_source_membership_mask']}
           for name,p in [('parity',PARITY),('identity',IDENTITY),('swap12',SWAP)]]
    repeated=ask(0,ask(0,leaf(False),leaf(True)),leaf(True));incomplete=ask(0,leaf(None),leaf(0))
    zero_run=run(repeated,by_p[PARITY]['whole_source_membership_mask'],'decide')
    one_run=run(repeated,by_p[SWAP]['whole_source_membership_mask'],'decide')
    need(zero_run['transcript']==one_run['transcript'] and zero_run['oracle_queries']==2 and not one_run['specification_satisfied'],'repetition is not coverage')
    bad_null=run(incomplete,by_p[SWAP]['whole_source_membership_mask'],'find_or_none')
    public=[]
    for s in sources:
        mask=s['whole_source_membership_mask'];chosen=next((i for i in range(2) if mask[i]),None)
        public.append({'public_permutation':s['permutation'],'computed_membership_mask':mask,
         'finder_output':chosen,'oracle_transcript':[],'oracle_queries':0,
         'specification_satisfied':works('find_or_none',mask,chosen)})
    parity=by_p[PARITY];pt=parity['rows'][1];wrong=parity['rows'][0];xor_rows=[]
    for r in parity['rows']:
        record=r['saved_physical_record'];value,cost=post(XOR,(bool(record//2),bool(record%2)))
        need(cost==5 and value==r['original_diary'],'charged nonzero XOR return')
        xor_rows.append({'original_catalogue':r['original_catalogue'],'saved_physical_record':record,
                        'original_diary':r['original_diary'],'handler_output':value})
    return {'named_actual_masks':named,
     'repeated_query_does_not_cover':{'tree':tree_json(repeated),'zero_source':list(PARITY),
      'missed_one_hot_source':list(SWAP),'zero_run':zero_run,'one_hot_run':one_run,
      'distinct_queried_coordinates':[0],'missing_coordinate':1,'query_count_equals_n_but_incorrect':True},
     'noncovering_vocabulary_null':{'tested_code_indices':[0],'full_code_indices':[0,1],
      'tree':tree_json(incomplete),'source':list(SWAP),'run':bad_null,
      'tested_family_covers_declared_two_code_universe':False,'null_is_valid_for_full_two_code_universe':False},
     'public_label_sidechannel':{'algorithm':'use public p to derive matrices/whole-source responses, then choose first good code or none',
      'receives_hidden_permutation_directly':True,'allowed_by_Empty_input_tree_contract':False,
      'non_oracle_computation_time_cost_claim':False,'all_24_runs':public},
     'point_vs_whole_code':{'source':list(PARITY),'code_index':0,
      'point_target_agreement_catalogue':pt['original_catalogue'],'point_target_agreement_output':pt['projection_outputs'][0],
      'original_diary_at_agreeing_point':pt['original_diary'],'counterexample_catalogue':wrong['original_catalogue'],
      'counterexample_output':wrong['projection_outputs'][0],'original_diary_at_counterexample':wrong['original_diary'],
      'whole_code_oracle_answer':False,'point_claimed_output':wrong['projection_outputs'][0],
      'point_execution_claim_accepted':True,'point_claim_proves_target_correct':False,
      'decoder_execution_membership_oracle_queries':0,'point_output_comparison_membership_oracle_queries':0},
     'zero_mask_is_not_unbounded_no_code':{'source':list(PARITY),'postprocessor_expression':XOR,
      'charged_postprocessor_cost':5,'gate_prefix_layers':0,'final_Z_rounds':1,'native_instructions':1,
      'belongs_to_zero_postprocessor_budget_class':False,'actual_original_rows':xor_rows,
      'zero_mask_excludes_all_decoders_or_larger_budgets':False}}


def adversaries():
    out=[]
    for size in range(2):
        for trace in product(range(2),repeat=size):
            missing=next(i for i in range(2) if i not in trace)
            out.append({'queried_zero_coordinates':list(trace),'missing_coordinate':missing,'zero_source':list(PARITY),
             'one_hot_source':list((IDENTITY,SWAP)[missing]),'zero_answers':[False]*size,
             'one_hot_answers_on_same_coordinates':[i==missing for i in trace],'opposite_correct_OR_answers':[False,True]})
    return out

CONTRACT={'tree_non_oracle_input_type':'Empty','public_parameter':'number of code coordinates n',
 'hidden_source_information':'Boolean membership answers good(p,q) only','program_fixed_across_hidden_sources':True,
 'query_meaning':'whole-code original-source correctness, forall4 diary/formation inputs',
 'query_charge':'one per actual oracle event, including repeats',
 'oracle_evaluation_internal_time_or_physical_execution_cost':'opaque; no bound claimed',
 'positive_certificate':'supplied code index q; checker asks good(p,q) once',
 'decide_specification':'output OR of all declared membership bits',
 'finder_specification':'return a true index or None iff every declared bit is false',
 'lower_bound_requires_no_public_label_or_other_hidden_source_access':True}
CLASS={'code_indices':[0,1],'code_postprocessors':[['input',0],['input',1]],
 'all_zero_budget_codes_are_these_two_projections':True,'ancilla_budget':0,'gate_prefix_budget':0,
 'charged_postprocessor_budget':0,'measurement_rounds':1,'native_total_instructions':1,
 'class_has_unrestricted_free_handlers':False,'whole_code_correctness_is_derived_from_projection_readout_rows':True,
 'coordinate_order':'mask[0]=projection false/wireA; mask[1]=projection true/wireB'}
SCOPE={'finite_two_code_native_whole_source_application':True,
 'all_n_kernel_theorem_claim_in_this_provisional_payload':False,
 'generic_masks_claimed_as_arbitrary_decoder_masks':False,'actual_native_mask11_realized':False,
 'query_tree_may_read_public_permutation':False,'quantum_or_randomized_query_bound':False,
 'oracle_call_is_one_decoder_execution':False,'decoder_execution_or_diary_verification_lower_bound':False,
 'non_oracle_runtime_or_hardware_lower_bound':False,'positive_certificate_acquisition_is_free_search':False,
 'null_in_noncovering_vocabulary_is_global_negative':False,'zero_mask_implies_no_decoder_at_any_depth':False,
 'finite_tree_enumeration_is_unbounded_proof':False,'original_P3_ORACLE_or_full_goal_completed':False}


FROZEN={
 'review/exploration/P53_SOURCE_SELECTION.json':'b4e4627902055eeed3f692396481f4f0457d7414532b07e3be1138a77ae946f1',
 'review/exploration/P53_SOURCE_CHECK.json':'9bda3de3ebc3c866c9cb20de0db8e63eb88ec10dccf809d6a41f0bab57d5f437',
 'review/exploration/P53_ORACLE_PACKET_CHECKPOINT.json':'3f596b5054ef8f3179acd10fe01867199aa2481d112706cd25214f53852215a6',
 'review/exploration/P53_ORACLE_TREE_CHECK.json':'6f194f08c7e6a8b62a66c63e6a4f039de8df12880a527b27cabf6ae8974363cf',
 'review/exploration/P53_ORACLE_NATIVE_CHECK.json':'554c8031b01b32be21dbe9ac480416a375c4dd95833c7ae66751e54286d31bac'}
PAPER='review/exploration/P53_SOURCE/PRIMARY_RGAT5.tex'
PAPER_SHA='c57babe1d5857ec1eda0fe08e1749db25076393bc9ff65ba5b15ac353ad5792d'
BINDINGS=('lean/SixBirdsBH/Decoding/Counting.lean','lean/SixBirdsBH/Decoding/Counting/Core.lean',
 'lean/SixBirdsBH/Decoding/Counting/NativeZero.lean','lean/SixBirdsBH/Decoding/Counting/Source.lean',
 'lean/SixBirdsBH/Decoding/Counting/Readout.lean','proposal_black_holes_six_birds/FINAL_PROPOSAL.md',PAPER)

def bound(path,digest):
    need(type(digest) is str and re.fullmatch('[0-9a-f]{64}',digest) is not None,'canonical SHA256: '+path)
    need(sha(ROOT/path)==digest,'frozen file binding: '+path)
    return ROOT/path

def logged_roots(text):
    need(not re.search(r'error:|sorryAx|Lean.ofReduceBool',text),'clean kernel log')
    out={}
    for name,axes in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S):
        need(name not in out,'duplicate queried root');out[name]=[a.strip() for a in axes.split(',') if a.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms",text):
        need(name not in out,'duplicate queried root');out[name]=[]
    need(all(set(axes)<=STANDARD for axes in out.values()),'standard-three queried axioms')
    return out

def proof_metadata():
    for path,digest in FROZEN.items():bound(path,digest)
    bound(PAPER,PAPER_SHA)
    selection=read_json(ROOT/'review/exploration/P53_SOURCE_SELECTION.json')
    checked=read_json(ROOT/'review/exploration/P53_SOURCE_CHECK.json')
    packet=read_json(ROOT/'review/exploration/P53_ORACLE_PACKET_CHECKPOINT.json')
    need(checked['status']=='PASS' and len(checked['modules'])==8,'eight fresh selected module checks')
    need(packet['queried_root_count']==36,'thirty-six frozen proof queries')
    selected=[];by_source={r['source']:r for r in checked['modules']}
    for row in selection['files']:
        path=row['staged'];bound(path,row['staged_sha256'])
        need(row['staged_sha256']==row['source_sha256'],'unchanged selected source bytes')
        check=by_source[path];need(check['exit_code']==0 and check['source_sha256']==row['staged_sha256'],'fresh selected source check')
        text=bound(check['log'],check['log_sha256']).read_text();need('error:' not in text,'selected module clean log')
        bound(check['olean'],check['olean_sha256'])
        selected.append({'module':row['module'],'local_path':path,'sha256':sha(ROOT/path)})
    need(len(selected)==8,'exact selected closure count')
    leaves=[]
    for name,nroots in [('TREE',17),('NATIVE',19)]:
        path=f'review/exploration/P53_ORACLE_{name}.lean';cp=f'review/exploration/P53_ORACLE_{name}_CHECK.json'
        check=read_json(ROOT/cp);need(check['status']=='PASS' and check['terminal_exit']==0,'terminal proof check')
        bound(path,check['source_sha256']);text=bound(check['log'],check['log_sha256']).read_text()
        bound(check['olean'],check['olean_sha256'])
        need(logged_roots(text)==check['queried_roots'] and len(check['queried_roots'])==nroots,'actual queried kernel root set')
        for dependency,digest in check['imports'].items():bound(dependency,digest)
        leaves.append({'source':path,'source_sha256':sha(ROOT/path),'receipt':cp,'receipt_sha256':sha(ROOT/cp),
                       'queried_roots':check['queried_roots']})
    proof={'status':'frozen scratch proof packet; not owned/full checkpoint completion',
     'queried_root_count':36,'selected_source_count':8,'selected_sources':selected,'proof_leaves':leaves,
     'source_selection':{'path':'review/exploration/P53_SOURCE_SELECTION.json','sha256':FROZEN['review/exploration/P53_SOURCE_SELECTION.json']},
     'selected_source_check':{'path':'review/exploration/P53_SOURCE_CHECK.json','sha256':FROZEN['review/exploration/P53_SOURCE_CHECK.json']},
     'packet_checkpoint':{'path':'review/exploration/P53_ORACLE_PACKET_CHECKPOINT.json','sha256':FROZEN['review/exploration/P53_ORACLE_PACKET_CHECKPOINT.json']},
     'generic_all_n_authority':'P53_ORACLE_TREE kernel returns; finite scan examples do not prove the universal law',
     'finite_tree_vocabulary_correctness_domain':'all4 abstract two-bit masks; native source promise reaches only00/10/01',
     'public_label_control_binding':'formal one-ordinary-OR-read decider and numerical direct-public-p finder are separate zero-oracle countercontrols'}
    return {'producer':PRODUCER,'producer_sha256':sha(ROOT/PRODUCER),
     'frozen_source_bindings':{p:sha(ROOT/p) for p in BINDINGS},
     'primary_RGAT5_paper':{'local_path':PAPER,'sha256':PAPER_SHA,'statement_lines':[1011,1047],
      'proof_lines':[2551,2593],
      'historical_original_path':'/home/repos/six-birds-papers/Tsiokos_2026_Six_Birds_Verified_V_The_Cost_of_Access.tex',
      'historical_original_sha256':PAPER_SHA},
     'P53_proof_bindings':proof,
     'P53_proof_metadata_status':'frozen36-root proof packet and8 exact local selected sources; no live sibling path is read'}


def expected():
    sources,instrument=build_sources();vocab=vocabulary();g=generic()
    counts={m:sum(tuple(s['whole_source_membership_mask'])==m for s in sources) for m in MASKS}
    need(counts=={(False,False):16,(False,True):4,(True,False):4,(True,True):0},'derived native mask distribution')
    return {'schema':'p53-synthesis-oracle-exploration-v1',
     'model_phase':'exact finite numerical/protocol construction with frozen36-root/8-source proof bindings; independent numerical audit pending',
     'oracle_contract':CONTRACT,'actual_counted_code_class':CLASS,
     'catalogue_chart':[{'z':z,'diary':d,'formation':f,'physical_index':physical((d,f))} for z,(d,f) in enumerate(CHART)],
     'actual_full_Z_instrument':instrument,'actual_sources':sources,
     'actual_mask_distribution':[{'mask':list(m),'source_count':counts[m]} for m in MASKS],
     'native_protocols':native(sources),'native_short_zero_trace_adversaries':adversaries(),
     'generic_finite_scan_examples':g,'finite_tree_vocabulary':vocab,'controls':controls(sources),
     'coverage':{'actual_source_labels':24,'actual_original_source_rows':96,'actual_projection_source_responses':192,
      'actual_whole_code_oracle_bits':48,'native_distinct_reached_masks':3,'generic_scan_dimensions':list(range(7)),
      'generic_scan_runs':254,'supplied_positive_candidate_checks':642,'finite_Bool_trees':202,'finite_OptionFin_trees':885},
     'scope':SCOPE,'metadata':proof_metadata()}


def audit(model):
    same(model,expected())
    return model['coverage']


def mutation_checks(model):
    # This public API validates its ORIGINAL baseline. Rejections of altered
    # candidates must not be credited to a pre-existing corrupt baseline.
    audit(model)
    want=expected();results=[]
    def test(name,edit):
        m=copy.deepcopy(model);edit(m)
        try:same(m,want)
        except AuditError as error:results.append({'name':name,'rejected':True,'diagnostic':str(error)})
        else:raise AuditError('corruption survived: '+name)
    def put(path,value):
        def edit(m):
            ref=m
            for key in path[:-1]:ref=ref[key]
            ref[path[-1]]=value
        return edit
    def reverse_encoder(m):
        s=next(s for s in m['actual_sources'] if s['permutation']==[0,2,3,1])
        old=[[Fraction(x) for x in row] for row in s['source_unitary']]
        changed=adj(old);need(old!=changed and compose(adj(changed),changed)==unit(4),'noninvolutive source control')
        s['source_unitary']=strings(changed)
    def phase(m):
        s=m['actual_sources'][0];u=[[Fraction(x) for x in row] for row in s['source_unitary']]
        for row in u:row[0]*=-1
        need(compose(adj(u),u)==unit(4),'phase mutation preserves Gram')
        s['source_unitary']=strings(u)
    def swapped_Z(m):
        ops=m['actual_full_Z_instrument']['operators'];ops[0],ops[1]=ops[1],ops[0]
    test('inverse_source_orientation_with_unit_Gram',reverse_encoder)
    test('source_column_phase_is_not_only_density_catalogue',phase)
    test('ordered_full_Z_outcomes_swapped_same_Gram',swapped_Z)
    test('wrong_encoded_original_density',put(['actual_sources',0,'rows',0,'encoded_density',0,0],'2'))
    test('wrong_original_diary_target',put(['actual_sources',0,'rows',0,'original_diary'],False))
    test('projection_reads_wrong_wire_law',put(['actual_sources',0,'rows',1,'projection_output_laws',0],['1','0']))
    test('whole_code_membership_cannot_ignore_failing_rows',put(['actual_sources',0,'whole_source_membership_mask',1],True))
    test('native_mask11_not_realizable',put(['actual_mask_distribution',3,'source_count'],1))
    test('hidden_source_specific_program_sidechannel',put(['native_protocols','tree_varies_with_hidden_permutation'],True))
    test('ordinary_hidden_label_access_changes_contract',put(['native_protocols','non_oracle_input_type'],'Label'))
    test('literal_fixed_scan_query_wrong_coordinate',put(['native_protocols','fixed_decider_tree','coordinate'],1))
    test('query_coordinate_bool_not_integer',put(['native_protocols','fixed_decider_tree','coordinate'],False))
    test('finder_output_bool_not_Fin_index',put(['native_protocols','runs_on_all_24_actual_sources',0,'finder','output'],True))
    test('measurement_instruction_not_zero',put(['actual_counted_code_class','native_total_instructions'],0))
    test('outer_count_class_must_charge_postprocessing',put(['actual_counted_code_class','class_has_unrestricted_free_handlers'],True))
    test('positive_membership_query_not_one_execution',put(['native_protocols','runs_on_all_24_actual_sources',0,'supplied_code_checks',0,'membership_query_is_not_one_decoder_execution'],False))
    test('certificate_acceptance_not_assumed_from_index',put(['generic_finite_scan_examples',1,'supplied_positive_candidate_checks',0,'output'],True))
    test('positive_certificate_type_at_n0_is_empty',put(['generic_finite_scan_examples',0,'positive_certificate_type_empty'],False))
    test('premature_all_false_scan_still_needs_later_coordinate',put(['generic_finite_scan_examples',2,'scans',0,'all_mask_runs',0,'oracle_queries'],1))
    test('finite_vocabulary_order_hash',put(['finite_tree_vocabulary',0,'ordered_tree_vocabulary_sha256'],'0'*64))
    test('finite_correct_tree_count_not_assumed',put(['finite_tree_vocabulary',0,'exact_correct_count'],9))
    test('information_flow_records_hash',put(['finite_tree_vocabulary',1,'information_flow_records_sha256'],'0'*64))
    test('repeated_query_count_is_not_coverage',put(['controls','repeated_query_does_not_cover','distinct_queried_coordinates'],[0,1]))
    test('repeated_query_is_charged_twice',put(['controls','repeated_query_does_not_cover','zero_run','oracle_queries'],1))
    test('noncovering_null_not_full_universe_negative',put(['controls','noncovering_vocabulary_null','null_is_valid_for_full_two_code_universe'],True))
    test('public_permutation_zero_oracle_is_outside_Empty',put(['controls','public_label_sidechannel','allowed_by_Empty_input_tree_contract'],True))
    test('point_output_comparison_is_not_whole_code_check',put(['controls','point_vs_whole_code','point_claim_proves_target_correct'],True))
    test('XOR_is_charged_cost5_not_free_projection',put(['controls','zero_mask_is_not_unbounded_no_code','charged_postprocessor_cost'],0))
    test('XOR_actual_source_output_corruption',put(['controls','zero_mask_is_not_unbounded_no_code','actual_original_rows',0,'handler_output'],False))
    test('zero_mask_does_not_exclude_larger_language',put(['controls','zero_mask_is_not_unbounded_no_code','zero_mask_excludes_all_decoders_or_larger_budgets'],True))
    test('rational_string_noncanonical',put(['actual_sources',0,'source_gram',0,0],'2/2'))
    test('rational_string_not_JSON_integer',put(['actual_sources',0,'source_gram',0,0],1))
    test('unpriced_internal_work_is_not_runtime_bound',put(['scope','non_oracle_runtime_or_hardware_lower_bound'],True))
    test('finite_tree_enumeration_not_unbounded_proof',put(['scope','finite_tree_enumeration_is_unbounded_proof'],True))
    test('generic_mask_domain_not_native11',put(['scope','actual_native_mask11_realized'],True))
    test('oracle_query_not_quantum_query_bound',put(['scope','quantum_or_randomized_query_bound'],True))
    test('producer_binding_not_arbitrary_metadata',put(['metadata','producer_sha256'],'0'*64))
    test('frozen_proof_root_set_must_match',put(['metadata','P53_proof_bindings','queried_root_count'],35))
    test('frozen_source_binding_must_match',put(['metadata','P53_proof_bindings','selected_sources',0,'sha256'],'0'*64))
    test('strict_unknown_scientific_field',put(['unpriced_density_access'],True))
    return results


def parser_and_baseline_controls(model):
    results=[]
    # The same public mutation API must refuse this stale baseline before
    # testing any variants (none of its repairs changes this source hash).
    corrupt=copy.deepcopy(model);corrupt['metadata']['producer_sha256']='0'*64
    try:mutation_checks(corrupt)
    except AuditError as error:
        need('producer_sha256' in str(error),'stale baseline diagnosed before variant tests')
        results.append({'name':'mutation_API_rejects_original_corrupt_baseline','rejected':True,'diagnostic':str(error)})
    else:raise AuditError('mutation API accepted stale baseline')
    with tempfile.TemporaryDirectory(prefix='P53_ORACLE_AUDIT_') as temp:
        path=Path(temp)/'parse.json'
        tests=[('duplicate_key','{"x":false,"x":true}'),
         ('escaped_duplicate_key','{"coordinate":0,"coord\\u0069nate":1}'),
         ('NaN','{"x":NaN}'),('Infinity','{"x":Infinity}'),('negative_Infinity','{"x":-Infinity}'),
         ('trailing_document','{} {}')]
        for name,text in tests:
            path.write_text(text)
            try:read_json(path)
            except ValueError as error:results.append({'name':name,'rejected':True,'diagnostic':str(error)})
            else:raise AuditError('invalid JSON accepted: '+name)
    for name,tree,option in [('Bool_query_index',{'tag':'oracle','coordinate':True,'on_false':{'tag':'leaf','value':False},'on_true':{'tag':'leaf','value':True}},False),
                              ('Bool_OptionFin_output',{'tag':'leaf','value':True},True)]:
        try:parse_tree(tree,2,option)
        except AuditError as error:results.append({'name':name,'rejected':True,'diagnostic':str(error)})
        else:raise AuditError('untyped tree accepted: '+name)
    return results


