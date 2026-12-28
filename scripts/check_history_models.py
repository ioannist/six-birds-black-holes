#!/usr/bin/env python3
"""Independent signed-source, complete projector, sampled-law and currency check."""
import hashlib,json,sys
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced
from check_multiwire_program_models import gate_matrix,fixed_layers,bill,clean


def g(name,*wires):return dict(name=name,wires=list(wires))

def fixed_spec(name,n,m,k,gs,order,d=0,purify=False,quantum=False):
    return dict(name=name,n=n,m=m,k=k,diary=d,purify_formation=purify,quantum_diary=quantum,
        emission_order=order,schedule=[dict(emitted=q,gates=gs if j==0 else []) for j,q in enumerate(order)])


def signed(s):
    n,m,k=s['n'],s['m'],s['k'];total=n+(m if s['quantum_diary'] else 0)+(k if s['purify_formation'] else 0)
    st=StabilizerState(total)
    for q in range(m):
        if s['quantum_diary']:st.gate('h',q);st.gate('cx',q,n+q)
        elif (s['diary']>>q)&1:st.gate('x',q)
    for q in range(k):
        if s['purify_formation']:
            st.gate('h',m+q);st.gate('cx',m+q,n+(m if s['quantum_diary'] else 0)+q)
    active=set(range(n))
    for step in s['schedule']:
        require(step['emitted'] in active,'legal original emitted wire')
        for gate in step['gates']:
            require(set(gate['wires'])<=active,'no operation on old radiation or external reference')
            st.gate(gate['name'],*gate['wires'])
        active.remove(step['emitted'])
    return full_stabilizer_density(st)


def lift(P,wires,n):
    rest=[q for q in range(n) if q not in wires];order=wires+rest
    indices=[sum(((j>>q)&1)<<a for a,q in enumerate(order)) for j in range(1<<n)]
    return sp.kronecker_product(sp.eye(1<<len(rest)),P).extract(indices,indices)


def E(j,n=1):
    v=sp.eye(1<<n)[:,j];return v*v.T


def bell():
    U=gate_matrix(2,g('cx',0,1))*gate_matrix(2,g('h',0))
    return [clean(U*E(j,2)*U.conjugate().T) for j in range(4)]


def probabilities(ops,P):return [sp.simplify(sp.trace(A*P*A.conjugate().T)) for A in ops]


def values(raw):return [scalar(v) for v in raw]


def matrix_eq(raw,P,label):require(read_matrix(raw,P.rows,P.cols)==P,label)


def check_certain(data):
    require(len(data['rows'])==2,'both supported original diary inputs')
    actual=[]
    for row,d in zip(data['rows'],range(2),strict=True):
        s=fixed_spec('correlated_certain',3,1,1,[g('cx',1,0),g('s',1)],[0,1,2],d,purify=True)
        require(row['spec']==s and (row['cut'],row['access'],row['environment'])==(2,[0,1],[3]),'actual original correlated source and inaccessible environment')
        P=signed(s);R=reduced(P,[0,1],4)
        matrix_eq(row['full'],P,'original full signed source');matrix_eq(row['selected'],R,'actual selected marginal')
        require(P!=sp.kronecker_product(reduced(P,[2,3],4),R),'nonproduct source genuinely tests reference/complement retention')
        M=[sp.diag(*[int((j%2)^((j//2)%2)==r) for j in range(16)]) for r in range(2)]
        require(len(row['record_effects'])==len(row['branches'])==2,'complete certain projective instrument')
        for r in range(2):
            matrix_eq(row['record_effects'][r],M[r],'local parity effect lifted with inaccessible complement idle')
            B=clean(M[r]*P*M[r]);matrix_eq(row['branches'][r],B,'actual full recorded branch')
            require(B==(P if r==d else sp.zeros(16)),'full source certain-outcome nondisturbance')
        Bs=[sp.eye(4)-bell()[0],bell()[0]]
        N=[lift(E(c),[1],4)*lift(Bs[b],[0,2],4) for b,c in product(range(2),repeat=2)]
        require(len(row['continuation'])==4,'complete continuation')
        for raw,A in zip(row['continuation'],N,strict=True):matrix_eq(raw,A,'actual continuation with purifier idle')
        require(sum((A.conjugate().T*A for A in N),sp.zeros(16))==sp.eye(16),'physical continuation Kraus completeness')
        original=probabilities(N,P)
        h=[sp.simplify(sp.trace(A*M[r]*P*M[r]*A.conjugate().T)) for r in range(2) for A in N]
        require(values(row['original_law'])==original and values(row['history_law'])==h,'actual Born history before averaging labels')
        require(values(row['returned_law'])==[h[j]+h[4+j] for j in range(4)]==original,'forget target record returns original continuation law')
        require(len(row['free_maps'])==16,'all free binary continuation maps')
        for raw,mask in zip(row['free_maps'],range(16),strict=True):
            p=sum(v for j,v in enumerate(original) if mask>>j&1)
            require(raw['mask']==mask and scalar(raw['original'])==scalar(raw['after_record'])==p,'unrestricted whole-continuation classical processing')
        actual.append(h)
    require(values(data['mixture_history_law'])==[(actual[0][j]+actual[1][j])/2 for j in range(8)],'source label averaged; only actual measured outcomes retained')
    row=data['uncertain'];s=fixed_spec('uncertain_reference',1,1,0,[],[0],quantum=True)
    require(row['spec']==s,'actual original Bell-reference negative control')
    P=signed(s);Q=clean(sum((lift(E(c),[0],2)*P*lift(E(c),[0],2) for c in range(2)),sp.zeros(4)))
    matrix_eq(row['full'],P,'actual original entangled source');matrix_eq(row['forgotten'],Q,'full dephased source')
    matrix_eq(row['local_before'],reduced(P,[0],2),'before local density');matrix_eq(row['local_after'],reduced(Q,[0],2),'after local density')
    require(P!=Q and reduced(P,[0],2)==reduced(Q,[0],2),'local state preservation alone does not preserve original correlations')
    return dict(certain_sources=2,full_source_returns=4,history_probabilities=16,free_continuation_maps=32)


def check_partner(row):
    s=fixed_spec('early_bell_partner',3,1,0,[g('h',1),g('cx',1,2)],[2,1,0])
    require(row['spec']==s and (row['cut'],row['early'],row['outgoing'],row['interior'])==(2,[2],1,0),'original early/outgoing/interior source identification')
    P=signed(s);Fs=bell();B=Fs[0];matrix_eq(row['full'],P,'original zero diary Bell-partner source')
    matrix_eq(row['bc'],reduced(P,[1,2],3),'actual outgoing/early pair')
    require(reduced(P,[1,2],3)==B,'actual quantum partner identity')
    require(len(row['bell_effects'])==4,'full Bell basis record has four declared outcomes')
    for raw,F in zip(row['bell_effects'],Fs,strict=True):matrix_eq(raw,F,'actual inverse-Bell-circuit effect')
    require(sum(Fs,sp.zeros(4))==sp.eye(4) and all(F*F==F for F in Fs),'Bell measurement positivity/completeness/projectivity')
    def joint(es):return [lift(E(c),[2],3)*lift(F,[0,1],3) for F in es for c in range(2)]
    full=probabilities(joint(Fs),P);binary=probabilities(joint([sp.eye(4)-B,B]),P)
    require(values(row['full_joint_law'])==full==[sp.Rational(int(c==j//2),4) for j in range(4) for c in range(2)],'full Bell/partner sampled probability law')
    require(values(row['binary_joint_law'])==binary==[sp.Rational(1,4),sp.Rational(1,2),sp.Rational(1,4),0],'binary Bell/partner sampled probability law')
    for b,F in enumerate([sp.eye(4)-B,B]):
        require(sum(binary[2*b:2*b+2])==sp.trace(lift(F,[0,1],3)*P),'Bell marginal preserved')
    require([binary[c]+binary[2+c] for c in range(2)]==[sp.Rational(1,2)]*2,'partner marginal preserved')
    false=lift(sp.eye(4)-B,[0,1],3);coarse=clean(false*P*false)
    refined=clean(sum((lift(F,[0,1],3)*P*lift(F,[0,1],3) for F in Fs[1:]),sp.zeros(8)))
    matrix_eq(row['binary_false_branch'],coarse,'binary Bell Lüders branch');matrix_eq(row['refined_false_branch'],refined,'forgotten full-Bell refinement branch')
    require(coarse!=refined and sp.trace(coarse)==sp.trace(refined),'identical coarsened probabilities need not give identical backaction')
    require((row['partner_gate_depth'],row['partner_measurement_rounds'])==(0,1),'early Z partner is cheap accessible control')
    o=row['overlap'];os=fixed_spec('overlap_disturbance',3,1,0,[g('h',0),g('cx',0,1)],[2,1,0])
    require(o['spec']==os,'original overlapping-observation countercontrol source')
    V=signed(os);after=clean(sum((lift(E(c),[1],3)*V*lift(E(c),[1],3) for c in range(2)),sp.zeros(8)))
    matrix_eq(o['source'],V,'overlap original source');matrix_eq(o['after_z'],after,'actual exterior Z_B backaction')
    require(scalar(o['bell_before'])==sp.trace(lift(B,[0,1],3)*V)==1 and scalar(o['bell_after'])==sp.trace(lift(B,[0,1],3)*after)==sp.Rational(1,2),'mere sequential execution can disturb declared infalling law')
    return dict(native_partner_sources=1,bell_joint_probabilities=12,backaction_controls=2)


def check_diary(data):
    gs=[g('cx',0,2),g('h',0),g('cx',0,1),g('cx',0,2)]+[g(a,q) for q in range(3) for a in ['h','s','h']]+[g('x',0)]
    require(len(data['rows'])==2 and data['decode']==[1,0,0,1] and data['target']=='original diary; quantum early-partner identity not established','diary control target kept separate from quantum partner')
    X=sp.Matrix([[0,1],[1,0]]);Fs=[sp.eye(4)-bell()[0],bell()[0]]
    ops=[lift((sp.eye(2)+(-1)**c*X)/2,[2],3)*lift(F,[0,1],3) for F in Fs for c in range(2)]
    for row,d in zip(data['rows'],range(2),strict=True):
        s=fixed_spec('bell_diary_control',3,1,0,gs,[1,2,0],d)
        require(row['spec']==s and row['cut']==2,'actual fourteen-gate original source')
        P=signed(s);R=reduced(P,[1,2],3)
        matrix_eq(row['full'],P,'full signed phase source');matrix_eq(row['bc'],R,'actual BC marginal')
        require(R!=bell()[0] and sp.trace(R*R)==sp.Rational(1,2),'BC is not silently identified as the quantum Bell partner')
        p=probabilities(ops,P);require(values(row['joint_law'])==p==[sp.Rational(int(d==(c^(1-b))),2) for b,c in product(range(2),repeat=2)],'genuine binary Bell/X sampled diary leakage')
        require([sum(p[2*b:2*b+2]) for b in range(2)]==[sp.Rational(1,2)]*2 and [p[c]+p[2+c] for c in range(2)]==[sp.Rational(1,2)]*2,'individual records uniform yet together determine diary')
    return dict(bell_diary_sources=2,bell_diary_probabilities=8)


def check_terminal(data):
    require(data['scope']=='All disjoint gate prefixes of length at most one, cap one, followed by full Z readout and every binary classical map; one-way instruction adapter.','terminal experiment class scope')
    require(len(data['rows'])==2,'all declared ancilla sizes through cap one')
    prefixes_count=maps_count=probs=0
    for group,a in zip(data['rows'],range(2),strict=True):
        n=1+a;require((group['ancillas'],group['width'])==(a,n),'explicit fresh-zero ancilla cap')
        prefixes=[[]]+[[l] for l in fixed_layers(n) if l['kind']=='gates']
        require(len(group['cases'])==len(prefixes),'complete bounded parallel-gate-prefix class')
        for row,prefix in zip(group['cases'],prefixes,strict=True):
            word=prefix+[dict(kind='measure',axes=['z']*n)]
            require(row['prefix']==prefix and row['program']==word and row['costs']==bill(word),'gate-depth and instruction-depth adapter includes final readout')
            require(row['costs']['depth']==row['costs']['gate_depth']+1 and row['costs']['measurement_rounds']==1,'nonempty terminal readout bill')
            U=sp.eye(1<<n)
            for layer in prefix:
                for gate in layer['gates']:U=gate_matrix(n,gate)*U
            U=clean(U);laws=[];require(len(row['runs'])==2,'both unknown diary inputs under one fixed prefix')
            for raw,d in zip(row['runs'],range(2),strict=True):
                local=sp.Matrix([[1,(-1)**d],[(-1)**d,1]])/2
                P=sp.kronecker_product(E(0,a),local);Q=clean(U*P*U.conjugate().T)
                require(raw['diary']==d,'actual original H diary input')
                matrix_eq(raw['prepared'],P,'fresh-zero ancilla preparation');matrix_eq(raw['evolved'],Q,'actual terminal gate evolution')
                p=[Q[j,j] for j in range(1<<n)]
                require(values(raw['probabilities'])==p and sum(p)==1 and all(v>=0 for v in p),'actual full Z-string probability law')
                # Independent direct effect contraction verifies the terminal readout return.
                require(p==[sp.simplify(sp.trace((U.conjugate().T*E(j,n)*U)*P)) for j in range(1<<n)],'terminal-Z diagonal equals original effect law')
                laws.append(p);probs+=len(p)
            require(len(row['free_maps'])==1<<(1<<n),'all free binary maps of the full terminal bit string')
            for raw,mask in zip(row['free_maps'],range(1<<(1<<n)),strict=True):
                vals=[sum(v for j,v in enumerate(p) if mask>>j&1) for p in laws]
                require(raw['mask']==mask and values(raw['probability_one'])==vals and raw['decodes']==(vals==[0,1]),'unrestricted classical readout return and uniform decoder predicate')
                if not prefix:require(not raw['decodes'],'zero gate prefix cannot decode original Hadamard diary')
                maps_count+=1
            if prefix==[dict(kind='gates',gates=[g('h',0)])]:
                require(any(raw['decodes'] for raw in row['free_maps']),'one gate H followed by Z uniformly decodes diary')
            prefixes_count+=1
    require(data['empty']==dict(width=0,ancillas=0,prefix=[],program=[],gate_depth=0,measurement_rounds=0,law=['1']),'empty-register readout uses no charged measurement round')
    return dict(terminal_prefixes=prefixes_count,terminal_binary_maps=maps_count,terminal_probabilities=probs)


def check_payload(data):
    require(data['version']==1,'history certificate version')
    require(data['scope']==dict(actual_quantum_histories=True,formation_environment_measured=False,free_classical_processing=True,
        terminal_adapter='gate depth D to total instruction depth D+1 on nonempty registers',
        binary_bell_distinct_from_full_refinement=True,diary_is_early_partner=False,
        universal_C5_exclusion=False,semiclassical_formed_layer=False,gravitational_closure=False),'exact earned scope and retained open obligations')
    counts={}
    for c in [check_certain(data['certain']),check_partner(data['partner']),check_diary(data['diary']),check_terminal(data['terminal'])]:counts.update(c)
    return counts


def main():
    base=ROOT/'certificates/histories_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for name,h in manifest[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,'history provenance: '+name)
    counts=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS independent original-source/certain/Bell/history/currency check: '+json.dumps(counts,sort_keys=True),flush=True)
if __name__=='__main__':main()
