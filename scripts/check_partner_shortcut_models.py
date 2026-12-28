#!/usr/bin/env python3
"""Independent original signed sources and actual supported quantum histories."""
import hashlib,json,sys
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_history_models import fixed_spec,g,signed,lift,bell,E,probabilities,clean,matrix_eq,values
from check_coherent_models import scalar,require,reduced


def expected():
    rows=[]
    for name,pre in [('zero',[]),('one',[g('x',0)]),('plus',[g('h',0)])]:
        s=fixed_spec('phase_partner_'+name,3,1,0,pre+[g('h',1),g('cx',1,2),g('h',2),g('s',2)],[2,1,0])
        rows.append((s,0,1,2))
    rows.append((fixed_spec('phase_partner_formation',4,1,1,[g('cx',1,0),g('s',1),g('h',2),
        g('cx',2,3),g('h',3),g('s',3)],[3,2,0,1],purify=True),0,2,3))
    return rows


def check_fixture(row,expected_):
    s,a,b,c=expected_;n=s['n']+(s['k'] if s['purify_formation'] else 0)
    require(row['spec']==s and (row['cut'],row['early'],row['outgoing'],row['interior'])==(2,c,b,a),'actual original early/outgoing/interior source')
    require(row['environment']==list(range(s['n'],n)),'inaccessible formation purification retained')
    P=signed(s);matrix_eq(row['full'],P,'original signed full source')
    U=sp.Matrix([[1,1],[sp.I,-sp.I]])/sp.sqrt(2);R=reduced(P,[b,c],n)
    V=sp.kronecker_product(U,sp.eye(2))
    matrix_eq(row['pair'],R,'original actual exterior pair')
    require(clean(V.conjugate().T*R*V)==bell()[0],'actual early-only decoder returns outgoing/partner Bell state')
    matrix_eq(row['decoded_pair'],bell()[0],'actual decoded Bell target')
    require(row['early_inverse']==[g('sdg',c),g('h',c)] and row['early_inverse_gate_depth']==2 and row['early_inverse_optimal'] is False,'explicit early inverse upper bound, no optimality claim')
    require((row['exterior_program'],row['exterior_gate_depth'],row['exterior_measurement_rounds'],row['exterior_instruction_depth'],row['ancillas'])==(
        [dict(kind='measure',axes=['z','z'])],0,1,1,0),'actual full exterior terminal-Z resource bill')
    Y=sp.Matrix([[0,-sp.I],[sp.I,0]]);local=[(sp.eye(2)+(-1)**t*Y)/2 for t in range(2)]
    require(len(row['target_local'])==2,'complete actual target measurement')
    for raw,T in zip(row['target_local'],local,strict=True):matrix_eq(raw,T,'decoded Z target is physical early Y, not a diary label')
    Ts=[lift(T,[c],n) for T in local]
    Zs=[lift(E(z%2),[b],n)*lift(E(z//2),[c],n) for z in range(4)]
    F=[lift(sp.eye(4)-bell()[0],[a,b],n),lift(bell()[0],[a,b],n)]
    ops=[F[i]*Zs[z]*Ts[t] for t,z,i in product(range(2),range(4),range(2))]
    require(clean(sum((A.conjugate().T*A for A in ops),sp.zeros(1<<n)))==sp.eye(1<<n),'complete physical triple instrument')
    h=probabilities(ops,P);require(values(row['history_law'])==h and sum(h)==1,'actual positive normalized sampled quantum history')
    def p(t,z,i):return h[8*t+2*z+i]
    require(all(p(t,z,i)==0 for t,z,i in product(range(2),range(4),range(2)) if t!=z%2),'actual partner/outgoing factor on supported history')
    ext=[sum(p(t,z,i) for t in range(2)) for z,i in product(range(4),range(2))]
    target=[sum(p(t,z,i) for z in range(4)) for t,i in product(range(2),repeat=2)]
    require(values(row['exterior_infall_law'])==ext==probabilities([F[i]*Zs[z] for z,i in product(range(4),range(2))],P),'forgetting target returns entire original exterior/infall joint law')
    require(values(row['target_infall_law'])==target==probabilities([F[i]*Ts[t] for t,i in product(range(2),repeat=2)],P),'forgetting exterior returns original target/infall joint law')
    require(values(row['infall_law'])==[sum(ext[2*z+i] for z in range(4)) for i in range(2)]==probabilities(F,P)==[sp.Rational(3,4),sp.Rational(1,4)],'original declared infalling Bell law preserved')
    require(len(row['post_outgoing'])==2 and len(row['matched_branch_residuals'])==4,'complete full-state matched branches')
    k=0
    for z in range(2):
        Z=lift(E(z),[b],n);B=clean(Z*P*Z);matrix_eq(row['post_outgoing'][z],B,'actual full source after outgoing outcome')
        for t in range(2):
            A=Z*Ts[t];D=clean(A*P*A.conjugate().T)-(B if t==z else sp.zeros(1<<n))
            require(D==sp.zeros(1<<n) and scalar(row['matched_branch_residuals'][k])==0,'full correlated branch return including inaccessible complement')
            k+=1
    require(len(row['free_record_maps'])==256,'all free binary maps of complete exterior/infall record')
    successes=0
    for raw,mask in zip(row['free_record_maps'],range(256),strict=True):
        error=sum(p(t,z,i) for t,z,i in product(range(2),range(4),range(2)) if (mask>>(z+4*i)&1)!=t)
        require(raw['mask']==mask and scalar(raw['error'])==error,'actual error of every unrestricted record map')
        successes+=int(error==0)
    require(successes>0,'actual joint target decoder exists')
    require(len(row['without_outgoing_maps'])==16,'all binary maps after actual outgoing-coordinate erasure')
    for raw,mask in zip(row['without_outgoing_maps'],range(16),strict=True):
        error=sum(p(t,z,i) for t,z,i in product(range(2),range(4),range(2)) if (mask>>((z//2)+2*i)&1)!=t)
        require(raw['mask']==mask and scalar(raw['error'])==error>0,'erasing outgoing coordinate prevents exact target decoding, even with infalling record')
    wrong=[lift(E(t),[c],n) for t in range(2)]
    err=sum(probabilities([lift(E(z),[b],n)*wrong[t]],P)[0] for t,z in product(range(2),repeat=2) if t!=z)
    require(scalar(row['wrong_Z_target_mismatch'])==err==sp.Rational(1,2),'mismatched target control rejects unsupported generic perfect-correlation premise')
    return dict(supported=sum(1 for v in h if v>0),successful_maps=successes)


def check_payload(data):
    require(data['version']==1,'shortcut version')
    require(data['scope']==dict(actual_original_sources=True,measured_partner_target='early decoded Z = physical Y',
        exterior_includes_outgoing=True,unrestricted_record_maps=True,source_label_recorded=False,
        fixed_supported_quantum_history=True,full_source_globally_unchanged=False,
        general_one_qubit_unitary_lean_return=True,early_inverse_optimal=False,
        full_C5_class_coverage=False,semiclassical_formed_layer=False,gravitational_closure=False),'exact proved target and open scope')
    require(len(data['fixtures'])==4,'all declared original source fixtures')
    rows=[check_fixture(row,s) for row,s in zip(data['fixtures'],expected(),strict=True)]
    return dict(fixtures=4,history_probabilities=64,full_branch_returns=16,free_record_maps=1024,
        erased_record_maps=64,original_joint_law_returns=8,supported_histories=sum(v['supported'] for v in rows),
        successful_free_maps=sum(v['successful_maps'] for v in rows),formation_environment_unmeasured=True,
        full_C5_class_coverage=False)


def main():
    base=ROOT/'certificates/partner_shortcut_v1';m=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for name,h in m[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,'shortcut provenance '+name)
    print('PASS independent original partner/shortcut/history/access check: '+json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
