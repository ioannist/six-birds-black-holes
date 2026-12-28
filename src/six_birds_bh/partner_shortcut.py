"""Original encoded-partner histories: outgoing classical readout shortcut."""
from itertools import product
import sympy as sp
from .histories import spec,source,gate,placed,bell_effects,basis_effect,branch,dumps
from .multiwire_programs import clean
from .recovery import matrix,scalar


def fixtures():
    out=[]
    for name,pre in [('zero',[]),('one',[gate('x',0)]),('plus',[gate('h',0)])]:
        s=spec('phase_partner_'+name,3,1,0,pre+[gate('h',1),gate('cx',1,2),gate('h',2),gate('s',2)],[2,1,0])
        out.append((s,0,1,2))
    s=spec('phase_partner_formation',4,1,1,[gate('cx',1,0),gate('s',1),gate('h',2),
        gate('cx',2,3),gate('h',3),gate('s',3)],[3,2,0,1],purify=True)
    out.append((s,0,2,3));return out


def frobenius(P):return sp.simplify(sp.trace(P*P.conjugate().T))


def case(s,a,b,c):
    st,P=source(s);n=st.n;Y=sp.Matrix([[0,-sp.I],[sp.I,0]])
    T=[placed((sp.eye(2)+(-1)**t*Y)/2,[c],n) for t in range(2)]
    Z=[placed(basis_effect(1,z%2),[b],n)*placed(basis_effect(1,z//2),[c],n) for z in range(4)]
    B=bell_effects()[0];F=[placed(sp.eye(4)-B,[a,b],n),placed(B,[a,b],n)]
    h=[sp.simplify(sp.trace(branch(F[i]*Z[z]*T[t],P))) for t,z,i in product(range(2),range(4),range(2))]
    if sum(h)!=1:raise AssertionError('actual normalized joint Born law')
    def p(t,z,i):return h[8*t+2*z+i]
    if any(v for t,z,i in product(range(2),range(4),range(2)) if t!=z%2 for v in [p(t,z,i)]):
        raise AssertionError('outgoing bit fails to recover actual partner outcome')
    ext_infall=[sum(p(t,z,i) for t in range(2)) for z,i in product(range(4),range(2))]
    target_infall=[sum(p(t,z,i) for z in range(4)) for t,i in product(range(2),repeat=2)]
    for z,i in product(range(4),range(2)):
        if ext_infall[2*z+i]!=sp.trace(branch(F[i]*Z[z],P)):raise AssertionError('forget target changed original ext/infall law')
    for t,i in product(range(2),repeat=2):
        if target_infall[2*t+i]!=sp.trace(branch(F[i]*T[t],P)):raise AssertionError('forget exterior changed original target/infall law')
    matched=[];branches=[]
    for z in range(2):
        C=placed(basis_effect(1,z),[b],n);Q=branch(C,P);branches.append(matrix(Q))
        for t in range(2):
            V=branch(C*T[t],P)-(Q if t==z else sp.zeros(1<<n));matched.append(scalar(frobenius(V)))
    maps=[]
    for mask in range(256):
        fail=sum(p(t,z,i) for t,z,i in product(range(2),range(4),range(2)) if (mask>>(z+4*i)&1)!=t)
        maps.append(dict(mask=mask,error=scalar(fail)))
    erased=[]
    for mask in range(16):
        fail=sum(p(t,z,i) for t,z,i in product(range(2),range(4),range(2)) if (mask>>((z//2)+2*i)&1)!=t)
        erased.append(dict(mask=mask,error=scalar(fail)))
    wrong=[placed(basis_effect(1,t),[c],n) for t in range(2)]
    mismatch=sum(sp.trace(branch(placed(basis_effect(1,z),[b],n)*wrong[t],P)) for t,z in product(range(2),repeat=2) if t!=z)
    pair=st.density([b,c]);st.gate('sdg',c);st.gate('h',c);decoded=st.density([b,c])
    return dict(spec=s,cut=2,early=c,outgoing=b,interior=a,environment=list(range(s['n'],n)),
        full=matrix(P),pair=matrix(pair),decoded_pair=matrix(decoded),
        early_inverse=[gate('sdg',c),gate('h',c)],early_inverse_gate_depth=2,early_inverse_optimal=False,
        exterior_program=[dict(kind='measure',axes=['z','z'])],exterior_gate_depth=0,
        exterior_measurement_rounds=1,exterior_instruction_depth=1,ancillas=0,
        target_local=[matrix((sp.eye(2)+(-1)**t*Y)/2) for t in range(2)],
        history_law=dumps(h),exterior_infall_law=dumps(ext_infall),target_infall_law=dumps(target_infall),
        infall_law=dumps([sum(ext_infall[2*z+i] for z in range(4)) for i in range(2)]),
        post_outgoing=branches,matched_branch_residuals=matched,
        free_record_maps=maps,without_outgoing_maps=erased,wrong_Z_target_mismatch=scalar(mismatch))


def build_models():
    return dict(version=1,fixtures=[case(*args) for args in fixtures()],scope=dict(
        actual_original_sources=True,measured_partner_target='early decoded Z = physical Y',
        exterior_includes_outgoing=True,unrestricted_record_maps=True,source_label_recorded=False,
        fixed_supported_quantum_history=True,full_source_globally_unchanged=False,
        general_one_qubit_unitary_lean_return=True,early_inverse_optimal=False,
        full_C5_class_coverage=False,semiclassical_formed_layer=False,gravitational_closure=False))
