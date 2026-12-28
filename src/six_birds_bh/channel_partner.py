"""Exact channel-decoded Bell sources and canonical recorded-readout shortcut.

The channel's quantum output is never replaced: only its pulled-back standard-Z
square-root instrument is compared with selective Z on the outgoing qubit.
All matrices use little-endian ordered wire lists and Q(sqrt(2), i).
"""
from itertools import product
import sympy as sp
from .histories import spec, source, gate, placed, basis_effect, branch, dumps
from .multiwire_programs import clean, gate_unitary
from .recovery import matrix, scalar


def fixtures():
    rows=[]
    for name,pre in [('zero',[]),('plus',[gate('h',0)])]:
        s=spec('channel_partner_'+name,4,1,0,
            pre+[gate('h',1),gate('cx',1,2),gate('h',2),gate('s',2)], [2,3,1,0])
        rows.append((s,0,1,[2,3],None))
    s=spec('channel_partner_formation',5,1,1,
        [gate('cx',1,0),gate('s',1),gate('h',2),gate('cx',2,3),gate('h',3),gate('s',3)],
        [3,1,4,2,0],purify=True)
    rows.append((s,0,2,[3,1,4],1))
    return rows


def norm2(A):return sp.simplify(sp.trace(A*A.conjugate().T))


def decoder(junk):
    """Flag zero: inverse SH, discard optional junk; flag one: depolarize."""
    U=sp.Matrix([[1,1],[sp.I,-sp.I]])/sp.sqrt(2)
    bras=[sp.eye(2)[:,q].T for q in range(2)]
    ops=[]
    for f in range(2 if junk else 1):
        factors=([bras[f]] if junk else [])
        ops.append(sp.kronecker_product(bras[0],*factors,U.conjugate().T))
        for u,v in product(range(2),repeat=2):
            ops.append(sp.kronecker_product(bras[1],*factors,
                sp.eye(2)[:,u]*bras[v]/sp.sqrt(2)))
    return ops


def local_instrument(junk):
    Y=sp.Matrix([[0,-sp.I],[sp.I,0]]);I=sp.eye(2 if junk else 1)
    P0=basis_effect(1,0);P1=basis_effect(1,1)
    effects=[];roots=[]
    for t in range(2):
        T=(sp.eye(2)+(-1)**t*Y)/2
        effects.append(sp.kronecker_product(P0,I,T)+sp.kronecker_product(P1,I,sp.eye(2))/2)
        roots.append(sp.kronecker_product(P0,I,T)+sp.kronecker_product(P1,I,sp.eye(2))/sp.sqrt(2))
    return effects,roots


def decoded(st,b,early,ops):
    R=st.density([b]+early)
    return clean(sum((sp.kronecker_product(K,sp.eye(2))*R*
        sp.kronecker_product(K.conjugate().T,sp.eye(2)) for K in ops),sp.zeros(4)))


def case(s,a,b,early,junk):
    st,P=source(s);n=st.n;c=early[0];flag=early[-1]
    ops=decoder(junk is not None);effects,roots=local_instrument(junk is not None)
    target=[branch(placed(K,early,n),P) for K in roots]
    Z=[placed(basis_effect(1,t),[b],n) for t in range(2)]
    outgoing=[branch(Q,P) for Q in Z]
    if target!=outgoing:raise AssertionError('full recorded readout equality')
    B=sp.Matrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
    D=decoded(st,b,early,ops)
    if D!=B:raise AssertionError('actual decoded Bell premise')
    # A physical continuation acts on the original source, retaining every wire.
    U=gate_unitary(n,gate('h',a))*gate_unitary(n,gate('cx',c,a))
    continuation=[placed(basis_effect(1,r),[a],n)*U for r in range(2)]
    target_law=[sp.trace(branch(N,Q)) for Q in target for N in continuation]
    outgoing_law=[sp.trace(branch(N,Q)) for Q in outgoing for N in continuation]
    continuation_gaps=[norm2(branch(N,T)-branch(N,Q))
        for T,Q in zip(target,outgoing,strict=True) for N in continuation]
    # Measuring all of B,C gives the same retained B record, but extra backaction.
    over=[clean(sum((branch(placed(basis_effect(1,u),[c],n),Q)
        for u in range(2)),sp.zeros(1<<n))) for Q in outgoing]
    Y=sp.Matrix([[0,-sp.I],[sp.I,0]])
    Y0=placed((sp.eye(2)+Y)/2,[c],n)
    over_law=[sp.trace(Q) for Q in over]
    probe_before=[sp.trace(branch(Y0,Q)) for Q in outgoing]
    probe_after=[sp.trace(branch(Y0,Q)) for Q in over]
    # A unitary after sqrt(M) preserves the POVM and its probabilities; it is
    # not the positive square root and generally destroys the full-state return.
    flipwire=junk if junk is not None else flag
    V=placed(sp.Matrix([[0,1],[1,0]]),[flipwire],n)
    altered=[branch(V*placed(K,early,n),P) for K in roots]
    # Flag-one boundary source: the same legal decoder fails the Bell premise.
    wrong=clean(placed(sp.Matrix([[0,1],[1,0]]),[flag],n)*P*
        placed(sp.Matrix([[0,1],[1,0]]),[flag],n))
    # DenseState source replay keeps the producer separate from the checker.
    wrong_spec={**s,'name':s['name']+'_flag_one','schedule':[
        dict(emitted=step['emitted'],gates=step['gates']+[gate('x',flag)] if j==0 else step['gates'])
        for j,step in enumerate(s['schedule'])]}
    wst,WP=source(wrong_spec)
    if WP!=wrong:raise AssertionError('flag control is original legal source')
    wrong_decoded=decoded(wst,b,early,ops)
    wrong_gaps=[norm2(branch(placed(K,early,n),wrong)-branch(Z[t],wrong))
        for t,K in enumerate(roots)]
    corr=sp.Rational(0)
    if junk is not None:
        R=st.density([a,s['n']]);corr=norm2(R-sp.kronecker_product(st.density([s['n']]),st.density([a])))
    return dict(spec=s,cut=len(early)+1,interior=a,outgoing=b,early=early,
        environment=list(range(s['n'],n)),discarded_junk=junk,full=matrix(P),
        local_BE=matrix(st.density([b]+early)),channel=dict(input_dimension=1<<len(early),output_dimension=2,
            kraus=[matrix(K) for K in ops],decoded_BE=matrix(D)),
        effects=[matrix(M) for M in effects],positive_square_roots=[matrix(K) for K in roots],
        nonprojectivity=[scalar(norm2(M*M-M)) for M in effects],
        target_recorded=[matrix(Q) for Q in target],outgoing_recorded=[matrix(Q) for Q in outgoing],
        full_recorded_gaps=dumps([norm2(T-Q) for T,Q in zip(target,outgoing,strict=True)]),
        forgotten_disturbance=scalar(norm2(sum(outgoing,sp.zeros(1<<n))-P)),
        complement_correlation_gap=scalar(corr),
        exterior_program=[dict(kind='measure',wires=[b],axes=['z'])],
        resources=dict(gate_depth=0,measurement_rounds=1,instruction_depth=1,ancillas=0,
            measured_qubits=1,free_classical_processing=True),
        continuation=dict(gates=[gate('cx',c,a),gate('h',a)],measurement=dict(kind='measure',wires=[a],axes=['z']),
            target_law=dumps(target_law),outgoing_law=dumps(outgoing_law),full_recorded_gaps=dumps(continuation_gaps)),
        controls=dict(flag_one=dict(spec=wrong_spec,full=matrix(wrong),decoded_BE=matrix(wrong_decoded),
                bell_gap=scalar(norm2(wrong_decoded-B)),recorded_gaps=dumps(wrong_gaps)),
            all_Z_BC=dict(measured_wires=[b,c],retained_record='B only',
                retained_probabilities=dumps(over_law),full_recorded_gaps=dumps([norm2(T-Q) for T,Q in zip(over,outgoing,strict=True)]),
                Y_C_zero_before=dumps(probe_before),Y_C_zero_after=dumps(probe_after)),
            nonpositive_backaction=dict(post_unitary=gate('x',flipwire),
                probabilities=dumps([sp.trace(Q) for Q in altered]),
                full_recorded_gaps=dumps([norm2(T-Q) for T,Q in zip(altered,outgoing,strict=True)])),
            coherent_quantum_output=dict(decoded_BE=matrix(D),after_outgoing_Z=matrix(
                clean(sum((branch(placed(basis_effect(1,t),[0],2),D) for t in range(2)),sp.zeros(4)))),
                gap=scalar(norm2(D-clean(sum((branch(placed(basis_effect(1,t),[0],2),D) for t in range(2)),sp.zeros(4))))))))


def build_models():
    return dict(version=1,fixtures=[case(*args) for args in fixtures()],scope=dict(
        actual_original_sources=True,early_decoder='arbitrary CPTP to qubit',
        required_decoded_state='standard Bell',readout='standard Z',
        replaced_operation='canonical positive-square-root instrument of pulled-back decoded Z',
        recorded_return='entire recorded density on original source including inaccessible complement',
        physical_continuations=True,
        continuation_access='complete full-register instrument; no exterior-only or legal-evaporation-continuation claim',
        quantum_decoder_output_replaced=False,
        full_source_globally_unchanged=False,noncanonical_backaction_included=False,
        exhaustive_CPTP_enumeration=False,full_C5_class_coverage=False,
        semiclassical_formed_layer=False,gravitational_closure=False))
