#!/usr/bin/env python3
"""Independent signed stabilizer source and rectangular CPTP reconstruction.

Does not import the producer or DenseState. Channel entries are filled directly;
pullback effects come from Kraus adjoints; positive roots use the spectral
polynomial on {0, 1/2, 1}. Every serialized field is compared with exact output.
"""
import hashlib,json,sys
from functools import lru_cache
from itertools import product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_history_models import fixed_spec,g,signed,lift,E,clean
from check_coherent_models import require,reduced
from check_multiwire_program_models import gate_matrix


def pack(x):
    x=sp.expand(x);re,im=sp.expand(sp.re(x)),sp.expand(sp.im(x))
    a,b=re.coeff(sp.sqrt(2),0),re.coeff(sp.sqrt(2))
    c,d=im.coeff(sp.sqrt(2),0),im.coeff(sp.sqrt(2))
    require(all(t.is_Rational for t in [a,b,c,d]) and sp.simplify(x-a-b*sp.sqrt(2)-sp.I*c-sp.I*d*sp.sqrt(2))==0,'exact number field')
    return list(map(str,[a,b,c,d]))


def mat(A):return [[pack(A[i,j]) for j in range(A.cols)] for i in range(A.rows)]
def vals(xs):return [pack(x) for x in xs]
def dist(A):return sp.simplify(sum(sp.conjugate(v)*v for v in A))
def apply(A,P):return clean(A*P*A.conjugate().T)


def expected_specs():
    rows=[]
    for name,pre in [('zero',[]),('plus',[g('h',0)])]:
        s=fixed_spec('channel_partner_'+name,4,1,0,
            pre+[g('h',1),g('cx',1,2),g('h',2),g('s',2)],[2,3,1,0])
        rows.append((s,0,1,[2,3],None))
    rows.append((fixed_spec('channel_partner_formation',5,1,1,
        [g('cx',1,0),g('s',1),g('h',2),g('cx',2,3),g('h',3),g('s',3)],
        [3,1,4,2,0],purify=True),0,2,[3,1,4],1))
    return rows


def rectangular_channel(junk):
    nf=2 if junk else 1;dim=4*nf;Ks=[]
    inverse=sp.Matrix([[1,-sp.I],[1,sp.I]])/sp.sqrt(2)
    for f in range(nf):
        K=sp.zeros(2,dim)
        for out,c in product(range(2),repeat=2):K[out,c+2*f]=inverse[out,c]
        Ks.append(K)
        for u,v in product(range(2),repeat=2):
            K=sp.zeros(2,dim);K[u,v+2*f+2*nf]=1/sp.sqrt(2);Ks.append(K)
    require(clean(sum((K.conjugate().T*K for K in Ks),sp.zeros(dim)))==sp.eye(dim),'global CPTP completeness, including unused flag one')
    Ms=[clean(sum((K.conjugate().T*E(t)*K for K in Ks),sp.zeros(dim))) for t in range(2)]
    require(Ms[0]+Ms[1]==sp.eye(dim),'pulled-back POVM completeness')
    roots=[clean(M+(2*sp.sqrt(2)-2)*(M-M*M)) for M in Ms]
    for M,K in zip(Ms,roots,strict=True):
        require(M==M.conjugate().T and K==K.conjugate().T and clean(K*K)==M,'Hermitian square root')
        require(all(e>=0 for e in K.eigenvals()),'canonical positive root, excluding post-unitary backaction')
        require(dist(M*M-M)>0,'globally nonprojective effect')
    return Ks,Ms,roots


def channel_output(R,Ks):
    # B is the low bit of input/output; use explicit matrix-index contractions.
    dim=Ks[0].cols
    return sp.Matrix(4,4,lambda i,j:sp.simplify(sum(
        K[i//2,x]*R[2*x+i%2,2*y+j%2]*sp.conjugate(K[j//2,y])
        for K in Ks for x in range(dim) for y in range(dim))))


@lru_cache(maxsize=3)
def reconstruct(index):
    s,a,b,early,junk=expected_specs()[index];n=s['n']+(s['k'] if s['purify_formation'] else 0)
    c,flag=early[0],early[-1];P=signed(s)
    require(P==P.conjugate().T and sp.trace(P)==1 and clean(P*P)==P,'exact pure original signed source')
    Ks,Ms,roots=rectangular_channel(junk is not None)
    R=reduced(P,[b]+early,n);D=channel_output(R,Ks)
    bell=sp.zeros(4);bell[0,0]=bell[0,3]=bell[3,0]=bell[3,3]=sp.Rational(1,2)
    require(D==bell,'decoded Bell premise on actual localBE original source')
    target=[apply(lift(K,early,n),P) for K in roots]
    Z=[lift(E(t),[b],n) for t in range(2)];outgoing=[apply(Q,P) for Q in Z]
    require(target==outgoing and all(sp.trace(Q)==sp.Rational(1,2) for Q in target),'entire original-source recorded density equality')
    require(sum(outgoing,sp.zeros(1<<n))!=P,'recorded equivalence does not assert unmeasured global source unchanged')
    U=gate_matrix(n,g('h',a))*gate_matrix(n,g('cx',c,a))
    Ns=[lift(E(r),[a],n)*U for r in range(2)]
    require(clean(sum((N.conjugate().T*N for N in Ns),sp.zeros(1<<n)))==sp.eye(1<<n),'physical complete continuation')
    tq=[apply(N,Q) for Q in target for N in Ns];oq=[apply(N,Q) for Q in outgoing for N in Ns]
    require(tq==oq,'whole recorded continuation outputs, including unmeasured complement')
    # Independent sum of diagonal C blocks is the forgotten all-Z refinement.
    overs=[]
    for Q in outgoing:
        overs.append(sp.Matrix(1<<n,1<<n,lambda i,j:Q[i,j] if (i>>c)&1==(j>>c)&1 else 0))
    overgaps=[dist(T-Q) for T,Q in zip(overs,outgoing,strict=True)]
    require(all(v>0 for v in overgaps) and [sp.trace(Q) for Q in overs]==[sp.trace(Q) for Q in outgoing],
        'all-Z refinement preserves B probabilities but fails quantum backaction')
    Y0=lift(sp.Matrix([[1,-sp.I],[sp.I,1]])/2,[c],n)
    probefore=[sp.trace(apply(Y0,Q)) for Q in outgoing];proafter=[sp.trace(apply(Y0,Q)) for Q in overs]
    require(probefore!=proafter,'physical Y continuation distinguishes extra C dephasing')
    flipwire=junk if junk is not None else flag
    X=sp.Matrix([[0,1],[1,0]]);V=lift(X,[flipwire],n)
    alts=[apply(V*lift(K,early,n),P) for K in roots]
    require(all(clean((V*lift(K,early,n)).conjugate().T*(V*lift(K,early,n)))==lift(M,early,n)
        for K,M in zip(roots,Ms,strict=True)),'post-unitary preserves actual POVM')
    altgaps=[dist(T-Q) for T,Q in zip(alts,outgoing,strict=True)]
    require(all(v>0 for v in altgaps),'noncanonical backaction invalidates whole-state shortcut')
    wrongspec={**s,'name':s['name']+'_flag_one','schedule':[
        dict(emitted=step['emitted'],gates=step['gates']+[g('x',flag)] if j==0 else step['gates'])
        for j,step in enumerate(s['schedule'])]}
    WP=signed(wrongspec);wrongD=channel_output(reduced(WP,[b]+early,n),Ks)
    wronggaps=[dist(apply(lift(K,early,n),WP)-apply(Z[t],WP)) for t,K in enumerate(roots)]
    require(wrongD==sp.eye(4)/4 and dist(wrongD-bell)>0 and all(v>0 for v in wronggaps),
        'actual legal flag-one source fails decoded Bell and whole-record return')
    dephased=sp.Matrix(4,4,lambda i,j:D[i,j] if i%2==j%2 else 0)
    require(dephased!=D,'outgoing classical readout does not replace coherent decoder output')
    corr=sp.Rational(0)
    if junk is not None:
        ref=s['n'];corr=dist(reduced(P,[a,ref],n)-sp.kronecker_product(reduced(P,[ref],n),reduced(P,[a],n)))
        require(corr>0 and ref not in early and ref!=b,'genuine inaccessible original complement correlations')
    return dict(spec=s,cut=len(early)+1,interior=a,outgoing=b,early=early,
        environment=list(range(s['n'],n)),discarded_junk=junk,full=mat(P),local_BE=mat(R),
        channel=dict(input_dimension=1<<len(early),output_dimension=2,kraus=[mat(K) for K in Ks],decoded_BE=mat(D)),
        effects=[mat(M) for M in Ms],positive_square_roots=[mat(K) for K in roots],
        nonprojectivity=vals([dist(M*M-M) for M in Ms]),target_recorded=[mat(Q) for Q in target],
        outgoing_recorded=[mat(Q) for Q in outgoing],full_recorded_gaps=vals([dist(T-Q) for T,Q in zip(target,outgoing,strict=True)]),
        forgotten_disturbance=pack(dist(sum(outgoing,sp.zeros(1<<n))-P)),complement_correlation_gap=pack(corr),
        exterior_program=[dict(kind='measure',wires=[b],axes=['z'])],
        resources=dict(gate_depth=0,measurement_rounds=1,instruction_depth=1,ancillas=0,measured_qubits=1,free_classical_processing=True),
        continuation=dict(gates=[g('cx',c,a),g('h',a)],measurement=dict(kind='measure',wires=[a],axes=['z']),
            target_law=vals([sp.trace(Q) for Q in tq]),outgoing_law=vals([sp.trace(Q) for Q in oq]),
            full_recorded_gaps=vals([dist(T-Q) for T,Q in zip(tq,oq,strict=True)])),
        controls=dict(flag_one=dict(spec=wrongspec,full=mat(WP),decoded_BE=mat(wrongD),bell_gap=pack(dist(wrongD-bell)),recorded_gaps=vals(wronggaps)),
            all_Z_BC=dict(measured_wires=[b,c],retained_record='B only',retained_probabilities=vals([sp.trace(Q) for Q in overs]),
                full_recorded_gaps=vals(overgaps),Y_C_zero_before=vals(probefore),Y_C_zero_after=vals(proafter)),
            nonpositive_backaction=dict(post_unitary=g('x',flipwire),probabilities=vals([sp.trace(Q) for Q in alts]),full_recorded_gaps=vals(altgaps)),
            coherent_quantum_output=dict(decoded_BE=mat(D),after_outgoing_Z=mat(dephased),gap=pack(dist(D-dephased)))))


SCOPE=dict(actual_original_sources=True,early_decoder='arbitrary CPTP to qubit',
    required_decoded_state='standard Bell',readout='standard Z',
    replaced_operation='canonical positive-square-root instrument of pulled-back decoded Z',
    recorded_return='entire recorded density on original source including inaccessible complement',
    physical_continuations=True,
    continuation_access='complete full-register instrument; no exterior-only or legal-evaporation-continuation claim',
    quantum_decoder_output_replaced=False,full_source_globally_unchanged=False,
    noncanonical_backaction_included=False,exhaustive_CPTP_enumeration=False,full_C5_class_coverage=False,
    semiclassical_formed_layer=False,gravitational_closure=False)


def check_fixture(row,index):
    expected=reconstruct(index)
    require(type(row) is dict and row.keys()==expected.keys(),'complete exact source/channel fixture fields')
    for key,value in expected.items():require(row[key]==value,'independent channel partner reconstruction: '+key)


def check_payload(data):
    require(type(data) is dict and data.keys()=={'version','fixtures','scope'} and data['version']==1,'channel shortcut version and fields')
    require(data['scope']==SCOPE,'exact canonical classical-readout scope and unresolved exclusions')
    require(len(data['fixtures'])==3,'all declared legal original sources')
    for index,row in enumerate(data['fixtures']):check_fixture(row,index)
    return dict(fixtures=3,rectangular_kraus_operators=20,globally_nonprojective_effects=6,
        full_recorded_returns=6,whole_continuation_returns=12,negative_controls=12,
        inaccessible_correlated_complement=True,quantum_decoder_output_replaced=False,
        exhaustive_CPTP_enumeration=False,full_C5_class_coverage=False)


def main():
    base=ROOT/'certificates/channel_partner_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for path,digest in manifest[group].items():
            require(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'channel partner provenance '+path)
    print('PASS independent CPTP partner/readout/full-source check: '+json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
