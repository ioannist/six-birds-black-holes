"""Actual original source-point return and its full-reference boundary.

Replays only the four original preparation gates and two-gate CD decoder
needed by this new consumer. No previous model family is rerun.
"""
from fractions import Fraction as Q
from .causal_bell_boundary import zero,add,scale,mul,trace,encode,projectors


def h_gate(rho, bit):
    mask=1<<bit;d=len(rho);result=zero(d)
    for i in range(d):
        for j in range(d):
            for a in range(2):
                for b in range(2):
                    phase=(-1)**(((i>>bit)&1)*a+((j>>bit)&1)*b)
                    result[i][j]+=Q(phase,2)*rho[(i&~mask)|(a<<bit)][(j&~mask)|(b<<bit)]
    return result


def cx_gate(rho, control,target):
    perm=lambda n:n^(((n>>control)&1)<<target)
    return [[rho[perm(i)][perm(j)] for j in range(len(rho))] for i in range(len(rho))]


def original_word(rho):
    return cx_gate(h_gate(cx_gate(h_gate(rho,2),2,1),1),1,0)


def decoder(rho):return h_gate(cx_gate(rho,1,0),1)


def partial(rho,keep):
    n=(len(rho)-1).bit_length();discard=[b for b in range(n) if b not in keep]
    index=lambda x:sum(((x>>b)&1)<<(len(keep)-1-k) for k,b in enumerate(keep))
    result=zero(2**len(keep))
    for i in range(len(rho)):
        for j in range(len(rho)):
            if all(((i>>b)&1)==((j>>b)&1) for b in discard):
                result[index(i)][index(j)]+=rho[i][j]
    return result


def kron(a,b):
    return [[a[i//len(b)][j//len(b)]*b[i%len(b)][j%len(b)]
             for j in range(len(a)*len(b))] for i in range(len(a)*len(b))]


def apply_projector(rho,p):return mul(mul(p,rho),p)


def source_branches(rho):
    ps=projectors();identity=[[Q(int(i==j)) for j in range(4)] for i in range(4)]
    lifts=[kron(p,identity) for p in ps]
    yes=apply_projector(rho,lifts[0])
    q=kron(add(identity,scale(ps[0],-1)),identity)
    binary_no=apply_projector(rho,q);fine_no=zero(16)
    for p in lifts[1:]:fine_no=add(fine_no,apply_projector(rho,p))
    return [binary_no,yes],[fine_no,yes]


def build_certificate():
    cases=[]
    for diary in range(2):
        initial=zero(16)
        for a in range(2):initial[8*a+4*diary][8*a+4*diary]=Q(1,2)
        rho=original_word(initial)
        binary,fine=source_branches(rho)
        target=projectors()[diary]
        bcout=partial(decoder(add(*binary)),[2,1])
        fcout=partial(decoder(add(*fine)),[2,1])
        cases.append(dict(diary=diary,source=encode(rho),AB=encode(partial(rho,[3,2])),
            binary_CQAB=[encode(partial(b,[3,2])) for b in binary],
            fine_CQAB=[encode(partial(b,[3,2])) for b in fine],
            decoded_uninserted_BC=encode(partial(decoder(rho),[2,1])),
            binary_then_decoded_BC=encode(bcout),fine_then_decoded_BC=encode(fcout),
            phase_bell_overlaps=[str(trace(mul(target,x))) for x in [bcout,fcout]]))
    # Actual original formation purifier EF-A, then the same source/decoder
    # words. Trace only D and use (EF,C) as Ref, (A,B) as the physical data.
    initial=zero(32)
    for a in range(2):
        for b in range(2):initial[24*a][24*b]=Q(1,2)
    purified=partial(decoder(original_word(initial)),[4,1,3,2])
    ps=projectors();identity=[[Q(int(i==j)) for j in range(4)] for i in range(4)]
    q=add(identity,scale(ps[0],-1))
    lq=kron(identity,q);binary_no=apply_projector(purified,lq);fine_no=zero(16)
    for p in ps[1:]:fine_no=add(fine_no,apply_projector(purified,kron(identity,p)))
    v=[q[j][i] for i in range(4) for j in range(4)]
    effect=[[v[i]*v[j]/3 for j in range(16)] for i in range(16)]
    # Worst-case positive native call bill. Conditional calls are charged;
    # selectors/exchanges and deployment/storage stay separate resources.
    groups=dict(flag_X=['H','S','S','H']*2,transfer_phase=['S']*2,
        B_phase=['S']*2,fallback_X=['H','S','S','H'],
        EPR_preparation=['H','CX']*2,local_parities=['CX']*4+['H']*4)
    word=[gate for group in groups.values() for gate in group]
    bill=dict(groups=groups,native_calls={g:word.count(g) for g in ['H','S','CX']},
        native_total=len(word),Z_reads=6,fresh_zero_qubits=8,
        analog_selector_pulses=4,conditional_exchange_pulses=2,
        outside_parity_calls=dict(H=2,CX=2),inward_classical_bits=3,
        per_native_read_preparation_error='1/6500',
        conditional_native_error=str(Q(len(word)+6+8,6500)),
        other_existing_error_categories=5,static_B_barrier_error_upper='2^-215',
        conditional_total_error_upper='7/250',
        earned_global_resource_return=False,
        unpaid='moving-A barriers, memory/deployment/communication, material/energy, original native/source/clock return')
    return dict(schema='bh-fine-bell-quantum-return-v1',
        original_source=dict(word=['H_B','CX_BC','H_C','CX_CD'],
            decoder=['CX_CD','H_C'],emission_order=['C','D','B','A'],cut=2,
            B_at_cut='Hole, next-to-emitted; geometric ownership not inferred'),
        cases=cases,shared_B_consumer=dict(AB_source='I_4/4',
            full_CQAB_source_equality=True,pure_BC_Bell_shared_output_exists=False,
            scope='marginal source port only; no arbitrary Ref or full chronology equality'),
        reference_counterexample=dict(input=encode(purified),AB='I_4/4',
            original_purifier_retained=True,comparison_effect=encode(effect),
            binary_NO_probability=str(trace(mul(effect,binary_no))),
            fine_NO_probability=str(trace(mul(effect,fine_no))),
            full_record_reference_distance_lower='1/2'),
        causal_completed_filter_bill=bill,
        fixed_barrier_tail=dict(state='positive two-delta halfline flat-past ground state, actual retarded continuation',
            lambda_M='2^2048',alpha_M_lower=2**15,profile_derivative_upper='2^185',
            prefactor_upper='2^17',decay_exponent_lower=1024,RMS_upper='2^-822',
            full_moving_network_bound_paid=False),
        scope='Original finite source-point quantum return with exact source gates; '
              'different full Ref/post-AB outputs retained. Auxiliary preparation-tail arithmetic only, '
              'no field-source/native emission/Page identification or whole finite-mirror bound.')
