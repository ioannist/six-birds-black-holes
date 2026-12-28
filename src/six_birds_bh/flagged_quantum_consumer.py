"""Completed local flags and a causal fine Bell quantum consumer.

This is the finite interface AFTER local filtering, including failures.
The TMS density is a comparison only. No physical source, field simulation,
original binary-output equivalence or Page-clock return is inferred.
"""
from fractions import Fraction as Q
from .causal_bell_boundary import zero,add,scale,mul,trace,encode,projectors


def eye(n):return [[Q(int(i==j)) for j in range(n)] for i in range(n)]


def kron(a,b):
    return [[a[i//len(b)][j//len(b)]*b[i%len(b)][j%len(b)]
             for j in range(len(a)*len(b))] for i in range(len(a)*len(b))]


def flag_block(flag,ab):
    a=zero(16)
    for i in range(4):
        for j in range(4):a[4*flag+i][4*flag+j]=ab[i][j]
    return a


def partial_flags(a):
    return [[sum((a[4*f+i][4*f+j] for f in range(4)),Q(0))
             for j in range(4)] for i in range(4)]


def apply(p,x):return mul(mul(p,x),p)


def build_certificate():
    ps=projectors();full_bell=kron(eye(4),ps[0]);yes=flag_block(3,ps[0])
    ops=[]
    for f in range(4):
        for b in range(4):
            ops.append(dict(flags=[bool(f//2),bool(f%2)],bell=b,
                completed_YES=(f==3 and b==0),op=encode(flag_block(f,ps[b]))))
    kraus=[flag_block(f,ps[b]) for f in range(4) for b in range(4)]
    v=[Q(1),Q(0),Q(0),Q(1,3)]
    success=[[Q(8,9)*x*y for y in v] for x in v]
    failure=zero(4);failure[1][1]=Q(1,81)
    sources=[('TMS_comparison_only',add(flag_block(3,success),flag_block(0,failure)))]
    sources += [('Bell_flag_'+str(f),flag_block(f,ps[0])) for f in range(4)]
    sources.append(('phase_control',flag_block(3,ps[1])))
    dephased=zero(4);dephased[0][0]=dephased[3][3]=Q(1,2)
    sources.append(('coherence_control',flag_block(3,dephased)))
    cases=[]
    for name,rho in sources:
        out=zero(16)
        for op in kraus:out=add(out,apply(op,rho))
        selected=apply(yes,rho)
        cases.append(dict(name=name,input=encode(rho),output_AB=encode(partial_flags(out)),
            completed_YES=str(trace(selected)),retained_AB_Bell=str(trace(mul(full_bell,out))),
            total_mass=str(trace(out))))
    # Nonclassical reference coherence survives in the weighted YES branch.
    rho=zero(8)
    for i in [0,7]:
        for j in [0,7]:rho[i][j]=Q(1,2)
    y=apply(kron(eye(2),ps[0]),rho)
    yref=[[sum((y[4*a+i][4*b+i] for i in range(4)),Q(0)) for b in range(2)] for a in range(2)]
    return dict(schema='bh-flagged-quantum-consumer-v1',
        indexing='successA,successB,A,B; false=0,true=1; flags are measured and retained',
        kraus=ops,bell_effect=encode(full_bell),completed_YES_effect=encode(yes),
        positive_gap=encode(add(full_bell,scale(yes,-1))),cases=cases,
        reference_case=dict(flags=[True,True],input_RefAB=encode(rho),
            weighted_YES_Ref=encode(yref),scope='finite example; universal reference-bearing instrument is formalized separately'),
        conditional_threshold=dict(source_YES_lower='1199/1620',total_implementation_error_upper='1/25',
            completed_YES_strict_lower=str(Q(1199,1620)-Q(1,25)),partner_BC_Bell_lower='4/5',
            accepted_monogamy_upper='3/2',strict_gap='1/8100',
            joint_matching_probability_error_sum_must_exceed='1/8100',
            physical_implementation_bound_fully_paid=False),
        scope='Literal finite flag readout followed by fine Bell instrument; all failures retained. '
              'Universal dual effect/gap identity and conditional monogamy consumer, not a physical '
              'field/source/Page adapter or equality to binary quantum outputs.',old_model_runs=0)
