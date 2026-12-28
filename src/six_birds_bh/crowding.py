"""Exact finite Markov crowding controls; no inward-geometry interpretation."""
from fractions import Fraction as F

def enc(v):
    if isinstance(v, F): return str(v)
    if isinstance(v, list): return [enc(x) for x in v]
    if isinstance(v, dict): return {k:enc(x) for k,x in v.items()}
    return v


def tv(p, q): return sum((abs(a-b) for a,b in zip(p,q)), F())/2


def step(p, kernel): return [sum((p[i]*kernel[i][j] for i in range(2)), F()) for j in range(2)]


def produce():
    kernel = [[F(3,4),F(1,4)],[F(1,4),F(3,4)]]
    lam = max(tv(a,b) for a in kernel for b in kernel)
    laws = [[F(a,16),1-F(a,16)] for a in range(17)]
    transitions = [step(p,kernel) for p in laws]
    pair_checks = [{'p':i,'q':j,'before':tv(p,q),'after':tv(transitions[i],transitions[j]),
                    'coefficient_times_before':lam*tv(p,q)}
                   for i,p in enumerate(laws) for j,q in enumerate(laws)]
    biases=[]
    for a in range(17):
        d=F(a,32)
        p=[F(1,2)+d,F(1,2)-d]
        q=p[::-1]
        ps,qs=step(p,kernel),step(q,kernel)
        ep=tv(p,ps)
        biases.append({'delta':d,'p':p,'q':q,'p_step':ps,'q_step':qs,
                       'p_epsilon':ep,'q_epsilon':tv(q,qs),'separation':tv(p,q),
                       'theorem_floor':2*ep/(1-lam),'saturates':True})
    identity=[[F(1),F()],[F(),F(1)]]
    return enc({'schema':'p43-t9-crowding-v1',
        'scope':{'probabilities':'actual nonnegative normalized finite real laws; exact rational fixture values',
                 'generic':'Lean contraction/separation/uniqueness quantifies over all finite nonempty real-law carriers',
                 'kernel':'independently declared two-state Markov control; not derived inward focusing or geometry',
                 'physical':'no singularity, curvature, or quantum-channel identification',
                 'stationarity':'generic theorem asserts at most one stationary law under strict contraction; this fixture constructs uniform'},
        'kernel':kernel,'row_TV':[[tv(a,b) for b in kernel] for a in kernel],
        'dobrushin':lam,'strict':lam<1,'uniform':[F(1,2),F(1,2)],
        'laws':laws,'transitions':transitions,'all_pairs':pair_checks,'sharp_biases':biases,
        'identity_control':{'kernel':identity,'dobrushin':F(1),'strict':False,
            'stationary_laws':identity,'transitions':[step(p,identity) for p in identity],
            'separation':tv(*identity),'epsilon':F(), 'theorem_applicable':False,
            'positive_denominator':False,'counterfactual_totalized_zero_floor':F()}})

