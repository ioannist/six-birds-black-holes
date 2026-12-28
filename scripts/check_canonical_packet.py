#!/usr/bin/env python3
"""Independent exact-input check of the canonical collapse packet bound."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/canonical_packet_v1.json'


def require(ok,message):
    if not ok:
        raise AssertionError(message)


def check(data):
    require(data['schema']=='bh-canonical-collapse-packet-bound-v1','schema')
    require(data['source']=='past Minkowski in-vacuum, reflected 1+1 conformal null-shell field','actual source')
    s=data['spline']
    require(s['inner_coefficients']==['2/3','0','-4','4'] and
            s['outer_coefficients']==['4/3','-4','4','-4/3'],'actual spline')
    require(s['breakpoints']==['0','1/2','1'] and s['regularity']=='C2 compact','shape domain')
    # Independent rescaled unit-beta3 piece integrals, not producer polynomials.
    i0=Q(33,140)+Q(1,252)
    j0=4*(Q(17,60)+Q(1,20))
    require(Q(s['squared_norm'])==i0 and Q(s['derivative_squared_norm'])==j0,'earned norms')
    m=data['modes']
    require([m['omega'],m['log_halfwidth'],m['radius_over_M']]==['3/10','32','1/1000'],'mode parameters')
    omega,length,radius=Q(3,10),Q(32),Q(1,1000)
    n2=4/(omega*length*i0)
    require(Q(m['normalization_squared'])==n2==Q(525,302),'actual CCR normalization')
    require(m['signs']==dict(outgoing_X='cos',outgoing_P='-sin',interior_X='cos',interior_P='sin'),'inside/outside orientation')
    require(m['ccr']=='[X_out,P_out]=[X_in,P_in]=i; cross commutators zero','canonical convention')
    require(m['entire_frequency_spectrum_retained'] is True,'negative-frequency applicability')
    require(Q(m['c0_squared'])==j0/i0 and Q(m['c0_upper'])==Q(12,5),'envelope derivative input')
    require(j0/i0<Q(12,5)**2 and 4*Q(12,5)/(omega*length)==1,'finite spectral error')
    require(Q(m['out_of_central_frequency_band_weight_upper'])==(j0/i0)/(omega*length)**2,'retained frequency tail')
    require(list(map(Q,m['inner_gap_over_M']))==[radius/Q(3**64),radius/Q(2**64)],'finite positive inner edge')
    d=data['physical_domain']
    require(d==dict(a='1/4',shell_gap_over_M='8',proper_halfwindow_over_M='1/100',
                    proper_s_rate_lower='1/9',p_jacobian_lower='3/5',p_jacobian_upper='16/9',
                    p_second_M_upper='20/9',p_third_M2_upper='45568/6561',eta_M2_upper='1'),'physical domain')
    # e^(1/4)<=4/3 follows from exp x<=1/(1-x). Verify the actual ray constants.
    # The stated M3 instead uses exp(3a)<=64/27, which is the earned cubed bound.
    require((Q(64,27)*Q(89,8))/(16*Q(3,4)**5)==Q(45568,6561),'third derivative bound')
    eta=(Q(16,9)*Q(45568,6561)/6+Q(20,9)**2/4)/(12*Q(3,5)**2)
    require(eta<1,'source kernel coefficient')
    require(radius/4<Q(1,4)*Q(3,4),'physical Lambert branch')
    require(Q(1,100)/9>radius and 8>4+Q(1,100),'earned observer window')
    # A stronger exact exp(163/80) enclosure is checked by the existing independent
    # primitive checker; it executes no old model or producer.
    from check_smoothness_pulse import exp_bounds
    require(2/exp_bounds(Q(163,80))[1]>Q(1,9),'proper time derivative')
    v=data['covariance'];error=n2*radius**2
    require(v['order']==['X_out','P_out','X_in','P_in'] and v['entries_covered']==16,'four-quadrature coverage')
    require(Q(v['all_entry_error'])==error and Q(v['duan_error'])==8*error,'full covariance error')
    w=data['witness'];upper=Q(68,35)+8*error
    require(Q(w['flat_duan_upper'])==Q(68,35) and Q(w['source_duan_upper'])==upper,'source Duan return')
    require(8*error<Q(1,35) and upper<Q(69,35)<2,'strict actual entanglement margin')
    require(w['separable_lower']=='2' and Q(w['strict_margin_lower'])==2-upper,'separable threshold')
    require(w['fixed_coupling_g']=='1' and w['hamiltonian_factor']=='g/2' and
            w['separate_contexts']==['X_out+X_in','P_out-P_in'],'actual Ramsey contexts')
    lo,hi=map(Q,w['source_visibility_product_lower'])
    require(lo<=exp_bounds(-upper/2)[0] and hi>=exp_bounds(-upper/2)[1],'Gaussian product bound')
    blo,bhi=map(Q,w['separable_visibility_product_upper'])
    require(blo<=exp_bounds(Q(-1))[0] and bhi>=exp_bounds(Q(-1))[1] and lo>bhi,'operational threshold margin')
    require(len(data['separable_controls'])==3,'control coverage')
    for c,n in zip(data['separable_controls'],(Q(0),Q(1,8),Q(1,2))):
        require(Q(c['mean_occupation_per_mode'])==n and Q(c['duan'])==2+4*n and
                c['strictly_entangled'] is False,'actual product thermal control')
        low,high=map(Q,c['visibility_product'])
        require(low<=exp_bounds(-1-2*n)[0] and high>=exp_bounds(-1-2*n)[1],'control Born law')
    return dict(canonical_pairs=2,covariance_entries_covered=16,
                strict_source_margins=1,ramsey_contexts=2,separable_controls=3,old_model_runs=0)


def corruptions(data):
    mutations=[lambda x:x['modes'].update(normalization_squared='1'),
               lambda x:x['modes']['signs'].update(outgoing_P='sin'),
               lambda x:x['modes'].update(entire_frequency_spectrum_retained=False),
               lambda x:x['modes'].update(out_of_central_frequency_band_weight_upper='0'),
               lambda x:x['modes']['inner_gap_over_M'].__setitem__(0,'0'),
               lambda x:x['spline'].update(regularity='C-infinity'),
               lambda x:x['physical_domain'].update(eta_M2_upper='0'),
               lambda x:x['covariance'].update(entries_covered=4),
               lambda x:x['covariance'].update(all_entry_error='0'),
               lambda x:x['witness'].update(source_duan_upper='0'),
               lambda x:x['witness'].update(fixed_coupling_g='0'),
               lambda x:x['witness']['source_visibility_product_lower'].__setitem__(0,'1'),
               lambda x:x['separable_controls'][0].update(strictly_entangled=True)]
    for mutation in mutations:
        d=deepcopy(data);mutation(d)
        try:check(d)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupt canonical source certificate accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.canonical_packet import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    data=json.loads(CERT.read_text());counts=check(data)
    counts['corruptions_rejected']=corruptions(data)
    counts['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(counts,sort_keys=True))


if __name__=='__main__':main()
