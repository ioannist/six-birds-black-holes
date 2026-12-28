#!/usr/bin/env python3
"""Check exact source inputs, completed comparison filter and actual margin."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/'certificates/finite_parity_return_v1.json'


def require(ok,message):
    if not ok:raise AssertionError(message)


def check(data):
    require(data['schema']=='bh-finite-collapse-parity-return-v1','schema')
    require(data['source']=='actual canonical modes of the past-vacuum 1+1 conformal null-shell field','source')
    m=data['modes']
    require({k:v for k,v in m.items() if k not in ('omega_interval','norm_squared_interval')}==
        dict(envelope='beta3(2y/L), compact C2',omega='log(3)/pi',lambda_exact='1/3',L=128,
             radius_over_M='1/1000',inner_gap_over_M='exp(-256)/1000',
             physical_killing_frequency='log(3)/(4*pi*M)'), 'actual finite packet')
    from check_smoothness_pulse import log_bounds,pi_bounds
    l,p=log_bounds(3),pi_bounds()
    require(l[0]>1 and p[1]*p[1]<10,'transcendental inputs')
    low,high=map(Q,m['omega_interval'])
    require(low<=l[0]/p[1] and high>=l[1]/p[0],'actual frequency')
    nl,nh=map(Q,m['norm_squared_interval'])
    require(nl<=4/(high*128*Q(151,630)) and nh>=4/(low*128*Q(151,630)) and nh<2,'actual normalization')
    require(data['earned_inputs']==dict(I0='151/630',C0_squared='840/151',C0_squared_upper='6',
                cosh_2r='5/4',sinh_2r='3/4',exp_2r='2',global_f_second_upper='2/3',
                pi_squared_upper='10',log3_lower='1',all_entry_source_error_upper='1/500000'),'earned moment inputs')
    require(Q(840,151)<6 and Q(151,630)>Q(1,5),'source envelope inequalities')
    r=data['number_return']
    require(Q(r['flat_number_upper'])==Q(5,2048) and
            Q(r['source_number_error_upper'])==4*Q(1,500000),'actual source moment error')
    total=Q(5,2048)+Q(1,125000)
    require(Q(r['actual_number_upper'])==total and Q(r['trace_distance_upper'])==Q(1,20)
            and total<Q(1,400),'number to pure-target return')
    require(data['local_filter']==dict(kept_levels=[0,1],success_kraus='|0><0|+|1><1|',
                failure_kraus='|fallback><n| for every n>=2',A_fallback=0,B_fallback=1,
                B_phase_correction='Z on captured B qubit after local filter',
                failure_flag_retained=True,all_failures_included=True,postselected=False,
                bell_yes_requires_both_success_flags=True),'completed local filter')
    # Independent target output from infinite geometric Schmidt weights.
    # Off-diagonal 00/11 survives; the ENTIRE remaining tail maps to01.
    expected=[['8/9','0','0','8/27'],['0','1/81','0','0'],
              ['0','0','0','0'],['8/27','0','0','8/81']]
    c=data['comparison']
    require(c['label']=='filtered TMS comparison only' and c['output_matrix']==expected,'actual comparison channel')
    require(c['matrix_scope']=='qubit marginal after tracing retained local flags' and
            c['local_flag_probabilities']=={'00':'80/81','11':'1/81'},'actual retained target flags')
    require([c['success_mass'],c['failure_mass'],c['conditional_bell'],c['unconditional_bell']]==
            ['80/81','1/81','4/5','64/81'],'weighted versus conditioned target law')
    matrix=[[Q(x) for x in row] for row in expected]
    require(sum(matrix[i][i] for i in range(4))==1 and matrix[0][0]*matrix[3][3]==matrix[0][3]**2,'actual normalized positive target')
    lower=Q(64,81)-Q(1,20)
    actual=data['actual_return']
    require(actual==dict(comparison_distance_upper='1/20',unconditional_bell_lower_strict=str(lower),
                        event='both local success flags AND Bell YES',threshold='7/10',
                        strict_margin_lower=str(lower-Q(7,10)),implementation_error_allowance='1/25',
                        margin_after_implementation_error=str(lower-Q(7,10)-Q(1,25)))
            and lower>Q(7,10)+Q(1,25),'actual source threshold and implementation allowance')
    dc=data['dephasing_control']
    require(dc['output_matrix']==[[expected[i][j] if i==j else '0' for j in range(4)] for i in range(4)],'actual dephasing')
    require(dc['same_local_populations'] is True and dc['unconditional_bell']=='40/81'
            and dc['threshold_passes'] is False,'coherence-sensitive control')
    require(data['missing_phase_control']==dict(unconditional_bell='16/81',threshold_passes=False),
            'earned phase convention')
    return dict(actual_source_bounds=1,completed_local_filters=2,comparison_matrix_entries=16,
                unconditional_thresholds=1,dephasing_controls=1,phase_controls=1,old_model_runs=0)


def corruptions(data):
    mutations=[lambda x:x['modes'].update(L=32),lambda x:x['modes'].update(lambda_exact='1'),
       lambda x:x['modes'].update(inner_gap_over_M='0'),
       lambda x:x['number_return'].update(actual_number_upper='0'),
       lambda x:x['number_return'].update(trace_distance_upper='0'),
       lambda x:x['local_filter'].update(postselected=True),
       lambda x:x['local_filter'].update(all_failures_included=False),
       lambda x:x['local_filter'].update(B_fallback=0),
       lambda x:x['local_filter'].update(B_phase_correction='identity'),
       lambda x:x['comparison'].update(unconditional_bell='4/5'),
       lambda x:x['comparison'].update(failure_mass='0'),
       lambda x:x['comparison']['output_matrix'][0].__setitem__(3,'0'),
       lambda x:x['actual_return'].update(unconditional_bell_lower_strict='1'),
       lambda x:x['dephasing_control'].update(threshold_passes=True)]
    for mutate in mutations:
        d=deepcopy(data);mutate(d)
        try:check(d)
        except (AssertionError,KeyError,ValueError):continue
        raise AssertionError('corrupt finite filter return accepted')
    return len(mutations)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    if args.write:
        sys.path.insert(0,str(ROOT/'src'))
        from six_birds_bh.finite_parity_return import build_certificate
        CERT.write_text(json.dumps(build_certificate(),indent=2,sort_keys=True)+'\n')
    data=json.loads(CERT.read_text());counts=check(data)
    counts['corruptions_rejected']=corruptions(data)
    counts['certificate_sha256']=hashlib.sha256(CERT.read_bytes()).hexdigest()
    print(json.dumps(counts,sort_keys=True))


if __name__=='__main__':main()
