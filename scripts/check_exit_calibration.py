#!/usr/bin/env python3
"""Independent new consuming projection over accepted cached source evidence."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parents[1]
PUBLIC_SOURCE = 'certificates/spacetime_calibration_v1.json'


def need(ok,message):
    if not ok: raise ValueError(message)


def audit(data, *, public=False):
    contract=json.loads((ROOT/'bridges/singularity/exit_limit/CONTRACT.json').read_text())
    need(data['schema']=='bh-exit-calibration-return-v1' and
         data['scope']=='new_last_event_projection_no_source_model_rerun','return scope')
    need(data['parent_evidence']==contract['parent_evidence'],'immutable parent bindings')
    if public:
        need(contract['source_certificate'] == PUBLIC_SOURCE, 'public spacetime calibration source')
        need(sum(item['path'] == PUBLIC_SOURCE for item in data['parent_evidence']) == 1,
             'unique public spacetime calibration binding')
    for item in data['parent_evidence']:
        if not public or item['path'] == PUBLIC_SOURCE:
            need(hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256'],'current parent binding')
    source=json.loads((ROOT/contract['source_certificate']).read_text())
    need(len(data['returns'])==len(source['experiments'])==3,'original return coverage')
    for row,case in zip(data['returns'],source['experiments']):
        need(row['name']==case['name'],'original experiment identity')
        actual=case['states'];event_indices=[r['round'] for r in actual if r['source_current'] is not None]
        whole_indices=[r['round'] for r in actual if r['op_state'][0]>0 and r['op_state'][1]>0]
        need(event_indices and whole_indices,'actual last is nonempty')
        last=max(event_indices);last_h9=max(whole_indices)
        need(row['last_source_index']==last==row['last_h9_index']==last_h9,'actual source/H9 last equality')
        last_row=next(r for r in actual if r['round']==last)
        need(row['last_payload']==last_row['source_current']==last_row['state_current'],'same actual full payload')
        r0,delta,k=(F(case[key]) for key in ['r0','delta','kappa'])
        time,radius=F(last_row['affine_time']),F(last_row['source_radius'])
        need(F(row['last_time'])==time==last*delta/k and F(row['last_radius'])==radius==r0-k*time,
             'actual same-event time/point')
        endpoint=r0/k;gap=endpoint-time;step=delta/k
        need(F(row['endpoint'])==endpoint and F(row['time_gap'])==gap and F(row['clock_step'])==step,
             'actual metric-normalized rate inputs')
        need(0<gap<=step and 0<radius<=delta,'actual time/radius one-step bill')
        absent=min(r['round'] for r in actual if r['source_current'] is None)
        absent_row=next(r for r in actual if r['round']==absent)
        need(row['first_no_point_index']==absent and absent_row['affine_time'] is None,'no point is not an event')
        label=absent*delta/k
        need(F(row['no_point_label_time'])==label and F(row['no_point_label_gap'])==label-endpoint
             and 0<=label-endpoint<step,'coarse absence-label bill')
        receipt=max(r['round'] for r in actual if r['op_state'][1]>0)
        receipt_row=next(r for r in actual if r['round']==receipt)
        need(row['screen_only_last_index']==receipt>last and row['screen_only_current'] is None
             and receipt_row['source_current'] is None,'receipt not geometric current')
        need(row['none_fallback_used'] is False and last_row['source_current'] is not None,
             'zero fallback is unused even when actual last index is0')
    return dict(cached_source_returns=3,new_time_rate_bills=3,receipt_role_controls=3,
                actual_source_model_runs=0,parent_identities=1 if public else len(data['parent_evidence']))


def rejections(original, *, public=False):
    changes=[lambda d:d['returns'][0].__setitem__('last_source_index',4),
             lambda d:d['returns'][0].__setitem__('last_time',d['returns'][0]['no_point_label_time']),
             lambda d:d['returns'][1].__setitem__('clock_step','2/5'),
             lambda d:d['returns'][2].__setitem__('none_fallback_used',True),
             lambda d:d['returns'][0].__setitem__('last_payload','exact_cells:0'),
             lambda d:d['parent_evidence'][0].__setitem__('sha256','0'*64)]
    for i,change in enumerate(changes,1):
        bad=deepcopy(original);change(bad)
        try: audit(bad, public=public)
        except (ValueError,KeyError,IndexError,ZeroDivisionError): continue
        raise ValueError(f'corruption {i} accepted')
    return len(changes)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--public', action='store_true', help='recompute scientific data without historical review files')
    args = parser.parse_args()
    data=json.loads(args.certificate.read_text());report=audit(data, public=args.public)
    report['corruptions_rejected']=rejections(data, public=args.public)
    print(json.dumps(dict(status='PASS',**report),sort_keys=True))
