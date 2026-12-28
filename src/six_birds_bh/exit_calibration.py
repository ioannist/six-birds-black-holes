"""New last-event projection of immutable accepted source data; no model run."""
from fractions import Fraction as F
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[2]


def build():
    contract=json.loads((ROOT/'bridges/singularity/exit_limit/CONTRACT.json').read_text())
    source=json.loads((ROOT/contract['source_certificate']).read_text())
    rows=[]
    for case in source['experiments']:
        events=[r for r in case['states'] if r['source_current'] is not None]
        h9=[r for r in case['states'] if all(v>0 for v in r['op_state'])]
        last=max(events,key=lambda r:r['round']);last_h9=max(h9,key=lambda r:r['round'])
        absent=min((r for r in case['states'] if r['source_current'] is None),key=lambda r:r['round'])
        receipt=max((r for r in case['states'] if r['op_state'][1]>0),key=lambda r:r['round'])
        r0,delta,kappa=(F(case[k]) for k in ['r0','delta','kappa'])
        time=F(last['affine_time']);endpoint=r0/kappa;label=absent['round']*delta/kappa
        rows.append(dict(name=case['name'],last_source_index=last['round'],
            last_h9_index=last_h9['round'],last_payload=last['source_current'],last_time=str(time),
            last_radius=last['source_radius'],endpoint=str(endpoint),time_gap=str(endpoint-time),
            clock_step=str(delta/kappa),first_no_point_index=absent['round'],
            no_point_label_time=str(label),no_point_label_gap=str(label-endpoint),
            screen_only_last_index=receipt['round'],screen_only_current=receipt['source_current'],
            none_fallback_used=False))
    return dict(schema='bh-exit-calibration-return-v1',
        scope='new_last_event_projection_no_source_model_rerun',
        parent_evidence=contract['parent_evidence'],returns=rows)
