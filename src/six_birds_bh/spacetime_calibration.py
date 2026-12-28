"""Exact metric/geodesic/operational-source calibration controls."""
from fractions import Fraction as F
from dataclasses import dataclass
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class Jet:
    value: F
    gradient: tuple = (F(0),)*4

    @staticmethod
    def lift(x):
        return x if isinstance(x, Jet) else Jet(F(x))

    def __add__(self, other):
        o = Jet.lift(other)
        return Jet(self.value+o.value, tuple(a+b for a,b in zip(self.gradient,o.gradient)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, tuple(-a for a in self.gradient))

    def __sub__(self, other):
        return self+-Jet.lift(other)

    def __rsub__(self, other):
        return Jet.lift(other)+-self

    def __mul__(self, other):
        o = Jet.lift(other)
        return Jet(self.value*o.value, tuple(a*o.value+self.value*b for a,b in zip(self.gradient,o.gradient)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = Jet.lift(other)
        return Jet(self.value/o.value, tuple((a*o.value-self.value*b)/(o.value**2) for a,b in zip(self.gradient,o.gradient)))

    def __rtruediv__(self, other):
        return Jet.lift(other)/self


def encode(x):
    if isinstance(x, (list, tuple)):
        return [encode(v) for v in x]
    return str(F(x))


def zeros():
    return [[F(0) for _ in range(4)] for _ in range(4)]


def metric_values(m, r, sine):
    g = zeros();g[0][0] = -1+2*m/r;g[0][1] = g[1][0] = F(1)
    g[2][2] = r*r;g[3][3] = r*r*sine*sine
    return g


def metric_record(name, m, r, sine, cosine, kappa):
    rj = Jet(r, (F(0),F(1),F(0),F(0)))
    sj = Jet(sine, (F(0),F(0),cosine,F(0)))
    jg = [[Jet(F(0)) for _ in range(4)] for _ in range(4)]
    jg[0][0] = -(1-2*m/rj);jg[0][1] = jg[1][0] = Jet(F(1))
    jg[2][2] = rj*rj;jg[3][3] = rj*rj*sj*sj
    g = [[v.value for v in row] for row in jg]
    dg = [[[jg[a][b].gradient[k] for b in range(4)] for a in range(4)] for k in range(4)]
    f = 1-2*m/r
    inv = zeros();inv[0][1] = inv[1][0] = F(1);inv[1][1] = f
    inv[2][2] = 1/(r*r);inv[3][3] = 1/(r*r*sine*sine)
    frame = zeros();frame[0][0] = frame[0][1] = F(1)
    frame[1][0] = (f-1)/2;frame[1][1] = (f+1)/2
    frame[2][2] = 1/r;frame[3][3] = 1/(r*sine)
    inverse_frame = zeros();inverse_frame[0][0] = (f+1)/2;inverse_frame[0][1] = -F(1)
    inverse_frame[1][0] = (1-f)/2;inverse_frame[1][1] = F(1)
    inverse_frame[2][2] = r;inverse_frame[3][3] = r*sine
    gamma = [[[sum(inv[a][d]*(dg[b][d][c]+dg[c][d][b]-dg[d][b][c]) for d in range(4))/2
               for c in range(4)] for b in range(4)] for a in range(4)]
    velocity = [F(0),-kappa,F(0),F(0)]
    acceleration = [sum(gamma[a][b][c]*velocity[b]*velocity[c] for b in range(4) for c in range(4)) for a in range(4)]
    null = sum(velocity[a]*g[a][b]*velocity[b] for a in range(4) for b in range(4))
    energy = -sum(g[0][b]*velocity[b] for b in range(4))
    return dict(name=name,M=str(m),r=str(r),sin=str(sine),cos=str(cosine),kappa=str(kappa),
        metric=encode(g),inverse=encode(inv),derivatives=encode(dg),frame=encode(frame),
        inverse_frame=encode(inverse_frame),connection=encode(gamma),
        tangent=encode(velocity),covariant_acceleration=encode(acceleration),
        null_value=str(null),killing_normalization=str(energy))


def experiment(spec):
    m,r0,delta,kappa,v0,phi0,s,c = (F(spec[k]) for k in ['M','r0','delta','kappa','v0','phi0','sin','cos'])
    n = (r0/delta).__ceil__()
    records = [metric_record(f"{spec['name']}:{j}",m,r0-j*delta,s,c,kappa) for j in range(n)]
    def payload(j):
        return f"{spec['name']}:{j}" if r0-j*delta > 0 else None
    def h9_step(state):
        a,screen = state
        return [max(0,a-1), 1 if a > 0 else max(0,screen-1)]
    def encoded(cursor,receipt):
        return [len(range(cursor,n)),int(receipt)]
    def state_lens(state):
        return payload(n-state[0]) if state[0]>0 and state[1]>0 else None
    states=[];cursor,receipt=0,True;state=[n,1]
    for j in range(n+2):
        current = payload(cursor) if receipt else None
        states.append(dict(round=j,cursor=cursor,receipt=receipt,op_state=state,
            source_current=current,state_current=state_lens(state),
            affine_time=str(j*delta/kappa) if current is not None else None,
            source_radius=str(r0-j*delta) if current is not None else None))
        cursor,receipt = cursor+1,r0-cursor*delta>0
        state = h9_step(state)
    squares=[]
    for cursor in range(n+2):
        for receipt in [False,True]:
            encoded_state = encoded(cursor,receipt)
            squares.append(dict(cursor=cursor,receipt=receipt,encoded=encoded_state,
                encoded_next=encoded(cursor+1,r0-cursor*delta>0),
                h9_next=h9_step(encoded_state),
                source_current=payload(cursor) if receipt else None,
                state_current=state_lens(encoded_state)))
    return dict(**spec,cell_count=n,states=states,encoding_squares=squares),records


def controls():
    return [
        dict(name='wrong_clock',experiment='partial_cell',round=1,
             incorrect_affine_time='2/5',correct_affine_time='4/15',
             incorrect_radius='16/15',correct_radius='19/15'),
        dict(name='receipt_is_not_current_point',experiment='partial_cell',round=5,
             screen=1,current=None,raw_radius='-1/3'),
        dict(name='radius_does_not_fix_mass_metric',r='1',M1='1',M2='2',
             gvv1='1',gvv2='3',difference='2'),
        dict(name='radius_does_not_fix_angle_metric',r='1',M='1',
             sin1='1',sin2='3/5',gphiphi1='1',gphiphi2='9/25'),
        dict(name='nonaffine_null_reparametrization',r0='3/2',kappa='1',time='1/4',
             radius='23/16',velocity=['0','-1/2','0','0'],
             acceleration=['0','-2','0','0'],null_value='0',killing_energy='1/2'),
        dict(name='horizon_chart',metric_record='horizon',static_lapse='0',
             ef_regular=True,static_transform_valid=False),
        dict(name='angular_pole',M='1',r='1',sin='0',cos='1',
             metric=encode(metric_values(F(1),F(1),F(0))),kernel_vector=['0','0','0','1'],regular=False),
        dict(name='deleted_acquisition',experiment='exact_cells',round=1,
             op_state=[3,0],source_point='exact_cells:1',state_current=None)
    ]


def build():
    contract=json.loads((ROOT/'bridges/singularity/calibration/CONTRACT.json').read_text())
    protocol=contract['frozen_exact_model_protocol'];cases=[];metrics=[]
    for spec in protocol['experiments']:
        case,records=experiment(spec);cases.append(case);metrics.extend(records)
    for spec in protocol['diagnostic_points']:
        metrics.append(metric_record(spec['name'],*(F(spec[k]) for k in ['M','r','sin','cos','kappa'])))
    return dict(schema='bh-spacetime-calibration-v1',scope='declared_stationary_symbolic_sampler',
        parent_evidence=contract['parent_evidence'],experiments=cases,metric_records=metrics,controls=controls())
