#!/usr/bin/env python3
"""Independent finite geometric return checker; imports no producer.

Uses the actual angular connection expression rather than the producer's
closed curvature formula, and evaluates the cached site-density trace.
"""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
PUBLIC_SOURCE = 'certificates/witness_return_v2.json'
PUBLIC_MODEL = 'certificates/singularity_v1/models.json'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def angular_readout(M, r):
    # At theta=pi/2: d_theta Gamma^theta_phi_phi=1,
    # d_phi Gamma^theta_theta_phi=0, Gamma^theta_theta_r=1/r,
    # Gamma^r_phi_phi=-F*r. Other angular products vanish.
    lapse = 1-2*M/r
    Rupper = 1+(1/r)*(-lapse*r)
    lower = r*r*Rupper
    gram = r*r*r*r
    return gram, lower, lower/gram


def audit(data, *, public=False):
    contract = json.loads((ROOT/'bridges/singularity/curvature/CONTRACT.json').read_text())
    need(set(data)=={'schema','scope','parent_evidence','returns'}, 'closed top schema')
    need(data['schema']=='bh-curvature-return-v1' and
         data['scope']=='new_curvature_consumption_of_cached_quantum_source', 'scope')
    need(data['parent_evidence']==contract['parent_evidence'], 'parent identities')
    public_parents = {PUBLIC_SOURCE, PUBLIC_MODEL}
    if public:
        need(contract['cached_quantum_source'] == PUBLIC_SOURCE, 'public quantum curvature source')
        need(contract['cached_original_controls'] == PUBLIC_MODEL, 'public original curvature controls')
        bindings = [item['path'] for item in data['parent_evidence'] if item['path'] in public_parents]
        need(len(bindings) == len(public_parents) and set(bindings) == public_parents,
             'unique public curvature source and model bindings')
    for item in data['parent_evidence']:
        if not public or item['path'] in public_parents:
            need(hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256'], 'current parent')
    source = json.loads((ROOT/contract['cached_quantum_source']).read_text())
    cases = {(g['name'], K): g for g in contract['geometries'] for K in contract['selected_cells']}
    need(len(data['returns'])==len(cases), 'case coverage')
    seen = set()
    point_count = route_count = 0
    for row in data['returns']:
        need(set(row)==set(('geometry cells mesh sampler_count last_option last_time endpoint '
            'last_radius next_current samples branches smooth_mean background_curvature coherent_needle '
            'curvature_limit_signature completed_quotient curvature_factor old_sign_target '
            'old_sign_descends zero_code_decodes').split()), 'closed return schema')
        key = row['geometry'], row['cells']
        need(key in cases and key not in seen, 'unique geometry/native cell count')
        seen.add(key); geometry = cases[key]
        M, R, kappa = (F(geometry[k]) for k in ['M','R','kappa'])
        K = key[1]; h = R/K; A = 2*M/R**3
        need(R>0 and kappa>0 and R<2*M and K>=4, 'legal trapped family')
        need(F(row['mesh'])==h and R/h==K==row['sampler_count'], 'independent spatial count')
        need(row['last_option']==K-1 and row['next_current'] is None, 'actual positive last, absent endpoint')
        need(F(row['last_time'])==(K-1)*h/kappa and F(row['endpoint'])==R/kappa,
             'same normalized affine clock')
        need(F(row['last_radius'])==h==R-kappa*F(row['last_time']), 'same last point')
        need(len(row['samples'])==K, 'all geometric samples')
        weights = []
        for c, cell in enumerate(row['samples']):
            need(set(cell)==set('index radius affine_time angular_gram riemann_lower curvature'.split()),
                 'closed geometric schema')
            r = R-c*h; gram, lower, curvature = angular_readout(M,r)
            need(cell['index']==c and F(cell['radius'])==r>0, 'original cell order/radius')
            need(F(cell['affine_time'])==c*h/kappa, 'cell affine clock')
            need(F(cell['angular_gram'])==gram>0 and F(cell['riemann_lower'])==lower,
                 'actual metric/Riemann readout')
            need(F(cell['curvature'])==curvature>0, 'angular sectional map')
            weights.append(curvature); point_count += 1
        need(len(row['branches'])==2 and [x['branch'] for x in row['branches']]==[False,True], 'two original sources')
        cached = {}
        for result in row['branches']:
            need(set(result)==set(('branch parent_index cell_probabilities terminal_probability '
                'terminal_density terminal_weighted_trace conditional_curvature mean_curvature '
                'mean_lower_bound bounded_curvature capacity_envelope original_probe limit_payload').split()),
                'closed density-return schema')
            b = result['branch']; s = source['stages'][result['parent_index']]
            need(s['branch']==b and s['cells']==K, 'same cached original source')
            cached[b] = s
            density = [[F(v) for v in line] for line in s['density']]
            # Actual density-to-operator trace is diagonal, on original sites.
            mean = sum(density[n][n]*weights[n//2] for n in range(2*K))
            ps = [density[2*c][2*c]+density[2*c+1][2*c+1] for c in range(K)]
            eps = F(1,K); denominator = K+eps*eps
            formula = [(1+eps*eps if c==0 else 1)/denominator for c in range(K)]
            need(ps==formula==list(map(F,result['cell_probabilities'])), 'actual cell probability map')
            need(F(result['terminal_probability'])==ps[-1]>0, 'positive terminal probability')
            block = [[density[2*K-2+s0][2*K-2+t]/ps[-1] for t in range(2)] for s0 in range(2)]
            need([[F(x) for x in line] for line in result['terminal_density']]==block==[[F(1,2)]*2]*2,
                 'actual full conditional plus density')
            numerator = sum(density[n][n]*weights[-1] for n in [2*K-2,2*K-1])
            need(F(result['terminal_weighted_trace'])==numerator and
                 F(result['conditional_curvature'])==numerator/ps[-1]==weights[-1]==A*K**3,
                 'same conditional curvature and source event')
            bill = A*K*K/2
            need(F(result['mean_curvature'])==mean and F(result['mean_lower_bound'])==bill<=mean,
                 'actual positive trace and K-squared lower bound')
            need(F(result['bounded_curvature'])==1/(1+mean)>0, 'exact finite bounded coordinate')
            cap = s['capacity']; root = F(cap['square_root_radicand']); trace = F(cap['trace_term'])
            envelope = F(4,K)
            need(F(result['capacity_envelope'])==envelope and trace==F(1,K) and root>=0,
                 'actual cached capacity bill')
            need(root<=(envelope-trace)**2 and envelope>=trace, 'squared exact vanishing capacity bound')
            need(root<=(F(7,16)-trace)**2 and F(7,16)>=trace, 'strict route capacity bound')
            need(F(result['original_probe'])==F(s['original_population_probe'])==(1 if b else -1),
                 'retained analytic sign')
            need(result['limit_payload']==dict(quantum='cellLimitEval',capacity='0',
                 analytic_sign='1' if b else '-1',bounded_curvature='0',
                 decoded_curvature='positive_infinity',spatial_normal_density=False), 'exact typed limit scope')
            route_count += 1
        need(F(row['smooth_mean'])==weights[1] and F(row['background_curvature'])==A,
             'original smooth e2 density control')
        v = [(F(x)-F(y))/(2*F(1,K)) for x,y in zip(cached[True]['raw'],cached[False]['raw'])]
        need(v==[F(1),F(-1)]+[F(0)]*(2*K-2), 'same coherent source needle')
        energy = sum(x*x for x in v)
        actual = sum(v[n]*v[n]*weights[n//2] for n in range(2*K))/energy
        need(row['coherent_needle']==dict(energy=str(energy),cell_mass='1',mean_curvature=str(actual),
             capacity_of_span_is_route_capacity=False) and actual==A, 'coherent union control retained')
        need(row['completed_quotient']==[True,False,False] and
             row['curvature_limit_signature']==[str(A),'positive_infinity','positive_infinity'] and
             row['curvature_factor']==[str(A),'positive_infinity'], 'actual extended-curvature F36 factor')
        need(row['old_sign_target']==['0','1','-1'] and row['old_sign_descends'] is False,
             'curvature completion does not repair old sign obstruction')
        need(row['zero_code_decodes']=='positive_infinity', 'zero code is not finite real curvature')
    return dict(geometry_cases=len(cases),new_curvature_points=point_count,
        cached_quantum_curvature_returns=route_count,terminal_density_returns=route_count,
        capacity_bills=route_count,coherent_union_controls=len(cases),
        extended_F36_controls=len(cases),old_source_model_runs=0,
        parent_identities=len(public_parents) if public else len(data['parent_evidence']))


def rejections(original, *, public=False):
    changes = [
        lambda d:d['returns'][0].__setitem__('sampler_count',5),
        lambda d:d['returns'][0].__setitem__('last_option',4),
        lambda d:d['returns'][0].__setitem__('last_radius','0'),
        lambda d:d['returns'][3].__setitem__('last_time','0'),
        lambda d:d['returns'][0]['samples'][0].__setitem__('curvature','0'),
        lambda d:d['returns'][0]['samples'][-1].__setitem__('radius','3/2'),
        lambda d:d['returns'][0]['branches'][0].__setitem__('mean_curvature','0'),
        lambda d:d['returns'][0]['branches'][0].__setitem__('conditional_curvature','0'),
        lambda d:d['returns'][0]['branches'][0]['terminal_density'][0].__setitem__(1,'0'),
        lambda d:d['returns'][0]['branches'][0].__setitem__('terminal_probability','0'),
        lambda d:d['returns'][0]['branches'][0].__setitem__('bounded_curvature','0'),
        lambda d:d['returns'][0]['branches'][0].__setitem__('capacity_envelope','1/100'),
        lambda d:d['returns'][0]['branches'][0]['limit_payload'].__setitem__('spatial_normal_density',True),
        lambda d:d['returns'][0].__setitem__('zero_code_decodes','0'),
        lambda d:d['returns'][0].__setitem__('old_sign_descends',True),
        lambda d:d['returns'][0]['curvature_limit_signature'].__setitem__(1,'0'),
        lambda d:d['returns'][0]['coherent_needle'].__setitem__('mean_curvature','positive_infinity'),
        lambda d:d['parent_evidence'][0].__setitem__('sha256','0'*64)]
    for i, change in enumerate(changes,1):
        bad = deepcopy(original); change(bad)
        try:
            audit(bad, public=public)
        except (ValueError,KeyError,IndexError,TypeError,ZeroDivisionError):
            continue
        raise ValueError(f'corruption {i} accepted')
    return len(changes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--public', action='store_true', help='recompute scientific data without historical review files')
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    report = audit(data, public=args.public); report['corruptions_rejected'] = rejections(data, public=args.public)
    print(json.dumps(dict(status='PASS', **report),sort_keys=True))
