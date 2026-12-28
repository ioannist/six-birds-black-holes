"""New geometric curvature readouts on immutable accepted quantum rows.

No original source producer, matrix audit or old model is rerun. Fractions
represent all finite values; infinity is a tagged limit target, never a float.
"""
from fractions import Fraction as F
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]


def build():
    contract = json.loads((ROOT/'bridges/singularity/curvature/CONTRACT.json').read_text())
    parent = json.loads((ROOT/contract['cached_quantum_source']).read_text())
    lookup = {(s['cells'], s['branch']): (i, s) for i, s in enumerate(parent['stages'])}
    rows = []
    for geometry in contract['geometries']:
        M, R, kappa = (F(geometry[k]) for k in ['M', 'R', 'kappa'])
        A = 2*M/R**3
        for K in contract['selected_cells']:
            h = R/K
            cells = []
            for c in range(K):
                r, t = R-c*h, c*h/kappa
                cells.append(dict(index=c, radius=str(r), affine_time=str(t),
                    angular_gram=str(r**4), riemann_lower=str(2*M*r),
                    curvature=str(2*M/r**3)))
            weights = [F(c['curvature']) for c in cells]
            branches = []
            for b in [False, True]:
                parent_index, source = lookup[K, b]
                rho = [[F(v) for v in line] for line in source['density']]
                probabilities = [rho[2*c][2*c]+rho[2*c+1][2*c+1] for c in range(K)]
                mean = sum(weights[c]*probabilities[c] for c in range(K))
                p = probabilities[-1]
                conditional = [[rho[2*(K-1)+s][2*(K-1)+t]/p for t in range(2)]
                               for s in range(2)]
                branches.append(dict(branch=b, parent_index=parent_index,
                    cell_probabilities=list(map(str, probabilities)),
                    terminal_probability=str(p), terminal_density=[[str(x) for x in line] for line in conditional],
                    terminal_weighted_trace=str(weights[-1]*p), conditional_curvature=str(weights[-1]),
                    mean_curvature=str(mean), mean_lower_bound=str(A*K*K/2),
                    bounded_curvature=str(1/(1+mean)), capacity_envelope=str(F(4,K)),
                    original_probe=source['original_population_probe'],
                    limit_payload=dict(quantum='cellLimitEval', capacity='0',
                        analytic_sign='1' if b else '-1', bounded_curvature='0',
                        decoded_curvature='positive_infinity', spatial_normal_density=False)))
            plus = [F(v) for v in lookup[K, True][1]['raw']]
            minus = [F(v) for v in lookup[K, False][1]['raw']]
            needle = [(x-y)/(2*F(1,K)) for x, y in zip(plus, minus)]
            needle_energy = sum(x*x for x in needle)
            needle_mean = sum(needle[2*c+s]**2*weights[c]
                              for c in range(K) for s in range(2))/needle_energy
            rows.append(dict(geometry=geometry['name'], cells=K, mesh=str(h), sampler_count=K,
                last_option=K-1, last_time=str((K-1)*h/kappa), endpoint=str(R/kappa),
                last_radius=str(h), next_current=None, samples=cells, branches=branches,
                smooth_mean=str(weights[1]), background_curvature=str(A),
                coherent_needle=dict(energy=str(needle_energy), cell_mass='1',
                    mean_curvature=str(needle_mean), capacity_of_span_is_route_capacity=False),
                curvature_limit_signature=[str(A), 'positive_infinity', 'positive_infinity'],
                completed_quotient=[True, False, False],
                curvature_factor=[str(A), 'positive_infinity'],
                old_sign_target=['0', '1', '-1'],
                old_sign_descends=False, zero_code_decodes='positive_infinity'))
    return dict(schema='bh-curvature-return-v1',
        scope='new_curvature_consumption_of_cached_quantum_source',
        parent_evidence=contract['parent_evidence'], returns=rows)
