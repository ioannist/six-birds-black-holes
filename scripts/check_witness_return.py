#!/usr/bin/env python3
"""Independent exact audit of original P43 quantum/full-payload returns."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
import check_status_core as e

FILES = ('src/six_birds_bh/witness_return.py', 'scripts/check_witness_return.py',
         'src/six_birds_bh/singularity.py', 'scripts/check_status_core.py')


def scalar(z): return e.q(F(z[0]), 0, F(z[1]), 0)
def norm_sq(z): return F(e.rat(e.mul(z, e.conj(z))))


def evaluate(rho, test):
    value = scalar(test['scalar'])
    for i, j, coefficient in test['entries']:
        if i < len(rho) and j < len(rho):
            value = e.add(value, e.mul(rho[j][i], scalar(coefficient)))
    return value


def audit_stage(row, tests, parent):
    j, k, branch = row['resolution'], row['cells'], row['branch']
    assert type(branch) is bool and k == 2**(j+2) and j in range(5)
    patch = [F(1, k), -F(1, k)]
    raw = [1+(1 if branch else -1)*patch[i] if i < 2 else F(1) for i in range(2*k)]
    assert list(map(F, row['raw'])) == raw
    normalizer = 2*k+F(2, k*k)
    assert sum(x*x for x in raw) == normalizer == F(row['norm_squared'])
    density = [[F(v) for v in r] for r in row['density']]
    assert len(density) == 2*k and all(len(r) == 2*k for r in density)
    for a, b in product(range(2*k), repeat=2):
        assert density[a][b] == raw[a]*raw[b]/normalizer
    assert sum(density[a][a] for a in range(2*k)) == F(row['identity_trace']) == 1
    if j < len(parent['completion']['slices']):
        old = parent['completion']['slices'][j]
        p = next(x for x in old['sources'] if x['process'] == ('plus' if branch else 'minus'))
        assert row['density'] == p['density'] and row['raw'] == p['raw']
    # Full projector diagonal dispersion, not a fitted capacity envelope.
    dispersion = sum((density[a][a]-F(1, 2*k))**2 for a in range(2*k))
    cap = row['capacity']
    assert F(cap['trace_term']) == F(1, k)
    assert F(cap['square_root_radicand']) == 2*dispersion == F(4*k**3+k-1, k*(k**3+1)**2)
    assert 0 <= 2*dispersion <= F(9, k**4)
    assert F(cap['upper_bound']) == F(1, k)+F(3, k*k) <= F(4, k)
    assert cap['limit'] == '0'
    weight = F(k*k, 2)+F(1, 2*k)
    probe = weight*(density[0][0]-density[1][1])
    assert weight == F(row['population_weight'])
    assert probe == F(row['original_population_probe']) == (1 if branch else -1)
    assert row['witness'] is bool(probe == 1)
    assert F(row['epsilon_squared']) == F(1, k)
    rho = [[e.q(x) for x in r] for r in density]
    assert len(row['quantum_returns']) == len(tests)
    bills = []
    for test, result in zip(tests, row['quantum_returns']):
        actual = evaluate(rho, test)
        limit = scalar(test['scalar'])
        bill = 2*sum(abs(F(z[0]))+abs(F(z[1])) for _, _, z in test['entries'])
        bills.append(bill)
        assert scalar(result['value']) == actual and scalar(result['limit_value']) == limit
        assert F(result['coefficient_bill']) == bill and F(result['original_error_bound']) == bill/k
        assert norm_sq(e.sub(actual, limit)) <= (bill/k)**2
        if k >= row['sufficient_coverage_cells']:
            assert norm_sq(e.sub(actual, limit)) <= F(1, k)
    from math import ceil
    assert row['sufficient_coverage_cells'] == max(16, max(ceil(b*b) for b in bills))
    if k >= row['sufficient_coverage_cells']:
        assert F(4, k)**2 <= F(1, k)
    return rho


def audit_pool(pool, tests, cell_observables=None):
    assert len(pool) == 2 and [w['witness'] for w in pool] == [False, True]
    for w in pool:
        assert w['capacity'] == '0' and F(w['analytic']) == (1 if w['witness'] else -1)
        assert [scalar(x) for x in w['quantum']] == [scalar(t['scalar']) for t in tests]
    # Same quantum and capacity coordinates cannot determine the original sign.
    assert pool[0]['quantum'] == pool[1]['quantum']
    assert pool[0]['capacity'] == pool[1]['capacity']
    assert pool[0]['analytic'] != pool[1]['analytic']
    if cell_observables is not None:
        for w in pool:
            assert list(map(scalar,w['cell_quantum'])) == [cell_limit(t) for t in cell_observables]


def cell_limit(test):
    return e.scale(e.total(scalar(z) for row in test['block'] for z in row),F(1,2))


def audit_cell(row, tests):
    k = row['cells'];d = F(1,k);sgn = 1 if row['branch'] else -1
    rho = [[F(v) for v in r] for r in row['density']]
    internal = [[sum(rho[2*c+s][2*c+t] for c in range(k)) for t in range(2)] for s in range(2)]
    expected = [[(k+d*d+2*sgn*d)/(2*(k+d*d)),(k-d*d)/(2*(k+d*d))],
                [(k-d*d)/(2*(k+d*d)),(k+d*d-2*sgn*d)/(2*(k+d*d))]]
    assert internal == expected
    assert [[scalar(v) for v in r] for r in row['internal_density']] == [[e.q(v) for v in r] for r in internal]
    assert sum(internal[s][s] for s in range(2)) == 1
    assert len(tests) == len(row['cell_quantum_returns']) == 10
    bills = []
    for i,(test,result) in enumerate(zip(tests,row['cell_quantum_returns'])):
        block = [[scalar(z) for z in r] for r in test['block']]
        actual = e.total(e.mul(block[s][t],e.q(internal[t][s])) for s,t in product(range(2),repeat=2))
        for a,b,z in test['entries']:
            if max(a,b)<2*k: actual = e.add(actual,e.mul(scalar(z),e.q(rho[b][a])))
        target = cell_limit(test)
        assert scalar(result['value']) == actual and scalar(result['limit_value']) == target
        if i<7: assert actual == scalar(row['quantum_returns'][i]['value'])
        diag = e.sub(block[0][0],block[1][1]);off = e.add(block[0][1],block[1][0])
        bill = sum(abs(x) for x in diag+off)+2*sum(abs(F(z[0]))+abs(F(z[1])) for _,_,z in test['entries'])
        bills.append(bill)
        assert F(result['coefficient_bill']) == bill and F(result['original_error_bound']) == bill/k
        assert norm_sq(e.sub(actual,target)) <= (bill/k)**2
        if k>=row['cell_coverage_cells']: assert norm_sq(e.sub(actual,target))<=F(1,k)
    from math import ceil
    assert row['cell_coverage_cells'] == max(16,max(ceil(x*x) for x in bills))
    # Actual uniform internal measurements; the compact local X test has a different limit.
    assert scalar(row['cell_quantum_returns'][7]['value']) == e.q((k-d*d)/(k+d*d))
    assert scalar(row['cell_quantum_returns'][8]['value']) == e.Z
    assert scalar(row['cell_quantum_returns'][9]['value']) == e.q(2*sgn*d/(k+d*d))
    assert [cell_limit(t) for t in tests[-3:]] == [e.O,e.Z,e.Z]


def audit_normalization(data):
    assert data == dict(raw_zero_identity='0', boundary_identity='1',
                        finite_projection_values=['0']*4, projection_ranks=[1, 2, 8, 64])
    assert sum([F(0)]*8) == F(data['raw_zero_identity'])
    # lambda I + F has boundary evaluation lambda; every finite projection has lambda0.
    assert F(data['boundary_identity']) == 1
    assert all(F(x) == 0 for x in data['finite_projection_values'])


def audit_positivity(data):
    assert data == dict(scalar='-1', finite_repair_rank=8, finite_window_basis_value='1',
                        outside_basis_value='-1', boundary_value='-1', globally_positive=False)
    # -I+2P8 passes its finite 8-site cut but fails on the actual outside basis.
    assert -1+2 == F(data['finite_window_basis_value'])
    assert -1+0 == F(data['outside_basis_value']) == F(data['boundary_value']) < 0


def audit_phase(control, source, tests):
    assert control['resolution'] == 0 and control['branch'] is True
    rho = [[e.q(F(x)) for x in r] for r in source['density']]
    phase = [e.J if i == 1 else e.O for i in range(len(rho))]
    changed = [[e.mul(e.mul(phase[i], rho[i][j]), e.conj(phase[j]))
                for j in range(len(rho))] for i in range(len(rho))]
    assert control['diagonal_unchanged'] is True
    assert all(changed[i][i] == rho[i][i] for i in range(len(rho)))
    before = [evaluate(rho, t) for t in tests]
    after = [evaluate(changed, t) for t in tests]
    assert list(map(scalar, control['before'])) == before
    assert list(map(scalar, control['after'])) == after
    assert before[2] != after[2] and before[3] != after[3]


def verify(data):
    assert data['schema'] == 'normalized-cell-quantum-witness-return-v2'
    assert data['scope'] == dict(original_P43_sources=True, all_test_limit_requires_separate_proof=True,
        tested_observables=7, algebraic_positive_unital_completion=True,
        uniform_internal_qubit_tests=True,internal_limit='pure-plus-qubit',normal_density_completion=False,
        normalized_zero_vector=False, analytic_sign_from_quantum_state=False, physical_curvature=False,
        uniformly_bounded_population_probe=False, old_model_entrypoints_run=False)
    parent_path = ROOT/data['parent_certificate']
    assert str(parent_path.relative_to(ROOT)) == 'certificates/singularity_v1/models.json'
    assert hashlib.sha256(parent_path.read_bytes()).hexdigest() == data['parent_sha256']
    parent = json.loads(parent_path.read_text())
    tests = data['observables']
    assert [x['name'] for x in tests] == ['identity', 'matrix00', 'coherenceX', 'coherenceY',
        'complex-shift', 'positive-gram', 'fixed-distant-site']
    for t in tests:
        assert len({(i,j) for i,j,_ in t['entries']}) == len(t['entries'])
        assert all(type(i) is int and type(j) is int and min(i,j) >= 0 for i,j,_ in t['entries'])
    assert tests[0]['scalar'] == ['1','0'] and tests[0]['entries'] == []
    assert tests[2]['entries'] == [[0,1,['1','0']],[1,0,['1','0']]]
    assert tests[3]['entries'] == [[0,1,['0','-1']],[1,0,['0','1']]]
    assert tests[-1]['entries'] == [[100,100,['1','0']]]
    cell_tests = data['cell_observables']
    assert [t['name'] for t in cell_tests] == [t['name'] for t in tests]+['uniformX','uniformY','uniformZ']
    for old,new in zip(tests,cell_tests):
        assert new['entries'] == old['entries']
        assert new['block'] == [[old['scalar'],['0','0']],[['0','0'],old['scalar']]]
    assert cell_tests[-3]['block'] == [[['0','0'],['1','0']],[['1','0'],['0','0']]]
    assert cell_tests[-2]['block'] == [[['0','0'],['0','-1']],[['0','1'],['0','0']]]
    assert cell_tests[-1]['block'] == [[['1','0'],['0','0']],[['0','0'],['-1','0']]]
    assert len(data['stages']) == 10
    assert [(s['resolution'],s['branch']) for s in data['stages']] == list(product(range(5),(False,True)))
    for s in data['stages']:
        audit_stage(s,tests,parent)
        audit_cell(s,cell_tests)
    audit_pool(data['limit_pool'],tests,cell_tests)
    audit_normalization(data['normalization_control'])
    audit_positivity(data['positivity_control'])
    audit_phase(data['phase_control'], data['stages'][1], tests)
    return parent


def corruptions(data, parent):
    rejected = []
    def reject(label, item, change, check):
        item = deepcopy(item)
        change(item)
        try: check(item)
        except (AssertionError, ValueError): rejected.append(label)
        else: raise AssertionError('accepted corruption: '+label)
    check_stage = lambda row: audit_stage(row, data['observables'], parent)
    for name, change in [
        ('normalization', lambda r:r['density'][0].__setitem__(0,'1')),
        ('offdiagonal', lambda r:r['density'][0].__setitem__(1,'0')),
        ('population-weight', lambda r:r.__setitem__('population_weight','1')),
        ('analytic-target', lambda r:r.__setitem__('original_population_probe','1')),
        ('capacity-radicand', lambda r:r['capacity'].__setitem__('square_root_radicand','0')),
        ('capacity-limit', lambda r:r['capacity'].__setitem__('limit','1')),
        ('identity-return', lambda r:r['quantum_returns'][0].__setitem__('value',['0','0'])),
        ('witness-sign', lambda r:r.__setitem__('witness',True)),
        ('finite-coverage', lambda r:r.__setitem__('sufficient_coverage_cells',1))]:
        reject(name,data['stages'][0],change,check_stage)
    reject('pool-quantum',data['limit_pool'],lambda p:p[0]['quantum'].__setitem__(0,['0','0']),
           lambda p:audit_pool(p,data['observables']))
    reject('pool-analytic',data['limit_pool'],lambda p:p[0].__setitem__('analytic','1'),
           lambda p:audit_pool(p,data['observables']))
    reject('rawzero-normalization',data['normalization_control'],
           lambda p:p.__setitem__('raw_zero_identity','1'),audit_normalization)
    reject('finitecut-positivity',data['positivity_control'],
           lambda p:p.__setitem__('globally_positive',True),audit_positivity)
    reject('coherence-ablation',data['phase_control'],lambda p:p.__setitem__('after',p['before']),
           lambda p:audit_phase(p,data['stages'][1],data['observables']))
    reject('uniform-qubit-loss',data['stages'][0],
           lambda r:r['cell_quantum_returns'][7].__setitem__('limit_value',['0','0']),
           lambda r:audit_cell(r,data['cell_observables']))
    reject('internal-marginal',data['stages'][0],
           lambda r:r['internal_density'][0][1].__setitem__(0,'0'),
           lambda r:audit_cell(r,data['cell_observables']))
    return rejected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check',type=Path)
    args = parser.parse_args()
    assert (args.output is None) != (args.check is None)
    if args.output:
        from six_birds_bh.witness_return import build
        data = build()
    else:
        data = json.loads(args.check.read_text())
    parent = verify(data)
    rejected = corruptions(data,parent)
    audit = dict(status='PASS',actual_normalized_source_stages=10,scalar_restriction_test_returns=70,
                 cell_quantum_test_returns=100,actual_internal_marginals=10,
                 original_parent_density_matches=8,actual_capacity_returns=10,
                 original_scaled_probe_returns=10,fixed_witness_pool=2,
                 phase_coherence_controls=1,normalization_and_positivity_controls=2,
                 rejected_corruptions=len(rejected),
                 source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in FILES})
    if args.output:
        assert not args.output.exists()
        args.output.parent.mkdir(parents=True,exist_ok=True)
        data['audit'] = audit
        args.output.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    else: assert data['audit'] == audit
    print(json.dumps(audit))


if __name__ == '__main__': main()
