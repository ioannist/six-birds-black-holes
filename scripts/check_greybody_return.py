#!/usr/bin/env python3
"""Independent exact Gram/coefficient/character check, including corruptions.

The checker constructs entries from the four physical mode features and their
weights, instead of using the producer's Legendre dot-product expression.
It evaluates character laws by integer winding, and keeps the actual physical
coefficients symbolic. It does not import or run the producer.
"""
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'certificates/greybody_return_v1.json'


def frac(x):
    return Q(x)


def validate(d):
    assert d['schema'] == 'bh-greybody-symbolic-return-v1'
    assert d['kernel_normalization'] == '1/(4*pi)'
    assert d['coefficients'] == 'actual gamma0/gamma1 symbols, not fitted or numerically assigned amplitudes'
    assert d['entry_interpretation'] == '(gamma0*A+gamma1*B)*exp(2*pi*i*phase/q)/(4*pi)'
    source = ROOT/d['physical_source']
    assert source == ROOT/'review/work/P8_GREYBODY/PhysicalSource.md'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == d['physical_source_sha256']
    assert d['scope'] == dict(canonical_BMS_anchor_instances=True,
                              arbitrary_net_or_quadrature_executed=False,
                              actual_radial_ODE_numerically_solved=False,
                              symbolic_all_coefficients=True,
                              old_model_runs=0,
                              continuum_unfiltered_spectrum_claimed=False)
    assert len(d['source_enclosures']) == 2
    for ell, e in enumerate(d['source_enclosures']):
        assert e['ell'] == ell
        # Independently integrate r^-2 and 2*r^-3 above r=2.
        total = Q(ell*(ell+1), 2)+Q(1, 4)
        assert frac(e['potential_L1']) == total
        k0 = frac(e['frequency_lower']); assert k0 == Q(3, 2)
        assert 0 <= total/k0 < 1
        upper = (2*k0-total)/(2*(k0-total))
        assert frac(e['incident_norm_upper']) == upper
        assert frac(e['gamma_lower']) == upper**-2
        assert frac(e['gamma_upper']) == 1
        assert 0 < upper**-2 <= 1
    p=d['source_potential_control']
    M,r=frac(p['M']),frac(p['r']);ell=p['ell']
    assert M == 1 and r == 4 and ell == 0
    actual=(1-2*M/r)*(ell*(ell+1)/r**2+2*M/r**3)
    wrong=(1-2*M/r)*(ell*(ell+1)/r**2-2*M/r**3)
    assert actual == frac(p['actual']) == Q(1,64)
    assert wrong == frac(p['conflicting_minus']) == -Q(1,64)
    assert actual > 0 > wrong
    assert len(d['stages']) == 4
    cells=groups=0
    previous_error=None
    for expected_n,s in zip([4,8,16,32],d['stages']):
        n=s['N']; q=s['period']; k=s['mode']
        assert n == expected_n and q == 2*n*n+1
        target=frac(s['rho']); assert target == Q(1,4)
        assert k <= target*q/n < k+1
        rho_j=frac(s['rho_j']);assert rho_j == Q(k*n,q)
        assert frac(s['frequency_ratio_error']) == target-rho_j == Q(1,4*q)
        assert frac(s['offdiag_turns']) == -2*rho_j
        assert frac(s['limiting_offdiag_turns']) == -Q(1,2)
        # Actual exp Lipschitz and gamma0<=1 cancel pi and the 4pi scale:
        # |K_j-K_limit| <= gamma0/(4pi)*2pi*|(-2rho_j)-(-1/2)|.
        physical_error=abs(-2*rho_j+Q(1,2))/2
        assert physical_error == frac(s['physical_swave_offdiag_error_upper'])
        if previous_error is not None:assert physical_error < previous_error
        previous_error=physical_error
        codes=s['encoded_coordinates'];centered=s['centered_coordinates']
        assert codes == [n,q-n] and centered == [n,-n]
        assert s['source_current'] == [False,False]
        assert s['angular_points'] == [[1,0,0],[-1,0,0]]
        # Four unnormalized real harmonics: 1,x0,x1,x2. The weights are
        # gamma0 and three copies of 3*gamma1; sqrt factors are in Lean.
        features=[[1]+list(p) for p in s['angular_points']]
        matrix=s['scaled_matrix'];assert len(matrix)==2
        for i in range(2):
            assert len(matrix[i])==2
            for j in range(2):
                cell=matrix[i][j]
                A=features[i][0]*features[j][0]
                B=sum(3*features[i][m]*features[j][m] for m in range(1,4))
                exponent=(-k*codes[i]+k*codes[j]) % q
                assert frac(cell['gamma0']) == A and frac(cell['gamma1']) == B
                assert cell['phase'] == exponent
                assert (exponent+matrix[j][i]['phase']) % q == 0
                if i==j:assert exponent==0
                cells+=1
        # Exact polynomial trace/determinant (coefficientwise in g0,g1).
        assert list(map(frac,s['scaled_trace'])) == [2,6]
        diagonal=(1,6,9);offdiag=(1,-6,9)
        determinant=[a-b for a,b in zip(diagonal,offdiag)]
        assert list(map(frac,s['scaled_determinant'])) == determinant == [0,12,0]
        assert s['scaled_swave_eigenvalues'] == ['2*gamma0','0']
        # Actual s-wave offdiagonal changes: primitive qth root, exponent!=0.
        assert matrix[0][1]['phase'] != 0
        assert frac(s['naive_fixed_frequency_period_turns']) == target*q/n
        assert (target*q/n).denominator != 1
        assert s['actual_character_period_turns'] == k
        probes=sorted({0,1,q-1,q//2,q//2+1,n})
        rows=s['boundary_compositions'];assert len(rows)==len(probes)**2
        assert {(x['a'],x['b']) for x in rows} == {(a,b) for a in probes for b in probes}
        for c in rows:
            a,b=c['a'],c['b'];summed=c['sum_code'];assert summed==(a+b)%q
            lhs=(-k*summed)%q;rhs=(-k*a-k*b)%q
            assert c['lhs']==lhs and c['rhs']==rhs and lhs==rhs
            # Integer winding, including additions through the cyclic seam.
            assert (-k*(a+b)+k*summed)%q == 0
            groups+=1
    return dict(status='PASS',stages=4,physical_angular_Gram_entries=cells,
                exact_boundary_character_compositions=groups,
                physical_source_enclosures=2,
                fixed_frequency_wrap_controls=4,
                same_current_swave_splits=4,
                actual_radial_ODE_numerical_runs=0,old_model_runs=0)


def corruption_controls(d):
    mutations=[
        lambda x:x.update(kernel_normalization='1'),
        lambda x:x.update(physical_source_sha256='0'*64),
        lambda x:x['source_enclosures'][0].update(potential_L1='-1/4'),
        lambda x:x['source_enclosures'][0].update(gamma_lower='1/1'),
        lambda x:x['source_enclosures'][1].update(incident_norm_upper='1/1'),
        lambda x:x['source_potential_control'].update(actual='-1/64'),
        lambda x:x['stages'][0].update(period=32),
        lambda x:x['stages'][0].update(mode=0),
        lambda x:x['stages'][1].update(rho_j='1/4'),
        lambda x:x['stages'][1].update(source_current=[False,True]),
        lambda x:x['stages'][2]['scaled_matrix'][0][1].update(phase=0),
        lambda x:x['stages'][2]['scaled_matrix'][0][1].update(gamma1='3/1'),
        lambda x:x['stages'][2].update(scaled_determinant=['0/1','0/1','0/1']),
        lambda x:x['stages'][3]['boundary_compositions'][0].update(lhs=1),
        lambda x:x['stages'][3].update(physical_swave_offdiag_error_upper='0/1'),
        lambda x:x['stages'][3].update(naive_fixed_frequency_period_turns='1/1'),
        lambda x:x['stages'][3].update(angular_points=[[1,0,0],[1,0,0]]),
        lambda x:x['scope'].update(actual_radial_ODE_numerically_solved=True),
    ]
    for i,mutate in enumerate(mutations):
        changed=deepcopy(d);mutate(changed)
        try:validate(changed)
        except (AssertionError,KeyError,ValueError,ZeroDivisionError):pass
        else:raise AssertionError(f'corruption {i} was accepted')
    return len(mutations)


if __name__=='__main__':
    data=json.loads(CERT.read_text())
    audit=validate(data);audit['corruptions_rejected']=corruption_controls(data)
    print(json.dumps(audit,sort_keys=True))
