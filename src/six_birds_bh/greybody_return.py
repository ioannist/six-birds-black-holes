"""Exact symbolic physical-band/finite-character fixtures for P8.GREYBODY.

The actual Schwarzschild gamma_l remain symbols with proved source enclosures.
No chosen numerical pair is relabeled as the radial scattering solution.
Entries represent (g0*A+g1*B)*zeta_q**phase, with the common 1/(4*pi)
normalization retained separately. Actual unit-circle embedding is Lean's.
"""
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CERT = ROOT / 'certificates/greybody_return_v1.json'


def text(x):
    x = F(x)
    return f'{x.numerator}/{x.denominator}'


def source_enclosure(ell):
    mass, k_min = F(1), F(3, 2)
    q = F(ell*(ell+1), 2)/mass + F(1, 4)/mass
    ratio = q/k_min
    upper = 1 + ratio/(2*(1-ratio))
    return dict(ell=ell, potential_L1=text(q), frequency_lower=text(k_min),
                incident_norm_upper=text(upper), gamma_lower=text(1/upper**2),
                gamma_upper='1/1')


def stage(n):
    q = 2*n*n+1
    rho = F(1, 4)  # physical nu=2*pi*rho=pi/2
    k = int(rho*q/n)
    rho_j = F(k*n, q)
    codes = [n % q, (-n) % q]
    points = [(1, 0, 0), (-1, 0, 0)]
    rows = []
    for i in range(2):
        row = []
        for j in range(2):
            dot = sum(a*b for a, b in zip(points[i], points[j]))
            row.append(dict(gamma0='1/1', gamma1=text(3*dot),
                            phase=(-k*(codes[i]-codes[j])) % q))
        rows.append(row)
    probes = sorted({0, 1, q-1, q//2, q//2+1, n})
    compositions = [dict(a=a, b=b, sum_code=(a+b) % q,
                         lhs=(-k*((a+b) % q)) % q,
                         rhs=((-k*a) % q+(-k*b) % q) % q)
                    for a, b in itertools.product(probes, repeat=2)]
    return dict(N=n, period=q, mode=k, rho=text(rho), rho_j=text(rho_j),
                encoded_coordinates=codes, centered_coordinates=[n, -n],
                angular_points=points, source_current=[False, False],
                scaled_matrix=rows,
                scaled_trace=['2/1', '6/1'],
                scaled_determinant=['0/1', '12/1', '0/1'],
                scaled_swave_eigenvalues=['2*gamma0', '0'],
                physical_swave_offdiag_error_upper=text(F(1, 4*q)),
                offdiag_turns=text(F(-2*k*n, q)),
                limiting_offdiag_turns='-1/2',
                frequency_ratio_error=text(rho-rho_j),
                naive_fixed_frequency_period_turns=text(rho*q/n),
                actual_character_period_turns=k,
                boundary_compositions=compositions)


def produce():
    source = 'review/work/P8_GREYBODY/PhysicalSource.md'
    d = dict(schema='bh-greybody-symbolic-return-v1',
             physical_source=source,
             physical_source_sha256=hashlib.sha256((ROOT/source).read_bytes()).hexdigest(),
             domain='M=1,nu=pi/2 stationary massless scalar Schwarzschild; l<=1 preparation',
             coefficients='actual gamma0/gamma1 symbols, not fitted or numerically assigned amplitudes',
             entry_interpretation='(gamma0*A+gamma1*B)*exp(2*pi*i*phase/q)/(4*pi)',
             kernel_normalization='1/(4*pi)',
             source_enclosures=[source_enclosure(i) for i in [0, 1]],
             source_potential_control=dict(M='1/1', ell=0, r='4/1', actual='1/64',
                                           conflicting_minus='-1/64'),
             stages=[stage(n) for n in [4, 8, 16, 32]],
             scope=dict(canonical_BMS_anchor_instances=True,
                        arbitrary_net_or_quadrature_executed=False,
                        actual_radial_ODE_numerically_solved=False,
                        symbolic_all_coefficients=True,
                        old_model_runs=0,
                        continuum_unfiltered_spectrum_claimed=False))
    CERT.write_text(json.dumps(d, indent=2, sort_keys=True)+'\n')
    return CERT


if __name__ == '__main__':
    print(produce().relative_to(ROOT))
