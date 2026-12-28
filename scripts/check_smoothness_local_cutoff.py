#!/usr/bin/env python3
"""Exact small hat-space controls and source-bound cutoff arithmetic.

This does not enumerate the enormous physical mesh, solve a cavity PDE,
implement a sorter, or rerun the unchanged parent models.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'certificates/smoothness_local_cutoff_v1.json'
PARENT = ROOT / 'certificates/finite_parity_return_v1.json'
PARENT_SHA = 'dc0b8dc248f262e252608c784c7df10e63364d906a0f118a38b36e41ae0294d8'


def pairing(f, g):
    """Half integral f g' from actual linear endpoint values on every cell."""
    return sum(((f[j]+f[j+1])*(g[j+1]-g[j])/4
                for j in range(len(f)-1)), Q(0))


def hat_fixture(n):
    assert n % 2 == 1
    hats = [[Q(int(k == j)) for k in range(n+1)] for j in range(1, n)]
    m = (n-1)//2
    qs = [[2*x for x in hats[2*j]] for j in range(m)]
    ps = [[2*sum((hats[2*k+1][a] for k in range(j, m)), Q(0))
           for a in range(n+1)] for j in range(m)]
    for i in range(m):
        for j in range(m):
            assert pairing(qs[i], qs[j]) == pairing(ps[i], ps[j]) == 0
            assert pairing(qs[i], ps[j]) == int(i == j)
    # Independently reconstruct a nonconstant nodal interpolant using (3).
    f = [Q(0)] + [Q(j*j-3*j+1, n*n) for j in range(1, n)] + [Q(0)]
    for a in range(n+1):
        value = sum((f[2*j+1]*qs[j][a] + f[2*j+2]*
                    (ps[j][a]-(ps[j+1][a] if j+1 < m else 0))
                    for j in range(m)), Q(0))/2
        assert value == f[a]
    # Omitting the current's 1/2 symplectic normalization gives CCR 2i.
    assert 2*pairing(qs[0], ps[0]) != 1
    return {'cells': n, 'canonical_pairs_per_patch': m,
            'checked_QP_entries': m*m, 'checked_QQ_PP_entries': 2*m*m,
            'interpolation_nodes': n+1, 'wrong_normalization_rejected': True}


def main():
    assert hashlib.sha256(PARENT.read_bytes()).hexdigest() == PARENT_SHA
    parent = json.loads(PARENT.read_text())
    old = Q(parent['number_return']['actual_number_upper'])
    assert old == Q(78381, 32000000)
    # Three positive terms of log(2)=2 sum (1/3)^(2j+1)/(2j+1).
    log2_lower = 2*sum((Q(1, (2*j+1)*3**(2*j+1)) for j in range(3)), Q(0))
    assert log2_lower == Q(842, 1215) and 370*log2_lower > 256
    # exp(256)<2^370; an exact odd mesh dominates the authored ceiling mesh.
    n = 2**386+1
    assert n % 2 and n > 65536*2**370
    d2 = Q(1, 3000*2**48)
    d = Q(1, 10**8)
    assert d2 < d*d
    eta = 8*d+2*d*d
    assert eta < 1 and (d+2*eta)/(1-eta) < 18*d
    assert 72*d+324*d*d < 73*d
    updated = old+292*d
    assert updated == Q(1961861, 800000000) and updated < Q(1, 400)
    cap = 65536
    tail = Q(201, 200*cap)
    assert tail < Q(1, 255**2) and tail < Q(1, 64000)
    assert Q(1, 255)+Q(1, 64000) < Q(1, 250)
    bell = Q(64, 81)-Q(1, 20)
    assert bell == Q(1199, 1620)
    assert bell-Q(1, 250)-Q(9, 250)-Q(7, 10) == Q(1, 8100)
    fixtures = [hat_fixture(k) for k in (3, 5, 9, 17)]
    result = dict(schema='bh-smoothness-local-cutoff-v1',
        parent_certificate_sha256=PARENT_SHA,
        mesh=dict(exact_odd_cells=str(n), exact_cells_expression='2^386+1',
                  log2_lower=str(log2_lower), exp256_upper='2^370',
                  max_cell_over_inner_gap='1/65536',
                  source_error_square_upper=str(d2), source_error_upper=str(d)),
        corrected_modes=dict(canonical_rescaling='P_h=P_interpolated/sigma(Q_h,P_interpolated)',
                  all_entry_error_upper=str(73*d), actual_E0_upper=str(updated),
                  actual_E0_less_than='1/400', old_effect_identified_with_new=False),
        occupation=dict(actual_total_upper='201/200', levels_per_mode=cap,
                  joint_failure_probability_upper=str(tail),
                  full_reference_compression_error_upper='1/250',
                  occupation_qubits=32, extra_flags=2),
        completed_readout=dict(yes_lower_strict=str(bell),
                  all_failures_counted_no=True, remaining_error_allowance='9/250',
                  strict_margin_after_all_errors='1/8100'),
        hat_fixtures=fixtures, old_model_runs=0,
        scope='Source-bound arithmetic and finite small hat-space controls; '
              'no huge-mesh enumeration, old/new effect equality, physical sorter, '
              'finite mirror or readout implementation, gate/energy/time bill, '
              'native source/clock match or milestone acceptance.')
    encoded = json.dumps(result, indent=2, sort_keys=True)+'\n'
    OUT.write_text(encoded)
    print(json.dumps(dict(passed=True, small_hat_fixtures=len(fixtures),
        canonical_QP_entries=sum(x['checked_QP_entries'] for x in fixtures),
        wrong_normalizations_rejected=len(fixtures),
        certificate_sha256=hashlib.sha256(encoded.encode()).hexdigest(), old_model_runs=0), sort_keys=True))


if __name__ == '__main__':
    main()
