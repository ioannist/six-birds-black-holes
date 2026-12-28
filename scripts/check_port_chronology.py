#!/usr/bin/env python3
"""Exact local-order return for repeated fine calls and intervening native gates.

The physical route contracts the actual private Bell-bank amplitudes, after
each site's recorded local projectors.  The comparison route composes the
completed four-bit fine instruments.  Only these new chronology hinges are
checked; accepted field and single-call circuit checks are not rerun.
"""
import argparse
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/port_chronology_v1.json"
BITS = tuple(product(range(2), repeat=4))
I2 = s.eye(2)
X = s.Matrix([[0, 1], [1, 0]])
Z = s.diag(1, -1)
NATIVE_A = s.diag(1, s.I)
NATIVE_B = X


def clean(M):
    return M.applyfunc(s.expand)


def digest(M):
    return hashlib.sha256(str(clean(M).tolist()).encode()).hexdigest()


@lru_cache(None)
def local(z, x, u, v):
    # ZZ ancilla starts in u and is read as z; XX ancilla in v/read x.
    # This is H P_(x xor v) H P_(z xor u), including BOTH local H gates.
    return (I2 + (-1) ** (x ^ v) * X) * (I2 + (-1) ** (z ^ u) * Z) / 4


def pair(a, b):
    return s.kronecker_product(a, b)


@lru_cache(None)
def completed(bits):
    za, zb, xa, xb = bits
    zz = pair(Z, Z)
    xx = pair(X, X)
    return (s.eye(4) + (-1) ** (za ^ zb) * zz) * (
        s.eye(4) + (-1) ** (xa ^ xb) * xx
    ) / 8


def physical_two(first, second):
    za, zb, xa, xb = first
    wa, wb, ya, yb = second
    out = s.zeros(4)
    # Four genuinely private Bell pairs: two per complete invocation.
    # All B factors may finish before all A factors; each local order stays.
    for u, v, p, q in product(range(2), repeat=4):
        left = local(wa, ya, p, q) * NATIVE_A * local(za, xa, u, v)
        right = local(wb, yb, p, q) * NATIVE_B * local(zb, xb, u, v)
        out += s.kronecker_product(left, right) / 4
    return clean(out)


def check():
    native = pair(NATIVE_A, NATIVE_B)
    rows = []
    source = s.zeros(4)
    source[0, 0], source[0, 3] = s.Rational(8, 9), s.Rational(8, 27)
    source[3, 0], source[3, 3] = s.Rational(8, 27), s.Rational(8, 81)
    source[1, 1] = s.Rational(1, 81)  # genuine failure branch, not normalized away
    total = s.zeros(4)
    mass = s.Integer(0)
    within_site_counterexample = False
    reused_bank_counterexample = False
    reference_offdiagonal_returns = 0
    for first, second in product(BITS, repeat=2):
        actual = physical_two(first, second)
        expected = clean(completed(second) * native * completed(first))
        assert actual == expected, (first, second)
        # Operator equality gives every input/reference matrix block, including
        # off-diagonal original Ref/E_F blocks; explicitly check a non-real one.
        unit = s.zeros(4)
        unit[0, 3] = s.I
        assert clean(actual * unit * actual.H) == clean(expected * unit * expected.H)
        reference_offdiagonal_returns += 1
        total += expected.H * expected
        p = s.expand(s.trace(actual * source * actual.H))
        assert p.is_Rational and p >= 0
        mass += p
        rows.append(dict(first=list(first), second=list(second),
                         operator_sha256=digest(actual), probability=str(p)))

        # Commuting across sites does NOT authorize changing the local B order.
        wrong = clean(pair(I2, NATIVE_B) * completed(second) *
                      pair(NATIVE_A, I2) * completed(first))
        within_site_counterexample |= actual != wrong
        # A read bank is now a local product of its recorded bits.  Reusing it
        # without new Bell preparation gives this actual different second map.
        za, zb, xa, xb = first
        wa, wb, ya, yb = second
        used = pair(local(wa, ya, za, xa), local(wb, yb, zb, xb))
        reused = clean(used * native * completed(first))
        reused_bank_counterexample |= actual != reused
    assert clean(total) == s.eye(4)
    assert mass == 1
    assert within_site_counterexample and reused_bank_counterexample

    # A literal non-Clifford B gate after a completed fine call obeys the same
    # local-order contraction; no restriction to stabilizer input states.
    t_gate = s.diag(1, (1 + s.I) / s.sqrt(2))
    for bits in BITS:
        za, zb, xa, xb = bits
        physical = s.zeros(4)
        for u, v in product(range(2), repeat=2):
            physical += s.kronecker_product(local(za, xa, u, v),
                                           t_gate * local(zb, xb, u, v)) / 2
        assert clean(physical - pair(I2, t_gate) * completed(bits)) == s.zeros(4)

    # The new late collector is reached after all F/D code captures finish.
    # These rational controls check the declared concrete route, not a PDE or
    # a proof of the supplied conformal geometry/controller error estimates.
    radius = s.Integer(64)
    beta_min, beta_max = s.Integer(-7), s.Integer(-5)
    hit_min, hit_max = 4 * radius + 2 * beta_min, 4 * radius + 2 * beta_max
    rho = s.Rational(1, 1000)
    capture_end = 2 * radius + s.Rational(51, 10) + 16 + 3 * rho
    assert capture_end < 150 < hit_min < hit_max < 247
    assert hit_min - 2 * radius > s.Rational(51, 10) + 16
    assert s.Rational(221, 100000) + s.Rational(1, 2**20) < s.Rational(222, 100000)
    assert s.Rational(222, 100000) + s.Rational(1, 4000) < s.Rational(1, 400)
    return dict(
        schema="bh-port-chronology-v1", milestone="P9.SMOOTHNESS",
        milestone_accepted=False, original_milestones_complete=77,
        exact_coverage=dict(two_call_visible_histories=len(rows),
                            operator_returns=len(rows),
                            complex_reference_block_returns=reference_offdiagonal_returns,
                            native_T_after_fine_returns=len(BITS),
                            complete_probability_mass=str(mass),
                            early_late_event_order=True),
        controls=dict(changed_within_site_order_rejected=within_site_counterexample,
                      spent_bank_reuse_rejected=reused_bank_counterexample),
        rows=rows,
        scope="Exact finite private-bank/local-order two-call model and declared "
              "collector clock arithmetic. Not an all-word interpreter proof, "
              "field PDE, calibration, material stress or coupled evaporation solution.",
        old_model_runs=0,
        source_hashes={"scripts/check_port_chronology.py":
                       hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = check()
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write:
        CERT.write_text(encoded)
    else:
        assert CERT.read_text() == encoded, "current chronology certificate differs"
    print(json.dumps({k: report[k] for k in ["exact_coverage", "controls", "scope"]}, sort_keys=True))


if __name__ == "__main__":
    main()
