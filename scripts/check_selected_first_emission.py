#!/usr/bin/env python3
"""Exact scalar return for Appendix D.7(i), following SelectedFirstEmission.lean.

HaarSmallBall proves the ball mass. The native selector, original preparations,
excited-wire trace bound, conditioning and support criterion for KL are proved
in Lean. Here we recheck the full arithmetic after those inferences, including
the arbitrary coherence of the measured qubit and the boundary of the bin.
"""
import json
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from six_birds_bh import native_grid


def check_first_emission():
    # Dimension N = 32 + k. The denominator 16*N is strictly positive.
    k = sp.Symbol("k", nonnegative=True)
    dimension = 32 + k
    radius = sp.Rational(1, 256)
    error = sp.Rational(3, 512)
    slack = error - radius - 1 / (16 * dimension)
    assert sp.cancel(512 * dimension * slack - k) == 0
    assert (1 + 1024 * sp.sqrt(dimension)).is_positive
    assert (2 * dimension**2).is_positive

    # For any complement (including a Bell reference), the excited-wire
    # projector annihilates the input. Its mass p is in [0,error²].
    excited_max = error**2
    blank_min = sp.Rational(509, 512)
    assert 1 - excited_max >= blank_min
    u, v, p = sp.symbols("u v p", real=True)
    rho = sp.Matrix([[1 - p, u + sp.I * v], [u - sp.I * v, p]])
    purity = sp.expand(sp.trace(rho * rho))
    assert rho.H == rho and rho.trace() == 1
    assert sp.expand(purity - (1 - p)**2) == p**2 + 2*u**2 + 2*v**2
    # Certify the lower bound on the whole interval via an exact SOS
    # decomposition with the nonnegative factor (excited_max - p).
    surplus = ((excited_max - p) * (2 - excited_max - p)
               + p**2 + 2*u**2 + 2*v**2)
    assert 2 - 2*excited_max > 0
    assert sp.expand(purity - (1 - excited_max)**2 - surplus) == 0
    assert blank_min**2 > sp.Rational(3, 4)
    assert 2 * sp.Rational(3, 4)**2 > 1
    # The original grid counts p_purity² <= 1/2 for this single bit.
    assert native_grid.nearest_grid_index("3/4", 1, 1) == 0
    assert native_grid.nearest_grid_index(1, 1, 1) == 0
    assert native_grid.nearest_grid_index((0, "1/2"), 1, 1) == 1

    # At clock zero a selected near-identity word works for every label.
    # q is the positive Haar lower bound and extra is any remaining zero mass.
    q = sp.Symbol("q", positive=True)
    extra = sp.Symbol("extra", nonnegative=True)
    row = (q + extra, 1 - q - extra)
    island = (0, 1)
    tv = sum(abs(a - b) for a, b in zip(row, island)) / 2
    assert sp.simplify(tv - q) == extra
    missing_support = [i for i, b in enumerate(island) if not b and row[i].is_positive]
    assert missing_support == [0]
    return {"selected_error": str(error), "excitation_cap": str(excited_max),
            "blank_floor": str(blank_min), "index": 0, "island_index": 1,
            "TV_minus_ball_floor": str(tv - q), "KL_support_failure": missing_support}


if __name__ == "__main__":
    print(json.dumps(check_first_emission(), sort_keys=True))
