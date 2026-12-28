"""Literal proposal nearest-grid entropy readout, with upward midpoint ties.

Input is exact purity p in Q(sqrt(2),i), certified real with 2^-N <= p <= 1.
For precision j>=1 the index counts k=0..N*j-1 for which
p^(2*j) <= 2^(-(2*k+1)). This implements nearest-up quantization of
-log2(p) without evaluating logarithms, floats, or approximate bin margins.

Scalar multiplication reuses the existing P51 Fraction-tuple engine. The only
new scalar operation is real order on a+b*sqrt(2), decided by rational signs
and exact squared comparisons. No old model/control entry point is called.
"""
from fractions import Fraction
from functools import lru_cache
from importlib import util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FRACTION_ENGINE_SOURCE = ROOT / "scripts" / "check_status_core.py"


@lru_cache(maxsize=1)
def _engine():
    spec = util.spec_from_file_location("_native_grid_p51_fraction_arithmetic", FRACTION_ENGINE_SOURCE)
    if spec is None or spec.loader is None:
        raise ImportError("existing P51 exact Fraction arithmetic is unavailable")
    module = util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _rational(value) -> Fraction:
    if type(value) not in (int, str, Fraction):
        raise ValueError("exact rational coefficients required; floats and booleans are invalid")
    return Fraction(value)


def exact_real(value) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Canonical P51 coefficient slots; accept rationals, real pairs, or four slots."""
    if type(value) in (int, str, Fraction):
        return (_rational(value), Fraction(0), Fraction(0), Fraction(0))
    if type(value) not in (tuple, list) or len(value) not in (2, 4):
        raise ValueError("purity must be an exact rational or Q(sqrt(2),i) coefficient tuple")
    slots = tuple(_rational(x) for x in value)
    if len(slots) == 2:
        slots += (Fraction(0), Fraction(0))
    if slots[2:] != (Fraction(0), Fraction(0)):
        raise ValueError("physical purity must be exactly real")
    return slots


def _sign_rational(value: Fraction) -> int:
    return int(value > 0) - int(value < 0)


def real_sign(value) -> int:
    """Exact sign of a+b*sqrt(2), including opposite-sign cancellation cases."""
    a, b, _, _ = exact_real(value)
    if b == 0:
        return _sign_rational(a)
    if a == 0:
        return _sign_rational(b)
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    if a > 0:  # a - |b|*sqrt(2); both compared quantities are positive.
        return _sign_rational(a*a - 2*b*b)
    return _sign_rational(2*b*b - a*a)


def compare_real(left, right) -> int:
    return real_sign(_engine().sub(exact_real(left), exact_real(right)))


def exact_power(value, exponent: int):
    """Nonnegative integer powers in the reused exact cyclotomic field."""
    if type(exponent) is not int or exponent < 0:
        raise ValueError("power exponent must be a natural number")
    base, result = exact_real(value), _engine().O
    while exponent:
        if exponent & 1:
            result = _engine().mul(result, base)
        base = _engine().mul(base, base)
        exponent //= 2
    return result


def dyadic(exponent: int) -> Fraction:
    """Exact rational 2^exponent, allowing negative integral exponents."""
    if type(exponent) is not int:
        raise ValueError("dyadic exponent must be integral")
    return Fraction(1 << exponent) if exponent >= 0 else Fraction(1, 1 << -exponent)


def validate_purity(purity, n: int):
    """Certify 0<p<=1 and raw entropy <=N by the algebraic bound p>=2^-N."""
    if type(n) is not int or n < 0:
        raise ValueError("entropy bound N must be a natural number")
    p = exact_real(purity)
    if real_sign(p) <= 0 or compare_real(p, 1) > 0:
        raise ValueError("physical purity must satisfy 0<p<=1 exactly")
    if compare_real(p, dyadic(-n)) < 0:
        raise ValueError("purity does not certify the declared raw-entropy bound N")
    return p


def _precision(j: int) -> int:
    if type(j) is not int or j < 1:
        raise ValueError("precision j must be a positive integer")
    return j


def nearest_grid_index(purity, n: int, j: int) -> int:
    """Proposal nearest-up index in the original finite alphabet 0..N*j."""
    p, j = validate_purity(purity, n), _precision(j)
    power = exact_power(p, 2*j)
    return sum(compare_real(power, dyadic(-(2*k+1))) <= 0 for k in range(n*j))


def nearest_grid_value(purity, n: int, j: int) -> Fraction:
    """Exact scalar index/j; no entropy logarithm is numerically evaluated."""
    return Fraction(nearest_grid_index(purity, n, j), j)


def verify_half_open_bin(purity, n: int, j: int, index: int) -> bool:
    """Verify (index-1/2) <= j*(-log2 p) < (index+1/2) algebraically.

    The left midpoint belongs to this bin, while the right midpoint belongs
    to the next bin. The physical endpoint bounds are certified separately,
    and no clipping or per-instance boundary-margin assumption is introduced.
    """
    p, j = validate_purity(purity, n), _precision(j)
    if type(index) is not int or not 0 <= index <= n*j:
        return False
    power = exact_power(p, 2*j)
    lower_closed = compare_real(power, dyadic(-(2*index-1))) <= 0
    upper_open = compare_real(power, dyadic(-(2*index+1))) > 0
    return lower_closed and upper_open
