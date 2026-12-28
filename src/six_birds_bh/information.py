"""Exact finite-law loss audits with rational probabilities and formal real logs.

Finite answers are rational linear combinations of log(prime), obtained by
integer factorization. Infinity is a separate value. No floating tolerance is
used to identify zero loss or verify the decomposition.
"""

from dataclasses import dataclass
from fractions import Fraction


def factor_integer(n):
    if n < 1:
        raise ValueError('positive integer required')
    result, p = {}, 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0)+1
            n //= p
        p += 1
    if n > 1: result[n] = result.get(n, 0)+1
    return result


@dataclass(frozen=True)
class LogValue:
    terms: tuple[tuple[int, Fraction], ...] = ()
    infinite: bool = False

    @classmethod
    def log(cls, value):
        value = Fraction(value)
        if value <= 0: raise ValueError('positive logarithm argument required')
        exponents = factor_integer(value.numerator)
        for p, v in factor_integer(value.denominator).items():
            exponents[p] = exponents.get(p, 0)-v
        return cls(tuple((p, Fraction(v)) for p,v in sorted(exponents.items()) if v))

    def __add__(self, other):
        if self.infinite or other.infinite: return LogValue(infinite=True)
        terms = dict(self.terms)
        for p, v in other.terms: terms[p] = terms.get(p, Fraction(0))+v
        return LogValue(tuple((p,v) for p,v in sorted(terms.items()) if v))

    def scale(self, weight):
        weight = Fraction(weight)
        if weight < 0 and self.infinite: raise ValueError('negative scaling of infinity')
        if not weight: return LogValue()
        if self.infinite: return self
        return LogValue(tuple((p,v*weight) for p,v in self.terms))

    def json(self):
        if self.infinite: return {'infinite': True}
        return {'infinite': False, 'log_prime_coefficients': {str(p):str(v) for p,v in self.terms}}


def law(values):
    values = tuple(Fraction(v) for v in values)
    if not values or min(values) < 0 or sum(values) != 1:
        raise ValueError('not a normalized nonnegative finite law')
    return values


def point(size, target):
    if not 0 <= target < size: raise ValueError('point outside alphabet')
    return law(int(i == target) for i in range(size))


def kl(p, q):
    p, q = law(p), law(q)
    if len(p) != len(q): raise ValueError('different alphabets')
    total = LogValue()
    for a,b in zip(p,q,strict=True):
        if not a: continue
        if not b: return LogValue(infinite=True)
        total += LogValue.log(a/b).scale(a)
    return total


def conditional_rows(weights, observations, micro_rows, row_count):
    weights = law(weights)
    micro_rows = tuple(law(p) for p in micro_rows)
    if len(weights) != len(observations) or len(weights) != len(micro_rows):
        raise ValueError('source lengths')
    width = len(micro_rows[0])
    if any(len(p) != width for p in micro_rows): raise ValueError('future alphabets')
    if any(type(y) is not int or not 0 <= y < row_count for y in observations):
        raise ValueError('observation outside current alphabet')
    marginal = tuple(sum(w for w,y in zip(weights,observations,strict=True) if y == row)
                     for row in range(row_count))
    rows = []
    for row,total in enumerate(marginal):
        if total:
            rows.append(law(sum(w*p[z] for w,y,p in zip(weights,observations,micro_rows,strict=True)
                                if y == row)/total for z in range(width)))
        else:
            rows.append(point(width,0))
    return marginal, tuple(rows)


def audit(weights, observations, micro_rows, kernel):
    weights = law(weights)
    micro_rows = tuple(law(p) for p in micro_rows)
    kernel = tuple(law(p) for p in kernel)
    marginal, conditional = conditional_rows(weights, observations, micro_rows, len(kernel))
    if any(len(p) != len(micro_rows[0]) for p in kernel): raise ValueError('kernel future alphabet')
    loss, intrinsic, mis = LogValue(), LogValue(), LogValue()
    for w,y,p in zip(weights,observations,micro_rows,strict=True):
        if w:
            loss += kl(p,kernel[y]).scale(w)
            intrinsic += kl(p,conditional[y]).scale(w)
    for w,c,k in zip(marginal,conditional,kernel,strict=True):
        if w: mis += kl(c,k).scale(w)
    if loss != intrinsic+mis: raise AssertionError('exact KL decomposition failed')
    return dict(weights=[str(w) for w in weights], observations=list(observations),
                micro_rows=[[str(v) for v in p] for p in micro_rows],
                kernel=[[str(v) for v in p] for p in kernel],
                marginal=[str(w) for w in marginal],
                conditional_rows=[[str(v) for v in p] for p in conditional],
                predictive_loss=loss.json(), intrinsic_deficit=intrinsic.json(), misspecification=mis.json())
