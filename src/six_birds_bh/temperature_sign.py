"""Directed rational controls of the actual shell entropy/energy quotients."""
from fractions import Fraction as F
from math import isqrt


BITS = 80


def rat(x):
    x = F(x)
    return [x.numerator, x.denominator]


def pack(interval):
    return [rat(x) for x in interval]


def root(x):
    x = F(x)
    assert x >= 0
    base = 1 << BITS
    low = isqrt((x.numerator*base*base)//x.denominator)
    return F(low, base), F(low+1, base)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[1], a[1]-b[0]


def mul(a, b):
    candidates = [x*y for x in a for y in b]
    return min(candidates), max(candidates)


def div(a, b):
    assert b[0] > 0
    return mul(a, (1/b[1], 1/b[0]))


def const(x):
    return F(x), F(x)


def direction(previous, current):
    if previous[1] < current[0]:
        return "increasing"
    if current[1] < previous[0]:
        return "decreasing"
    raise AssertionError("unresolved interval order")


def source_row(n, scale, charge):
    r2 = scale*scale*n
    coefficient = scale/2+charge*charge/(2*scale*n)
    radius = root(r2)
    mass = root(coefficient*coefficient*n)
    return {"quanta": n, "interior_dimension": 2**n, "entropy_log2": n,
            "radius_squared": rat(r2), "radius": pack(radius), "mass": pack(mass),
            "mass_coefficient_sqrt_n": rat(coefficient), "charge": rat(charge),
            "strict_outer": charge*charge < r2}, radius, mass


def build():
    families = []
    parameters = [("neutral", F(1), F(0), 6),
                  ("neutral_changed_area", F(3, 2), F(0), 6),
                  ("charged_far", F(1), F(1, 2), 6),
                  ("charged_near", F(1), F(9, 10), 6),
                  ("charged_spacing_control", F(1), F(7, 10), 3)]
    for name, scale, charge, length in parameters:
        rows, radii, masses = [], [], []
        for n in range(1, length+1):
            row, r, m = source_row(n, scale, charge)
            rows.append(row); radii.append(r); masses.append(m)
        betas, errors, comparisons = [], [], []
        for i in range(length-1):
            dm = sub(masses[i+1], masses[i])
            beta = div(const(rows[i+1]["entropy_log2"]-rows[i]["entropy_log2"]), dm)
            betas.append(beta)
            if charge == 0:
                continuum_beta = mul(const(8/(scale*scale)), masses[i])
                error = sub(div(beta, continuum_beta), const(1))
                errors.append({"lower_quanta": i+1, "relative_error": pack(error),
                               "upper_bill": rat(F(1, 4*(i+1)))})
        for i in range(length-2):
            numerator = mul(mul(radii[i], radii[i+1]), radii[i+2])
            denominator = add(add(radii[i], radii[i+1]), radii[i+2])
            threshold = div(numerator, denominator)
            r02 = scale*scale*(i+1)
            error = div(sub(threshold, const(r02/3)), const(r02))
            comparisons.append({"lower_quanta": i+1, "threshold": pack(threshold),
                "direction": direction(betas[i], betas[i+1]),
                "threshold_error_over_radius_squared": pack(error),
                "threshold_error_over_continuum_threshold": pack(mul(const(3), error)),
                "continuum_lower_slope_numerator": rat(r02-3*charge*charge)})
        families.append({"name": name, "radius_unit": rat(scale), "charge": rat(charge),
            "rows": rows, "betas_div_log2": [pack(b) for b in betas],
            "neutral_relative_errors": errors, "comparisons": comparisons})
    cavities = []
    for name, wall, ns in [("small", F(10), [1, 2, 3]), ("stable", F(5, 2), [3, 4, 5])]:
        rows, energies = [], []
        for n in ns:
            row, _, mass = source_row(n, F(1), F(0))
            lapse = sub(const(1), div(mul(const(2), mass), const(wall)))
            redshift = root(lapse[0])[0], root(lapse[1])[1]
            energy = mul(const(wall), sub(const(1), redshift))
            row.update({"lapse": pack(lapse), "redshift": pack(redshift), "wall_energy": pack(energy),
                        "wall_beta_div_log2": pack(mul(mul(const(8), mass), redshift))})
            rows.append(row); energies.append(energy)
        betas = [div(const(1), sub(energies[i+1], energies[i])) for i in range(2)]
        cavities.append({"branch": name, "wall_radius": rat(wall), "rows": rows,
            "finite_betas_div_log2": [pack(b) for b in betas],
            "finite_direction": direction(*betas)})
    return {"schema": "actual-shell-temperature-sign-v1", "root_enclosure_bits": BITS,
        "units": {"entropy": "nats", "beta_report": "divided by positive ln(2)",
                  "area_quantum": "4*pi*radius_unit^2", "absolute_coefficient_fitted": False},
        "parent_certificate": "certificates/independent_shells_v1.json",
        "families": families, "cavities": cavities,
        "controls": {"outer_charged_decreasing": "charged_near at lower quanta1",
            "finite_continuum_opposite_sign": "charged_spacing_control at lower quanta1",
            "proper_wall_energy_changes_sign": True, "neutral_error_is_nonzero": True}}

