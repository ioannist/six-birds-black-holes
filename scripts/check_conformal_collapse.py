#!/usr/bin/env python3
"""Verify the ray-map returns of the fixed-mass chiral vacuum model."""

import json

import sympy as sp


def point_split_vacuum_flux(mass, charge, x, retarded, incoming, redshift):
    """Derive the local flux from the positive-frequency vacuum current."""
    frequency, cutoff = sp.symbols("omega epsilon", positive=True)
    separation = sp.Symbol("Delta", real=True)
    decay = cutoff + sp.I * separation
    mode = frequency * sp.exp(-decay * frequency)
    primitive = -(frequency / decay + decay**-2) * sp.exp(-decay * frequency)
    assert sp.simplify(sp.diff(primitive, frequency) - mode) == 0
    assert sp.limit(frequency * sp.exp(-cutoff * frequency), frequency, sp.oo) == 0
    assert sp.limit(sp.exp(-cutoff * frequency), frequency, sp.oo) == 0
    vacuum_kernel = -primitive.subs(frequency, 0) * charge / (4 * sp.pi)
    assert sp.simplify(vacuum_kernel.subs(cutoff, 0) + charge / (4 * sp.pi * separation**2)) == 0

    # Split the two rays in the actual positive radial chart. The
    # analytic divided difference of u has a nonzero constant term.
    # Cancel both singular coefficients before taking the diagonal.
    split = sp.Symbol("h", real=True)
    clock_difference = sum(
        sp.diff(retarded, x, order + 1) * split**order / sp.factorial(order + 1)
        for order in range(3)
    )
    assert sp.diff(incoming, x, 2) == 0
    transported = redshift * redshift.subs(x, x + split) / sp.diff(incoming, x)**2
    reference = clock_difference**-2
    scaled_difference = sp.series(transported - reference, split, 0, 3).removeO().expand()
    assert sp.simplify(scaled_difference.coeff(split, 0)) == 0
    assert sp.simplify(scaled_difference.coeff(split, 1)) == 0
    regular_diagonal = sp.factor(scaled_difference.coeff(split, 2))
    flux = sp.factor(-charge * regular_diagonal / (4 * sp.pi))
    assert sp.simplify(flux - charge * (1 + 4*x) / (768 * sp.pi * mass**2 * (1+x)**4)) == 0
    return flux


def chiral_replica_coefficient(charge):
    """Derive the interval exponent of the chiral twist correlation."""
    z, left, right = sp.symbols("z a b")
    order = sp.Symbol("n", positive=True)
    cross_ratio = (z - left) / (z - right)
    # Logarithmic derivative of the derivative of the n-sheet
    # uniformizing map, avoiding any choice of complex power branch.
    log_derivative = (
        (1 / order - 1) * sp.diff(cross_ratio, z) / cross_ratio
        + sp.diff(cross_ratio, z, 2) / sp.diff(cross_ratio, z)
    )
    schwarzian = sp.factor(sp.diff(log_derivative, z) - log_derivative**2 / 2)
    copied_stress = sp.factor(order * charge * schwarzian / 12)
    twist_weight = sp.factor(sp.cancel((z - left)**2 * copied_stress).subs(z, left))
    assert sp.simplify(twist_weight - charge * (order - 1/order) / 24) == 0
    ward_shape = ((right - left) / ((z - left)*(z - right)))**2
    assert sp.simplify(copied_stress - twist_weight * ward_shape) == 0

    image_length, vacuum_length, left_jacobian, right_jacobian = sp.symbols(
        "p_interval u_interval dp_left dp_right", positive=True
    )
    # The two chiral primary factors and the two-point power use the
    # same endpoint gaps in the vacuum and the propagated current.
    log_ratio = twist_weight * (
        sp.log(left_jacobian) + sp.log(right_jacobian)
        - 2*sp.log(image_length) + 2*sp.log(vacuum_length)
    )
    entropy = -sp.diff(log_ratio, order).subs(order, 1)
    geometric_log = sp.log(
        image_length**2 / (vacuum_length**2 * left_jacobian * right_jacobian)
    )
    coefficient = sp.simplify(sp.diff(twist_weight, order).subs(order, 1))
    assert sp.expand_log(entropy - coefficient * geometric_log, force=True).expand() == 0
    assert coefficient == charge / 12
    return coefficient


def main():
    if not __debug__:
        raise RuntimeError("exact collapse verification requires Python assertions")

    mass, charge, x, early_x = sp.symbols("M c x x_0", positive=True)
    horizon = sp.symbols("p_H", real=True)
    retarded = horizon - 4*mass*(x + sp.log(x))
    incoming = horizon - 4*mass*x
    clock_derivative = sp.diff(retarded, x)
    shell_time = horizon + 4*mass
    crossing_radius = 2*mass*(1+x)
    tortoise = crossing_radius + 2*mass*sp.log(crossing_radius/(2*mass) - 1)
    assert sp.simplify(shell_time - 2*tortoise - retarded) == 0
    assert sp.simplify(shell_time - 2*crossing_radius - incoming) == 0

    def retarded_derivative(value):
        return sp.factor(sp.diff(value, x)/clock_derivative)

    # This smooth monotone chart is onto the whole retarded line. Its
    # incoming range on x>0 is exactly the half-line below p_H.
    assert clock_derivative.is_negative
    assert sp.limit(retarded, x, 0, dir="+") == sp.oo
    assert sp.limit(retarded, x, sp.oo) == -sp.oo
    assert sp.diff(incoming, x).is_negative
    assert sp.limit(incoming, x, 0, dir="+") == horizon
    assert sp.limit(incoming, x, sp.oo) == -sp.oo

    first = retarded_derivative(incoming)
    second = retarded_derivative(first)
    third = retarded_derivative(second)
    assert first == x/(1+x)
    assert sp.simplify(second + x/(4*mass*(1+x)**3)) == 0
    assert sp.simplify(third - x*(1-2*x)/(16*mass**2*(1+x)**5)) == 0

    # Use the continuum replica identification with the normalized chiral
    # twist correlation. Keep both endpoint Jacobians in the subtraction
    # until sending the early endpoint to the past.
    chiral_coefficient = chiral_replica_coefficient(charge)
    endpoint_ratio = (incoming-incoming.subs(x, early_x))/(retarded-retarded.subs(x, early_x))
    assert sp.limit(endpoint_ratio, early_x, sp.oo) == 1
    assert sp.limit(first.subs(x, early_x), early_x, sp.oo) == 1
    entropy = -chiral_coefficient*sp.log(first)
    entropy_rate = retarded_derivative(entropy)
    assert entropy_rate.is_positive
    assert sp.simplify(entropy_rate - charge/(48*mass*(1+x)**2)) == 0
    assert sp.limit(entropy, x, sp.oo) == 0
    assert sp.limit(entropy, x, 0, dir="+") == sp.oo

    # The two subtracted current kernels give the outgoing flux. Compare
    # it to the independent Schwarzian expression, then integrate.
    schwarzian = sp.factor(third/first - sp.Rational(3, 2)*(second/first)**2)
    flux = point_split_vacuum_flux(mass, charge, x, retarded, incoming, first)
    assert sp.simplify(flux + charge*schwarzian/(24*sp.pi)) == 0
    assert flux.is_positive
    assert sp.simplify(flux - charge*(1+4*x)/(768*sp.pi*mass**2*(1+x)**4)) == 0
    energy = charge/(192*sp.pi*mass) * (
        sp.log((1+x)/x) - 1/(1+x) + sp.Rational(3, 2)/(1+x)**2
    )
    assert sp.simplify(retarded_derivative(energy) - flux) == 0
    assert sp.limit(energy, x, sp.oo) == 0
    assert sp.limit(energy, x, 0, dir="+") == sp.oo

    # A test supported in [p_H+1,p_H+2] has zero symplectic pairing with
    # every outgoing pullback, whose support is below p_H. Exhibit two
    # tests within the missed region with nonzero pairing. The polynomial
    # and its first two derivatives extend continuously by zero. Smooth
    # approximations supported in the same open half-line preserve a
    # nonzero pairing by continuity in H^1.
    t = sp.symbols("t", real=True)
    shape = t**3*(1-t)**3
    for order in range(3):
        derivative = sp.diff(shape, t, order)
        assert derivative.subs(t, 0) == derivative.subs(t, 1) == 0
    pair = sp.integrate(shape*sp.diff(shape, t, 2), (t, 0, 1))
    assert pair == -sp.integrate(sp.diff(shape, t)**2, (t, 0, 1)) < 0
    # Rescale one test to obtain a nontrivial Weyl conjugation phase inside
    # the missed region. The same unitary has trivial conjugation on the
    # whole outgoing algebra, since every outgoing pairing is zero.
    assert sp.exp(sp.I * pair * (sp.pi/pair)) == -1

    print(json.dumps(dict(
        status="PASS", incoming_ray_range="(-infinity, p_H)",
        entropy_rate=str(entropy_rate), entropy_late_limit="infinity",
        outgoing_flux=str(flux), cumulative_energy_late_limit="infinity",
        missed_test_support="[p_H+1, p_H+2]", nonzero_symplectic_pairing=str(pair),
        flux_source="positive-frequency vacuum current with outgoing-vacuum point subtraction",
        entropy_replica_coefficient=str(chiral_coefficient),
        field_laws=["regulated vacuum replica identification", "chiral Weyl relations"],
    ), sort_keys=True))


if __name__ == "__main__":
    main()
