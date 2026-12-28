#!/usr/bin/env python3
"""Exact Schwarzschild scalar separation and prepared-band readout."""

import json

import sympy as sp


def require_zero(expression, description):
    if sp.simplify(sp.expand(expression)) != 0:
        raise ValueError(f"{description} failed")


def verify_scalar_separation():
    mass, radius = sp.symbols("M r", positive=True)
    time, tortoise, theta, phi = sp.symbols("t x theta phi", real=True)
    angular_eigenvalue = sp.symbols("lambda", nonnegative=True)
    sin_theta = sp.sin(theta)
    lapse = 1 - 2 * mass / radius
    coordinate = radius + 2 * mass * sp.log(radius / (2 * mass) - 1)
    require_zero(lapse * sp.diff(coordinate, radius) - 1, "tortoise derivative")

    # Ingoing Eddington–Finkelstein chart on r > 2M, 0 < theta < pi.
    metric = sp.Matrix([
        [-lapse, 1, 0, 0],
        [1, 0, 0, 0],
        [0, 0, radius**2, 0],
        [0, 0, 0, radius**2 * sin_theta**2],
    ])
    density = radius**2 * sin_theta
    require_zero(metric.det() + density**2, "metric volume density")
    inverse = metric.inv()

    # t = v - x(r). On r,t,x expressions these are the coordinate
    # derivatives at fixed (r, theta, phi) and fixed (v, theta, phi).
    def radial_derivative(expression):
        return (sp.diff(expression, radius)
                + (sp.diff(expression, tortoise) - sp.diff(expression, time)) / lapse)

    derivatives = (
        lambda value: sp.diff(value, time),
        radial_derivative,
        lambda value: sp.diff(value, theta),
        lambda value: sp.diff(value, phi),
    )
    wave = sp.Function("psi")(time, tortoise)
    harmonic = sp.Function("Y")(theta, phi)
    scalar = wave * harmonic / radius
    gradient = sp.Matrix([derive(scalar) for derive in derivatives])
    raised_density = density * inverse * gradient
    divergence = sum(derive(raised_density[index])
                     for index, derive in enumerate(derivatives)) / density
    sphere_laplacian = angular_laplacian(harmonic, theta, phi)
    potential = lapse * (angular_eigenvalue / radius**2 + 2 * mass / radius**3)
    radial_equation = sp.diff(wave, tortoise, 2) - sp.diff(wave, time, 2) - potential * wave
    angular_residual = sphere_laplacian + angular_eigenvalue * harmonic
    # An identity for arbitrary psi and Y, including their derivatives.
    require_zero(
        divergence - harmonic * radial_equation / (radius * lapse)
        - wave * angular_residual / radius**3,
        "Schwarzschild wave separation",
    )
    frequency = sp.symbols("k", positive=True)
    radial_mode = sp.Function("f")(tortoise)
    time_factor = sp.exp(-sp.I * frequency * time)
    mode = radial_mode * time_factor
    require_zero(
        sp.diff(mode, tortoise, 2) - sp.diff(mode, time, 2) - potential * mode
        - time_factor * (sp.diff(radial_mode, tortoise, 2)
                         + (frequency**2 - potential) * radial_mode),
        "positive-frequency radial equation",
    )
    return {"radial_potential": str(potential)}


def angular_laplacian(expression, theta, phi):
    sin_theta = sp.sin(theta)
    return (sp.diff(sin_theta * sp.diff(expression, theta), theta) / sin_theta
            + sp.diff(expression, phi, 2) / sin_theta**2)


def verify_prepared_covariance():
    theta, phi = sp.symbols("theta phi", real=True)
    coordinates = [
        sp.sin(theta) * sp.cos(phi),
        sp.sin(theta) * sp.sin(phi),
        sp.cos(theta),
    ]
    harmonics = sp.Matrix([
        1 / sp.sqrt(4 * sp.pi),
        *(sp.sqrt(3 / (4 * sp.pi)) * coordinate for coordinate in coordinates),
    ])
    # The degree-zero and degree-one homogeneous harmonic polynomial
    # spaces in three dimensions have bases 1 and (x, y, z).
    for mode, eigenvalue in zip(harmonics, (0, 2, 2, 2)):
        require_zero(angular_laplacian(mode, theta, phi) + eigenvalue * mode,
                     "angular eigenvalue")

    def sphere_integral(expression):
        # The meridian cut and the poles have zero surface area.
        return sp.integrate(expression * sp.sin(theta),
                            (phi, 0, 2 * sp.pi), (theta, 0, sp.pi))

    gram = (harmonics * harmonics.T).applyfunc(sphere_integral)
    if gram != sp.eye(4):
        raise ValueError("the monopole and the three dipoles are not orthonormal")

    # The declared incoming filter gives identity covariance in these four
    # modes. Transmit each coefficient by its actual radial amplitude.
    re0, im0, re1, im1 = sp.symbols("re0 im0 re1 im1", real=True)
    transmission = sp.diag(re0 + sp.I * im0, *([re1 + sp.I * im1] * 3))
    gamma0, gamma1 = re0**2 + im0**2, re1**2 + im1**2
    outgoing = (transmission * gram * transmission.conjugate().T).expand()
    if outgoing != sp.diag(gamma0, gamma1, gamma1, gamma1):
        raise ValueError("outgoing covariance has incorrect power weights")

    first = sp.Matrix(sp.symbols("x0:3", real=True))
    second = sp.Matrix(sp.symbols("y0:3", real=True))

    def real_mode_values(direction):
        return sp.Matrix([harmonics[0], *(sp.sqrt(3 / (4 * sp.pi)) * direction)])

    left = real_mode_values(first)
    right = real_mode_values(second)
    kernel = (left.T * outgoing * right)[0]
    require_zero(kernel - (gamma0 + 3 * gamma1 * first.dot(second)) / (4 * sp.pi),
                 "outgoing covariance kernel")

    # These are the real phase arguments at arbitrary directions. The
    # complex multipliers cancel on both legs of a matched detector.
    clock, shift = sp.symbols("u shift", real=True)
    frequency = sp.symbols("k", positive=True)
    require_zero(sp.exp(-sp.I * frequency * (clock + shift))
                 - sp.exp(-sp.I * frequency * clock) * sp.exp(-sp.I * frequency * shift),
                 "outgoing-wave pullback")
    phase_left, phase_right = sp.symbols("alpha beta", real=True)
    left_shift = sp.exp(-sp.I * phase_left)
    right_shift = sp.exp(-sp.I * phase_right)
    rotated_kernel = left_shift * kernel * sp.conjugate(right_shift)
    require_zero(sp.conjugate(left_shift) * rotated_kernel * right_shift - kernel,
                 "matched detector phase cancellation")
    detector_matrix = gram * outgoing * gram
    if detector_matrix != outgoing:
        raise ValueError("the selected detector fails to read the outgoing power weights")
    return {"detector_diagonal": ["gamma0", "gamma1", "gamma1", "gamma1"], "rank_limit": 4}


def main():
    print(json.dumps({**verify_scalar_separation(), **verify_prepared_covariance()}, sort_keys=True))


if __name__ == "__main__":
    main()
