"""Exact Q(sqrt(2)) controls for the original RN charge-work source."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class K:
    a: F = F(0)
    b: F = F(0)

    @staticmethod
    def of(x):
        return x if isinstance(x, K) else K(F(x))

    def __add__(self, other):
        o = K.of(other)
        return K(self.a+o.a, self.b+o.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, other):
        return self + -K.of(other)

    def __rsub__(self, other):
        return K.of(other) + -self

    def __mul__(self, other):
        o = K.of(other)
        return K(self.a*o.a+2*self.b*o.b, self.a*o.b+self.b*o.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = K.of(other)
        norm = o.a*o.a-2*o.b*o.b
        if norm == 0:
            raise ZeroDivisionError('quadratic field denominator')
        return self*K(o.a/norm, -o.b/norm)

    def __rtruediv__(self, other):
        return K.of(other)/self

    def __pow__(self, n):
        out = K(F(1))
        for _ in range(n):
            out = out*self
        return out

    def encode(self):
        return [str(F(self.a)), str(F(self.b))]


def enc(x):
    return K.of(x).encode()


def mass(r, q):
    return r/2+q*q/(2*r)


def chord_temperature(g, r0, r1, q):
    return g*g*(1-q*q/(r0*r1))/(2*(r0+r1))


def charge_chord(r, q0, q1):
    return (q0+q1)/(2*r)


def density(bits):
    catalog = list(map(list, product([0, 1], repeat=bits)))
    return dict(catalog=catalog, density_diagonal=[str(F(1, len(catalog)))]*len(catalog),
                entropy_over_log2=bits)


def family(spec, tangents):
    g, h, cap = F(spec['gamma']), F(spec['h']), spec['C']
    points, rows = {}, []
    for n in [1, 2]:
        for slot in range(cap+1):
            r = K(g) if n == 1 else K(F(0), g)
            q = K(h*slot)
            t = g*g*(r*r-q*q)/(4*r**3)
            phi = q/r
            dm_dr = (r*r-q*q)/(2*r*r)
            ds_dr = 2*r/(g*g)
            curves = []
            for dr, dq in tangents:
                dr, dq = K(F(dr)), K(F(dq))
                dm, ds = dm_dr*dr+phi*dq, ds_dr*dr
                curves.append(dict(dr=enc(dr), dQ=enc(dq), dM=enc(dm),
                    dS_over_log2=enc(ds), first_law_rhs=enc(t*ds+phi*dq)))
            row = dict(n=n, slot=slot, radius=enc(r), charge=enc(q),
                mass=enc(mass(r, q)), area_over_pi=str(4*g*g*n),
                temperature_times_log2=enc(t), inverse_temperature_over_log2=enc(1/t),
                potential=enc(phi), mass_radius_derivative=enc(dm_dr),
                entropy_radius_derivative_over_log2=enc(ds_dr), curves=curves,
                **density(n))
            rows.append(row); points[n, slot] = (r, q)
    edges = []
    for q0slot in range(cap+1):
        for q1slot in range(cap+1):
            r0, q0 = points[1, q0slot]; r1, q1 = points[2, q1slot]
            t = chord_temperature(g, r0, r1, q0)
            phi = charge_chord(r1, q0, q1)
            dm, dq = mass(r1, q1)-mass(r0, q0), q1-q0
            work = phi*dq
            edges.append(dict(q0=q0slot, q1=q1slot, delta_entropy_over_log2=1,
                delta_mass=enc(dm), delta_charge=enc(dq),
                finite_temperature_times_log2=enc(t), beta_over_log2=enc(1/t),
                finite_potential=enc(phi), work=enc(work),
                corrected_energy=enc(dm-work), entropy_first_law_rhs=enc((dm-work)/t)))
    return dict(**spec, a_over_pi=str(4*g*g),
        lambda_times_pi_over_log2=str(1/(4*g*g)), strictly_outer=True,
        work_path='radial_Q0_then_charge_upper', rows=rows, edges=edges)


def controls():
    r0, r1, q0, q1 = K(F(1)), K(F(0), F(1)), K(), K(F(1, 2))
    t = chord_temperature(F(1), r0, r1, q0)
    phi = charge_chord(r1, q0, q1); dq = q1-q0
    dm = mass(r1, q1)-mass(r0, q0)
    reverse_t = chord_temperature(F(1), r0, r1, q1)
    reverse_phi = charge_chord(r0, q0, q1)
    shift_rows = [dict(n=n, slot=q, **density(n+q)) for n in [1, 2] for q in [0, 1]]
    corrected_phi = phi-2*t
    return [
        dict(name='omit_charge_work', energy_residual=enc(dm-t),
             expected_work=enc(phi*dq)),
        dict(name='lower_charge_endpoint', lower_potential=enc(q0/r1),
             energy_residual=enc(dm-t-(q0/r1)*dq), quadratic_bill=enc(dq*dq/(2*r1))),
        dict(name='mixed_path_coefficients', wrong_potential=enc(reverse_phi),
             energy_residual=enc(dm-t-reverse_phi*dq)),
        dict(name='reverse_path', temperature_times_log2=enc(reverse_t),
             potential=enc(reverse_phi), energy_rhs=enc(reverse_t+reverse_phi*dq),
             temperature_difference=enc(reverse_t-t), potential_difference=enc(reverse_phi-phi)),
        dict(name='finite_vs_lower_derivative', finite_temperature_times_log2=enc(t),
             lower_temperature_times_log2=enc(F(1, 4)),
             energy_residual=enc(mass(r1, q0)-mass(r0, q0)-F(1, 4))),
        dict(name='charge_dependent_reference', role='changed_source_extra_slot_qubits',
             rows=shift_rows, reference_slope_over_log2='2', delta_entropy_over_log2=2,
             corrected_potential=enc(corrected_phi), energy_rhs=enc(2*t+corrected_phi*dq),
             old_potential_residual=enc(dm-(2*t+phi*dq))),
        dict(name='extremal', radius=enc(1), charge=enc(1),
             temperature_times_log2=enc(0), continuum_inverse_valid=False,
             finite_temperature_times_log2=enc(chord_temperature(F(1), r0, r1, K(F(1))))),
        dict(name='inner_root', radius=enc(1), charge=enc(F(6, 5)),
             temperature_times_log2=enc(-F(11, 100)), strictly_outer=False)
    ]


def build():
    contract = json.loads((ROOT/'bridges/temperature/first_law/CONTRACT.json').read_text())
    protocol = contract['frozen_exact_model_protocol']
    return dict(schema='bh-charge-work-v1', scope='stationary_RN_declared_source',
        parent_evidence=contract['parent_evidence'],
        field='a+b*sqrt(2), sqrt(2)>0, sqrt(2)^2=2',
        entropy_units='nats; displayed coefficients retain log(2)',
        families=[family(s, protocol['curve_tangents']) for s in protocol['families']],
        controls=controls())
