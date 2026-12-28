"""Exact source checks for the actual flat-past auxiliary preparation.

Producer uses decaying-solution impedance. Checker uses repeated reflection
and an independent exponential enclosure. No gravitational PDE is simulated.
"""
from fractions import Fraction as Q
from math import factorial


def exp_minus(a, terms=32):
    assert a >= 0 and a < terms+2
    low = sum((a**j/Q(factorial(j)) for j in range(terms+1)), Q(0))
    upper = low+a**(terms+1)/Q(factorial(terms+1))/(1-a/Q(terms+2))
    return Q(1)/upper, Q(1)/low


def impedance_reflection(x, l1, l2, exponential_gap):
    t = (1-exponential_gap)/(1+exponential_gap)
    z2 = x+l2
    right = x*(z2+x*t)/(x+z2*t)
    z = l1+right
    return (z-x)/(z+x)


def interval(v):
    return [str(x) for x in v]


def build_certificate():
    rows = []
    for name,l1,l2,d,xs in [
        ('finite_minimum',Q(2),Q(3),Q(1,50),[Q(1,4),Q(3,8),Q(1,2),Q(1),Q(2)]),
        ('finite_moderate',Q(16),Q(16),Q(1,25),[Q(1,4),Q(1,2),Q(1),Q(2)]),
        ('canonical_exterior_strength',Q(199,50)*2**4096,Q(199,50)*2**4096,
         Q(2,199),[Q(1,4),Q(1,2)])]:
        for x in xs:
            e0=exp_minus(2*x);ed=exp_minus(2*x*d)
            reflection=tuple(impedance_reflection(x,l1,l2,e) for e in ed)
            q=tuple(r*e for r,e in zip(reflection,e0,strict=True))
            stress=tuple(x*a/(1-a) for a in q)
            rows.append(dict(name=name,kR=str(x),lambda1R=str(l1),lambda2R=str(l2),
                gap_over_R=str(d),exp_center=interval(e0),exp_gap=interval(ed),
                effective_reflection=interval(reflection),round_trip=interval(q),
                positive_stress_integrand=interval(stress)))
    return dict(schema='bh-prepared-casimir-source-v1',cases=rows,
        point_split_coefficient='-C',
        stress='Ttt=Trr=-(hbar/pi)*integral_0_infinity k*q/(1-q) dk; Ttr=0',
        universal_window=dict(kR_min='1/4',kR_max='1/2',lambdaR_min='2',
            reflection_min='2/3',exp_minus_one_strict_lower='1/3',q_strict_lower='2/9',
            integral_kR_lower='1/72',R_over_M_strict_upper='4',
            per_field_abs_stress_lower='1/8192',two_fields_abs_stress_lower='1/4096',
            flat_Einstein_tt_residual_lower='1/2048'),
        controls=dict(no_barriers_reflection='0',no_center_bulk_stress='0',
                      outer_removed_reflection='lambda1/(lambda1+2k)'),
        scope=dict(flat_past_auxiliary_state_only=True,bulk_point_split=True,
            fully_inserted_flat_past_satisfies_constraint=False,
            corrected_past_constructed=False,wall_self_energy_earned=False,
            bare_test_field_results_invalidated=False),old_model_runs=0)
