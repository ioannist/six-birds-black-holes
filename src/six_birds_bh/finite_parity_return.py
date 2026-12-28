"""Finite-window source-to-completed-qubit-filter bound.

The source moment proof is FiniteParitySourceReturn.md. The explicit matrix
is the filtered COMPARISON TMS, never substituted for the actual collapse
state. Actual source conclusions use its independently derived number error.
"""
from fractions import Fraction as Q

from .smoothness_pulse import Interval, logarithm, pi_interval


def build_certificate():
    log3, pi = logarithm(3), pi_interval()
    omega = log3/pi
    assert log3.low > 1 and pi.high*pi.high < 10
    norm2 = Interval(4)/(omega*128*Q(151,630))
    assert norm2.high < 2
    flat_error = Q(40,128**2)
    source_error = Q(1,125000)
    total = flat_error+source_error
    trace_error = Q(1,20)
    assert total < trace_error**2
    lam = Q(1,3)
    target = [[Q(0) for _ in range(4)] for _ in range(4)]
    for a in range(2):
        for b in range(2):
            target[3*a][3*b]=(1-lam*lam)*lam**(a+b)
    target[1][1] = lam**4  # A failure ->0, B failure ->1, no postselection.
    bell = (target[0][0]+target[0][3]+target[3][0]+target[3][3])/2
    dephased = [[target[i][j] if i==j else Q(0) for j in range(4)] for i in range(4)]
    dephased_bell=(dephased[0][0]+dephased[3][3])/2
    lower=bell-trace_error
    assert lower > Q(7,10)
    return dict(schema='bh-finite-collapse-parity-return-v1',
        source='actual canonical modes of the past-vacuum 1+1 conformal null-shell field',
        modes=dict(envelope='beta3(2y/L), compact C2',omega='log(3)/pi',
                   omega_interval=omega.encode(),lambda_exact='1/3',L=128,
                   radius_over_M='1/1000',inner_gap_over_M='exp(-256)/1000',
                   norm_squared_interval=norm2.encode(),physical_killing_frequency='log(3)/(4*pi*M)'),
        earned_inputs=dict(I0='151/630',C0_squared='840/151',C0_squared_upper='6',
                           cosh_2r='5/4',sinh_2r='3/4',exp_2r='2',
                           global_f_second_upper='2/3',pi_squared_upper='10',log3_lower='1',
                           all_entry_source_error_upper='1/500000'),
        number_return=dict(flat_number_upper=str(flat_error),source_number_error_upper=str(source_error),
                           actual_number_upper=str(total),trace_distance_upper=str(trace_error)),
        local_filter=dict(kept_levels=[0,1],success_kraus='|0><0|+|1><1|',
                          failure_kraus='|fallback><n| for every n>=2',
                          A_fallback=0,B_fallback=1,failure_flag_retained=True,
                          B_phase_correction='Z on captured B qubit after local filter',
                          all_failures_included=True,postselected=False,
                          bell_yes_requires_both_success_flags=True),
        comparison=dict(label='filtered TMS comparison only',
                        output_matrix=[[str(x) for x in row] for row in target],
                        matrix_scope='qubit marginal after tracing retained local flags',
                        local_flag_probabilities={'00':str(1-lam**4),'11':str(lam**4)},
                        success_mass=str(1-lam**4),failure_mass=str(lam**4),
                        conditional_bell='4/5',unconditional_bell=str(bell)),
        actual_return=dict(comparison_distance_upper=str(trace_error),
                           event='both local success flags AND Bell YES',
                           unconditional_bell_lower_strict=str(lower),threshold='7/10',
                           strict_margin_lower=str(lower-Q(7,10)),
                           implementation_error_allowance='1/25',
                           margin_after_implementation_error=str(lower-Q(7,10)-Q(1,25))),
        dephasing_control=dict(same_local_populations=True,
            output_matrix=[[str(x) for x in row] for row in dephased],
            unconditional_bell=str(dephased_bell),threshold_passes=False),
        missing_phase_control=dict(unconditional_bell='16/81',threshold_passes=False),
        scope='Finite actual-source number/trace-distance/Born bound with completed local algebraic '
              'filter. No assumed actual TMS, postselection, zero occupation failure, physical '
              'filter/native bill, old finite-host/clock/pre-Page or 4D recognition.')
