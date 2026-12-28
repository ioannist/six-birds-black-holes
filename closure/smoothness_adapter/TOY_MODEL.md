The fixed-source witness starts with the past Minkowski vacuum in the 1+1
conformal null-shell model. The exact reflected field covariance is the
known shell construction in Juarez-Aubry–Louko, arXiv:1804.01228v2, §3.
The new consuming calculation uses the actual E=1 crossing geodesic and
an explicit proper-time covariance remainder derived in
`review/work/P9_SMOOTHNESS/CollapseFieldSource.md`. That analysis is partly
mechanized: the geometric clock, kernel cancellation and scalar readout
returns are checked in Lean; the field construction and analytic source
derivative estimates are written mathematical proofs.

Fix a=1/4, epsilon=M/1000, ell=5epsilon and vH-vS=8M. Two cubic B-spline
pulses have proper-time supports [-5,-1]epsilon and [1,5]epsilon. They are
outside and inside respectively, use the same coherent qubit, and have
L1 norm epsilon each. The coupling g=1 stays fixed. Each complete experiment
changes only the sign of the second pulse; X is measured at the end.

The code computes the flat calibration by the actual spline's fourth
derivative weights [1,-4,6,-4,1]. The independent checker uses the collapsed
eighth finite difference and a different rational series truncation.
All logarithms, exponentials and pi have rational tail enclosures; the
certificate does not depend on floating point or a quadrature of a singular
kernel. Its full-current flat variance is
(19968log2-11664log3)/(1440pi), and its flat covariance is about -0.00469115.
The local outgoing-gradient sensor gives half those values.

The independently derived source estimate, including image terms when the
full derivative is used, gives the following certified point-worldline
returns. The correlation is dimensionless in the stated units.

| Actual readout | Correlation enclosure | Source error allowance | Fixed threshold |
| --- | --- | --- | --- |
| Outgoing null-gradient | [-0.002354574,-0.002336573] | 9e-6 | C<-0.001 |
| Full proper-time derivative | [-0.004702147,-0.004680146] | 11e-6 | C<-0.001 |

The displayed decimals are outward summaries; exact rational intervals
are in `certificates/smoothness_pulse_v1.json`. Both pass with a positive
margin. The exact Gaussian Ramsey law is z=exp(-g^2 V/2), p_minus=(1-z)/2,
and C=(log z_minus-log z_plus)/(2g^2). It is an ensemble statistical
coordinate, not one detector shot. The source error does not disappear by
turning off the detector: its flat variance and covariance are independent
of epsilon at the same nonzero g. Short pulses have a growing energy and
control price, retained in the apparatus derivation.

The control applies an actual independent hidden fair sign to the second
coupling. It preserves every one-pulse instrument but averages the two
complete-context visibilities, so their contrast vanishes. It changes the
apparatus, not the field into an invented decorrelated Gaussian source.
The Gaussian covariance inversion is not reinterpreted as such a source
claim for this mixed protocol.

Run `make smoothness-pulse`. The producer/checker passes two physical
readout bounds, four signed-pulse returns, two threshold margins, two
apparatus controls and 13 deliberate corruptions. Two production runs
were byte identical; no accepted old model was run.

This is a source-bound witness, not a numerical field solve. The finite-radius
apparatus has a separately derived spatial error involving its actual mode
coefficient integral L; a numerical radius and capture bill are not certified
here. Four-dimensional radial/transverse effects, the original finite-host
capture/reference/clock match, evaporation/pre-Page recognition and the
fixed Bell/AMPS q_A return remain unpaid. The two-pulse correlation criterion
does not imply Bell fidelity or every possible definition of horizon smoothness.
P9.SMOOTHNESS remains in progress, with no milestone acceptance review yet.
