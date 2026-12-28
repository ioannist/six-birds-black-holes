import SixBirdsBH.Closure.Smoothness.PacketBounds

/-! Exact finite readout's two-by-two generator and period-matched gap.
The unitary spectral/operator-norm and physical driven-control returns are
written in PeriodMatchedReadout.md. No number projector is assumed as
an available control, and no field-local or microscopic implementation
is inferred from the scalar bounds checked here.
-/
noncomputable section
open scoped Matrix

namespace SixBirdsBH.Closure.Smoothness.SelectiveReadout

def centeredGenerator (m q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-m, 1 / q; 1 / q, m]

def radius (m q : ℝ) : ℝ := Real.sqrt (m ^ 2 + (1 / q) ^ 2)

def phaseShift (m q : ℝ) : ℝ :=
  (Real.pi * q / 2) * (radius m q - |m|)

/-- Every genuinely off-resonant integer occupation differs by at least one.
This includes n=0,j=1 and therefore negative detuning. -/
theorem integer_detuning_gap (n j : ℕ) (hne : n ≠ j) :
    1 ≤ |(n : ℝ) - (j : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : n + 1 ≤ j := by omega
    have hr : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith : (n : ℝ) - (j : ℝ) ≤ 0)]
    linarith
  · have hn : j + 1 ≤ n := by omega
    have hr : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - (j : ℝ))]
    linarith

/-- Actual centered spin generator has the two eigenvalues radius and -radius.
Its use with the finite-dimensional spectral theorem is written mathematics. -/
theorem centered_generator_square (m q : ℝ) :
    centeredGenerator m q * centeredGenerator m q =
      (m ^ 2 + (1 / q) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centeredGenerator, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem radius_square (m q : ℝ) :
    radius m q ^ 2 = m ^ 2 + (1 / q) ^ 2 := by
  exact Real.sq_sqrt (by positivity)

private theorem abs_le_radius (m q : ℝ) : |m| ≤ radius m q := by
  have hr := radius_square m q
  have hn : 0 ≤ radius m q := Real.sqrt_nonneg _
  nlinarith [sq_abs m, abs_nonneg m, sq_nonneg (1 / q)]

/-- Exact rationalized gap; no Taylor truncation is used. -/
theorem frequency_gap_identity (m q : ℝ) (hm : 1 ≤ |m|) :
    radius m q - |m| = (1 / q) ^ 2 / (radius m q + |m|) := by
  have hr := radius_square m q
  have hn : 0 ≤ radius m q := Real.sqrt_nonneg _
  have hp : 0 < radius m q + |m| := by linarith
  apply (eq_div_iff (ne_of_gt hp)).mpr
  nlinarith [sq_abs m]

/-- The actual extra spin angle after an integer free period is uniformly
small for BOTH signs of detuning and for arbitrarily high occupations. -/
theorem uniform_phase_bound (m q : ℝ) (hq : 0 < q) (hm : 1 ≤ |m|) :
    0 ≤ phaseShift m q ∧ phaseShift m q ≤ Real.pi / (4 * q) := by
  have ha : 0 < |m| := by linarith
  have hr := abs_le_radius m q
  have hg : radius m q - |m| ≤ (1 / q) ^ 2 / (2 * |m|) := by
    rw [frequency_gap_identity m q hm]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hr), ?_⟩
  calc
    phaseShift m q ≤ (Real.pi * q / 2) * ((1 / q) ^ 2 / (2 * |m|)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = Real.pi / (4 * q * |m|) := by
      field_simp [ne_of_gt hq, ne_of_gt ha]
      <;> ring
    _ ≤ Real.pi / (4 * q) := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      nlinarith

/-- Four pulses (two per port), q=1000, consume less than 1/250 in
operator-error sum once the written period/spectral return is applied. -/
theorem four_pulse_allowance :
    4 * (Real.pi / (4 * (1000 : ℝ))) < (1 / 250 : ℝ) := by
  nlinarith [Real.pi_lt_four]

end SixBirdsBH.Closure.Smoothness.SelectiveReadout

#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.centeredGenerator
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.radius
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.phaseShift
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.integer_detuning_gap
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.centered_generator_square
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.radius_square
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.frequency_gap_identity
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.uniform_phase_bound
#print axioms SixBirdsBH.Closure.Smoothness.SelectiveReadout.four_pulse_allowance
