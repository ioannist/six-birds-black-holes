import SixBirdsBH.Replica.Gravitational.QuenchedBasis

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

theorem price (x : ℝ) (hr : 0 < r) (m : ℕ) :
    (m:ℝ) * (r^2)^m * (x - bohrScalarModeClip r x)^2 ≤ r^2 * x^(2*m) := by
  by_cases hx : |x| ≤ r
  · have he : bohrScalarModeClip r x = x := max_eq_right (by
      rw [min_eq_right (abs_le.mp hx).2];exact (abs_le.mp hx).1) |>.trans
        (min_eq_right (abs_le.mp hx).2)
    rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,pow_mul]
    positivity
  have hh : r^2 ≤ x^2 := by
    simpa using pow_le_pow_left₀ hr.le (le_of_not_ge hx) 2
  have h0 : (x - bohrScalarModeClip r x)^2 ≤ x^2-r^2 := by
    rw [not_le,lt_abs] at hx
    unfold bohrScalarModeClip
    rcases hx with hx|hx
    · rw [min_eq_left hx.le,max_eq_right (by linarith)]
      nlinarith
    rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    nlinarith
  have he (m : ℕ) : (m:ℝ)*(r^2)^m*(x^2-r^2) ≤ r^2*((x^2)^m-(r^2)^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ht := mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      have hs := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg r) hh m)
        (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hh))
      rw [Nat.cast_succ,pow_succ (r^2) m,pow_succ (x^2) m]
      nlinarith only [ht,hs]
  rw [pow_mul]
  exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans
    ((he m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)))

#print axioms price
end SixBirdsBH.Replica.Gravitational.Quenched
