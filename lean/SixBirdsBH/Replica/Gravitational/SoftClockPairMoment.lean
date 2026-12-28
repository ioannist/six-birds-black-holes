import SixBirdsBH.Replica.Gravitational.SoftClockPointwise

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real
variable {D : ℕ}

theorem matrixMoment (μ : Measure Sample) (B : Sample → Coupling D)
    {b u : ℝ} (hd : 0 < D) (hu : 0 ≤ u) (hb : ∀ w, ‖B w‖ ≤ b)
    (hp : ∀ i j : Fin D, (∫⁻ w, ENNReal.ofReal ((field w i j)^2) ∂μ) ≤ ENNReal.ofReal u) :
    (∫⁻ w, ENNReal.ofReal (‖extra (B w) w‖^2) ∂μ) ≤ ENNReal.ofReal ((b*√u)^2) := by
  let c := (b/(D:ℝ))^2
  have hc : 0 ≤ c := sq_nonneg _
  let f (i j : Fin D) (w : Sample) := ENNReal.ofReal (field w i j ^ 2)
  have hm (i j) : Measurable (f i j) :=
    ENNReal.measurable_ofReal.comp ((coeff_meas (i.val,j.val)).pow_const 2)
  have hs (j) : Measurable fun w => ∑ i, f i j w := Finset.measurable_sum _ fun i _ => hm i j
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal c * (∑ j, ∑ i, f i j w) ∂μ := by
      apply lintegral_mono
      intro w
      refine (ENNReal.ofReal_le_ofReal (extra_le (B w) w (hb w))).trans_eq ?_
      rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      rfl
    _ ≤ ENNReal.ofReal c * (∑ _j : Fin D, ∑ _i : Fin D, ENNReal.ofReal u) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hs j),
        lintegral_finset_sum _ (fun j _ => hs j)]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_)
      rw [lintegral_finset_sum _ (fun i _ => hm i j)]
      exact Finset.sum_le_sum fun i _ => hp i j
    _ = _ := by
      have hh : (0:ℝ) < D := by exact_mod_cast hd
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hh.le,← ENNReal.ofReal_mul hh.le,
        ← ENNReal.ofReal_mul hc,mul_pow b (√u),sq_sqrt hu]
      unfold c
      congr 1
      field_simp

#print axioms matrixMoment
end SixBirdsBH.Replica.Gravitational.SoftClock
