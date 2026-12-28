import SixBirdsBH.Replica.Gravitational.CenteredEditMoment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {f : Action} {c : Cost}

theorem Paid.speed_trace (h : Paid s f c) (hd : 2 ≤ D) :
    ∀ᵐ w ∂μ s D, ‖value s f .plus D w - value s f .dark D w‖ ≤
      c D w * (D * plusBohrEpsilon D) := by
  filter_upwards [Edited.slope s D] with w hw
  change ‖(eval s f .plus D w).trace - (eval s f .dark D w).trace‖ ≤ _
  rw [←trace_sub]
  exact (dim _).trans ((mul_le_mul_of_nonneg_left (h.speed D hd w hw)
    (Nat.cast_nonneg D)).trans_eq (by ring))

/-- The expected kth power of the unnormalized PLUS increment is
O((D ε_D)^k), with one finite constant over all D ≥ 2. -/
theorem Covered.speed (h : Covered s f) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d, 2 ≤ d →
      (∫ w, ‖value s f .plus d w - value s f .dark d w‖^k ∂μ s d)
        ≤ B * (d*plusBohrEpsilon d)^k := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨hi,B,hB,hb⟩ := (hc.price.power k).integral
  refine ⟨B,hB,fun d hd => ?_⟩
  have hm := (((hc.measure .plus d).sub (hc.measure .dark d)).norm.pow_const k)
  have he : ∀ᵐ w ∂μ s d, ‖value s f .plus d w - value s f .dark d w‖^k ≤
      c d w ^ k * (d*plusBohrEpsilon d)^k := by
    filter_upwards [hc.speed_trace hd] with w hw
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw k
  have hI := (hi d hd).mul_const ((d*plusBohrEpsilon d)^k)
  have hJ : Integrable (fun w => ‖value s f .plus d w - value s f .dark d w‖^k)
      (μ s d) := by
    refine hI.mono' hm.aestronglyMeasurable ?_
    filter_upwards [he] with w hw
    rwa [Real.norm_of_nonneg (by positivity)]
  refine (integral_mono_ae hJ hI he).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hb d hd) (pow_nonneg (eps_nn d) _)

#print axioms Paid.speed_trace
#print axioms Covered.speed
end SixBirdsBH.Replica.Gravitational.CenteredEdit
