import SixBirdsBH.Replica.Gravitational.CenteredEditFingerprint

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

def leading (s : Setup) (f : Action) (v : Edited.Side) : RV :=
  fun d w => value s f v d w / d

theorem Paid.total (h : Paid s f c) (p : Bool) (hd : 2 ≤ D) :
    ∀ᵐ w ∂μ s D, ‖value s f (side p) D w - value s f .base D w‖ ≤ c D w := by
  filter_upwards [Edited.slope s D] with w hw
  simpa only [Matrix.trace_sub] using (h.estimate D hd w hw p).shift.live.trace

theorem Covered.leading_zero (h : Covered s f) (p : Bool) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d => ∫ w, ‖leading s f (side p) d w - leading s f .base d w‖^k ∂μ s d)
      atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨hi,B,hB,hb⟩ := (hc.price.power k).integral
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop).pow k
  rw [zero_pow hk.ne'] at ht
  have hl := ht.const_mul B
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ =>
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) k) ?_ hl
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  have hm := (((hc.measure (side p) d).div_const (d:ℂ)).sub
    ((hc.measure .base d).div_const (d:ℂ))).norm.pow_const k
  have he : ∀ᵐ w ∂μ s d, ‖leading s f (side p) d w - leading s f .base d w‖^k ≤
      c d w ^ k * ((d:ℝ)⁻¹)^k := by
    filter_upwards [hc.total p hd] with w hw
    rw [leading, leading, ←sub_div,norm_div,Complex.norm_natCast,div_eq_mul_inv,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity)
  have hI := (hi d hd).mul_const (((d:ℝ)⁻¹)^k)
  have hJ : Integrable (fun w => ‖leading s f (side p) d w - leading s f .base d w‖^k)
      (μ s d) := by
    refine hI.mono' hm.aestronglyMeasurable ?_
    filter_upwards [he] with w hw
    rwa [Real.norm_of_nonneg (by positivity)]
  refine (integral_mono_ae hJ hI he).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hb d hd) (by positivity)

#print axioms leading
#print axioms Paid.total
#print axioms Covered.leading_zero
end SixBirdsBH.Replica.Gravitational.CenteredEdit
