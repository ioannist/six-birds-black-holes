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


variable {s : Setup} {f g : Action} {c : Cost}

theorem Covered.fixed (h : Covered s f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d, 2 ≤ d → ‖bias s f d‖ ≤ B := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨hi,B,hB,hb⟩ := hc.price.integral
  refine ⟨B,hB,fun d hd => ?_⟩
  have he := (integral_mono_ae (integrable_const _) (hi d hd) (hc.reference hd)).trans (hb d hd)
  simpa only [integral_const,probReal_univ,one_smul] using he

theorem Paid.rest_int (h : Paid s f c) (bey : BeyTheorem24)
    (p : Bool) (hd : 2 ≤ D) (n : ℕ) :
    Integrable (fun w => ‖rest s f p D w‖^n) (μ s D) := by
  have hm := (((h.measure (side p) D).sub (h.measure .base D)).sub
    (measurable_const (a:=bias s f D)))
  refine ((h.price.times (small s bey)).int D hd n).mono'
    ((hm.norm.pow_const n).aestronglyMeasurable) ?_
  filter_upwards [h.trace_change p hd] with w hw
  change ‖‖rest s f p D w‖^n‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hw n

theorem Covered.zero (h : Covered s f) (bey : BeyTheorem24)
    (p : Bool) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun d => ∫ w, ‖rest s f p d w‖^n ∂μ s d) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := h
  have hu := hc.price.times (small s bey)
  refine squeeze_zero' (.of_forall fun _ =>
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) n) ?_ (hu.lim n hn)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  refine integral_mono_ae (hc.rest_int bey p hd n) (hu.int d hd n) ?_
  filter_upwards [hc.trace_change p hd] with w hw
  exact pow_le_pow_left₀ (norm_nonneg _) hw n

theorem Covered.zero_mean (h : Covered s f) (bey : BeyTheorem24) (p : Bool) :
    Tendsto (fun d => ∫ w, rest s f p d w ∂μ s d) atTop (𝓝 0) := by
  have ht := h.zero bey p (by decide : 0 < 1)
  simp only [pow_one] at ht
  exact squeeze_zero_norm (fun d => norm_integral_le_integral_norm _) ht

#print axioms Covered.fixed
#print axioms Paid.rest_int
#print axioms Covered.zero
#print axioms Covered.zero_mean
end SixBirdsBH.Replica.Gravitational.CenteredEdit
