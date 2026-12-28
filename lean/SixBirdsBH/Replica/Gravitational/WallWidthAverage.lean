import SixBirdsBH.Replica.Gravitational.WallWidthTrace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
variable {raw : W → Fin d → ℝ} (hraw : MeasurePreserving raw μ (law lam d))
variable {f : (Fin d → ℝ) → ℝ} {F : W → ℝ}

include hraw

theorem raw_average (hf : Integrable f (law lam d)) :
    (∫ w, (f ∘ raw) w ∂μ) = ∫ X, f X ∂law lam d := by
  rw [← hraw.map_eq] at hf ⊢
  exact (integral_map hraw.measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem return_average (hd : 2 ≤ d) (hf : Integrable f (law lam d))
    (hF : AEStronglyMeasurable F μ)
    (he : ∀ᵐ w ∂μ, |F w - f (raw w)| ≤ A + B * fee hl (raw w)) :
    Integrable F μ ∧ |(∫ w, F w ∂μ) - ∫ X, f X ∂law lam d| ≤ A + B*meanFee hl d := by
  have hc := hraw.integrable_comp_of_integrable hf
  have ht := fee_int hl hd
  have hu := hraw.integrable_comp_of_integrable ht
  have hs := (integrable_const (μ := μ) A).add (hu.const_mul B)
  have he' : ∀ᵐ w ∂μ, ‖(F - f ∘ raw) w‖ ≤ (fun _ => A) w + B*(fee hl ∘ raw) w :=
    by simpa only [Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply] using he
  have hi := hs.mono' (hF.sub hc.aestronglyMeasurable) he'
  have hg : Integrable F μ := by simpa only [sub_add_cancel] using hi.add hc
  refine ⟨hg,?_⟩
  have hn := norm_integral_le_of_norm_le hs he'
  simp only [Pi.sub_apply,Pi.add_apply] at hn
  rw [integral_sub hg hc,raw_average hraw hf,Real.norm_eq_abs,integral_add
    (integrable_const A) (hu.const_mul B),integral_const_mul,raw_average hraw ht,
    integral_const,probReal_univ,one_smul] at hn
  exact hn

#print axioms raw_average
#print axioms return_average
end SixBirdsBH.Replica.Gravitational.WallInverse
