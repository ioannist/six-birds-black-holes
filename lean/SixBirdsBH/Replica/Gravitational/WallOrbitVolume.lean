import SixBirdsBH.Replica.Gravitational.WallOrbitProfile

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


open ProbabilityTheory
variable {M : Type*} [MeasurableSpace M] (w : Kernel ℝ M) (l : M → ℕ → ℝ)
  (hm : Measurable l) (hv : ∀ L, B ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
  (hg : ∀ L, B ≤ L → ∀ᵐ X ∂w L, (∀ i, B ≤ l X i) → marked B L (l X))


def primitiveProduct (e : ℕ → ℝ) :=
  ∏' i, ((∏' n : ℕ, (1 - (canonicalHeatQ (e i))^(n+2)))⁻¹)

def wpProfile (B L : ℝ) := (Ici B).indicator (fun u =>
  u * ∫ X, (regulated B).indicator primitiveProduct (l X) ∂w u) L

include hB hg

theorem wp_product (h : B ≤ L) :
    (fun X => (regulated B).indicator primitiveProduct (l X)) =ᵐ[w L]
      (fun X => contribution B (l X)) := by
  filter_upwards [hg L h] with X ht
  by_cases hu : l X ∈ regulated B
  · rw [indicator_of_mem hu,contribution,indicator_of_mem hu,
      (marked_det hB (hB.le.trans h) hu (ht hu)).1]
    rfl
  · rw [indicator_of_notMem hu,contribution,indicator_of_notMem hu]

include hm in
theorem wp_meas : Measurable (wpProfile w l B) := by
  have hc : Measurable (fun u => ∫ X, contribution B (l X) ∂w u) :=
    (((contribution_meas B).comp hm).stronglyMeasurable.integral_kernel).measurable
  have he : wpProfile w l B = (Ici B).indicator (fun u =>
      u * ∫ X, contribution B (l X) ∂w u) := by
    funext u
    by_cases h : u ∈ Ici B
    · rw [wpProfile,indicator_of_mem h,indicator_of_mem h,
        integral_congr_ae (wp_product hB w l hg h)]
    · rw [wpProfile,indicator_of_notMem h,indicator_of_notMem h]
  rw [he]
  exact (measurable_id.mul hc).indicator measurableSet_Ici

theorem wp_det_bound (h : B ≤ L) :
    ∀ᵐ X ∂w L, ‖contribution B (l X)‖ ≤ exp (packingConstant B*(1+L)) := by
  filter_upwards [hg L h] with X ht
  rw [Real.norm_eq_abs,contribution]
  by_cases hu : l X ∈ regulated B
  · rw [indicator_of_mem hu]
    obtain ⟨_,hn,hp⟩ := marked_det hB (hB.le.trans h) hu (ht hu)
    rwa [abs_of_pos hn]
  rw [indicator_of_notMem hu,abs_zero]
  exact (exp_pos _).le

include hm hv in
theorem wp_integrable (h : B ≤ L) :
    Integrable (fun X => (regulated B).indicator primitiveProduct (l X)) (w L) := by
  haveI : IsFiniteMeasure (w L) := ⟨by rw [hv L h];exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun X => contribution B (l X)) (w L) :=
    (integrable_const _).mono' (((contribution_meas B).comp hm).aestronglyMeasurable)
      (wp_det_bound hB w l hg h)
  exact hi.congr (wp_product hB w l hg h).symm

#print axioms primitiveProduct
#print axioms wpProfile
#print axioms wp_product
#print axioms wp_meas
#print axioms wp_det_bound
#print axioms wp_integrable
end SixBirdsBH.Replica.Gravitational.WallInverse
