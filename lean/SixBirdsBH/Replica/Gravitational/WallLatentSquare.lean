import SixBirdsBH.Replica.Gravitational.WallLatentScale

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



theorem clip_error {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    B * |bohrScalarModeClip B x - x| ≤ x^2 := by
  unfold bohrScalarModeClip
  rcases le_total x (-B) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (x+B)]
  rcases le_total B x with hx|hx
  · rw [min_eq_left hx,max_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr hx)]
    nlinarith [sq_nonneg (x-B)]
  rw [min_eq_right hx,max_eq_right h,_root_.sub_self,abs_zero,mul_zero]
  exact sq_nonneg _

theorem clip_abs {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |bohrScalarModeClip B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_center {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Y : α → ℝ} (h : Integrable Y μ)
    (h₂ : Integrable (fun x => Y x ^ 2) μ) {B : ℝ} (hB : 0 ≤ B) :
    B * |∫ x, bohrScalarModeClip B (Y x - ∫ y, Y y ∂μ) ∂μ| ≤ ∫ x, Y x ^ 2 ∂μ := by
  let c := ∫ y, Y y ∂μ
  let Z (x : α) := Y x - c
  let Q (x : α) := bohrScalarModeClip B (Z x)
  have hz : Integrable Z μ := h.sub (integrable_const _)
  have hq : Integrable Q μ :=
    (integrable_const B).mono'
      (aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hz.1))
      (Eventually.of_forall fun x => clip_abs hB (Z x))
  have hu : ∫ x, Z x ∂μ = 0 := by
    unfold Z;rw [integral_sub h (integrable_const _),integral_const,probReal_univ,one_smul,_root_.sub_self]
  have hv : (∫ x, Q x ∂μ) = ∫ x, Q x - Z x ∂μ := by
    rw [integral_sub hq hz,hu,sub_zero]
  have hw : Integrable (fun x => Y x ^ 2 - Y x*(2*c)) μ := h₂.sub (h.mul_const _)
  change B * |∫ x, Q x ∂μ| ≤ _
  rw [hv,←abs_of_nonneg hB,←abs_mul,←integral_const_mul,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.add (integrable_const (c^2))) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hB]
    exact (clip_error hB (Z x)).trans_eq (by unfold Z;ring)
  · change (∫ x, Y x ^ 2 - Y x * (2*c) + c^2 ∂μ) ≤ _
    rw [integral_add hw (integrable_const _),integral_sub h₂ (h.mul_const _),
      integral_mul_const,integral_const,probReal_univ,one_smul]
    change _ - c * (2*c) + c^2 ≤ _
    nlinarith [sq_nonneg c]

#print axioms clip_error
#print axioms clip_abs
#print axioms clip_center
end SixBirdsBH.Replica.Gravitational.WallInverse
