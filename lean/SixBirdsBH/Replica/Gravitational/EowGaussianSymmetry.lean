import SixBirdsBH.Replica.Gravitational.TopologyCutoff
import SixBirdsBH.Replica.Scrambling.FullGram
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! Orthogonal invariance of the actual independent complex brane coordinates. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
open MeasureTheory ProbabilityTheory WithLp

namespace SixBirdsBH.Replica.Gravitational

private theorem eow_entry_charFun (z : ℂ) :
    charFun standardEowEntry z = Complex.exp (-(Complex.normSq z : ℂ) / 4) := by
  rw [charFun_apply, standardEowEntry, integral_map (by fun_prop) (by fun_prop)]
  have hphase (p : ℝ × ℝ) :
      ⟪(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, z⟫_ℝ = p.1 * z.re + p.2 * z.im := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  simp_rw [hphase, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((x : ℂ) * z.re * Complex.I))
    (fun x : ℝ => Complex.exp ((x : ℂ) * z.im * Complex.I))]
  have hr (t : ℝ) : (∫ x, Complex.exp ((x : ℂ) * t * Complex.I) ∂gaussianReal 0 (1 / 2)) =
      charFun (gaussianReal 0 (1 / 2)) t := by rw [charFun_apply_real]; simp [mul_comm (t : ℂ)]
  rw [hr, hr]
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  norm_num [Complex.normSq_apply]
  ring

variable {S : Type*} [Fintype S]

private def eowCoordinateLaw : Measure (S → ℂ) := Measure.pi fun _ : S => standardEowEntry

private def eowEuclideanLaw : Measure (EuclideanSpace ℂ S) := (eowCoordinateLaw (S := S)).map (toLp 2)

private instance : IsProbabilityMeasure (eowCoordinateLaw (S := S)) := by
  unfold eowCoordinateLaw
  infer_instance

private instance : IsProbabilityMeasure (eowEuclideanLaw (S := S)) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (S → ℂ)).measurable.aemeasurable

private theorem eow_coordinate_charFun (z : EuclideanSpace ℂ S) :
    charFun (eowEuclideanLaw (S := S)) z = Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 4) := by
  rw [eowEuclideanLaw, eowCoordinateLaw, charFun_pi]
  simp_rw [eow_entry_charFun, ← Complex.exp_sum, EuclideanSpace.norm_sq_eq, Complex.sq_norm,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

private theorem eowEuclideanLaw_map_isometry (e : EuclideanSpace ℂ S ≃ₗᵢ[ℝ] EuclideanSpace ℂ S) :
    (eowEuclideanLaw (S := S)).map e = eowEuclideanLaw := by
  haveI : IsProbabilityMeasure ((eowEuclideanLaw (S := S)).map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [LinearIsometryEquiv.inner_map_eq_flip]
  change charFun eowEuclideanLaw (e.symm t) = charFun eowEuclideanLaw t
  simp only [eow_coordinate_charFun, LinearIsometryEquiv.norm_map]

variable [DecidableEq S]

private def eowUnitaryCoordinates (U : Matrix.unitaryGroup S ℂ) :
    EuclideanSpace ℂ S ≃ₗᵢ[ℝ] EuclideanSpace ℂ S := by
  let toOp := Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ)
  let forward := (toOp U.val).restrictScalars ℝ
  let backward := (toOp U⁻¹.val).restrictScalars ℝ
  have h₁ (x) : backward (forward x) = x := by
    change (toOp U⁻¹.val * toOp U.val) x = x
    rw [← map_mul, show U⁻¹.val * U.val = (1 : Matrix S S ℂ) from congrArg Subtype.val (inv_mul_cancel U),
      map_one]
    rfl
  have h₂ (x) : forward (backward x) = x := by
    change (toOp U.val * toOp U⁻¹.val) x = x
    rw [← map_mul, show U.val * U⁻¹.val = (1 : Matrix S S ℂ) from congrArg Subtype.val (mul_inv_cancel U),
      map_one]
    rfl
  have hcontract (V : Matrix.unitaryGroup S ℂ) (v : EuclideanSpace ℂ S) :
      ‖toOp V.val v‖ ≤ ‖v‖ := by
    apply (ContinuousLinearMap.le_opNorm _ v).trans
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact mul_le_of_le_one_left (norm_nonneg _) (Scrambling.matrix_unitary_norm_le_one V)
  refine ⟨{ forward.toLinearMap with invFun := backward, left_inv := h₁, right_inv := h₂ }, ?_⟩
  intro x
  apply le_antisymm (hcontract U x)
  have hb : ‖backward (forward x)‖ ≤ ‖forward x‖ := hcontract U⁻¹ (forward x)
  rw [h₁] at hb
  exact hb

/-- A unitary change of all complex entry coordinates preserves the actual
product of standard complex Gaussian measures. -/
theorem eow_coordinates_unitary_map (U : Matrix.unitaryGroup S ℂ) :
    (Measure.pi fun _ : S => standardEowEntry).map (fun X => U.val *ᵥ X) =
      Measure.pi fun _ : S => standardEowEntry := by
  let e := MeasurableEquiv.toLp 2 (S → ℂ)
  apply e.map_measurableEquiv_injective
  have he (X : S → ℂ) : e (U.val *ᵥ X) = eowUnitaryCoordinates U (e X) := rfl
  have hm : Measurable (fun X : S → ℂ => U.val *ᵥ X) := by
    have hcomp : (fun X : S → ℂ => U.val *ᵥ X) =
        e.symm ∘ eowUnitaryCoordinates U ∘ e := by funext X; simp only [Function.comp_apply, ← he, e.symm_apply_apply]
    rw [hcomp]
    exact e.symm.measurable.comp ((eowUnitaryCoordinates U).continuous.measurable.comp e.measurable)
  rw [Measure.map_map e.measurable hm]
  change (eowCoordinateLaw (S := S)).map (fun X => e (U.val *ᵥ X)) = eowEuclideanLaw
  simp_rw [he]
  change (eowCoordinateLaw (S := S)).map (eowUnitaryCoordinates U ∘ e) = eowEuclideanLaw
  rw [← Measure.map_map (eowUnitaryCoordinates U).continuous.measurable e.measurable]
  exact eowEuclideanLaw_map_isometry _

#print axioms eow_coordinates_unitary_map

end SixBirdsBH.Replica.Gravitational
