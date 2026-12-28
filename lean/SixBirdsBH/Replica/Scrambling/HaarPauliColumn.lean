import SixBirdsBH.Replica.Scrambling.HaarRowMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The diagonal fluctuation of an unbiased involution on an original Haar
column. This gives the exceptional part of the one-wire small-ball split. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory MeasureTheory.Measure

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance : MeasurableSpace (CMatrix I I) := borel _
local instance : BorelSpace (CMatrix I I) := ⟨rfl⟩
local instance : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I:=I)) := isProbabilityMeasure_frameHaar
local instance : IsHaarMeasure (frameHaar (I:=I)) := by unfold frameHaar; infer_instance

omit [Nonempty I] in
theorem frameHaar_right_mul (V : Matrix.unitaryGroup I ℂ) :
    MeasurePreserving (fun U : Matrix.unitaryGroup I ℂ => U*V) frameHaar frameHaar := by
  let μ := frameHaar (I:=I)
  let ν := μ.map (fun U : Matrix.unitaryGroup I ℂ => U*V)
  haveI : IsHaarMeasure ν := isHaarMeasure_map_mul_right μ V
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const V).aemeasurable
  exact ⟨measurable_mul_const V,isHaarMeasure_eq_of_isProbabilityMeasure ν μ⟩

local instance : IsMulRightInvariant (frameHaar (I:=I)) := ⟨fun V => (frameHaar_right_mul V).map_eq⟩

local instance : IsInvInvariant (frameHaar (I:=I)) := by
  let μ := frameHaar (I:=I)
  haveI : IsHaarMeasure μ.inv := {}
  haveI : IsProbabilityMeasure μ.inv := by
    rw [inv_def]
    exact Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ⟩

/-- The diagonal expectation in one of the Haar unitary's physical columns. -/
def haarColumnExpectation (D : CMatrix I I) (i : I) (U : Matrix.unitaryGroup I ℂ) : ℝ :=
  (U.valᴴ * D * U.val).diag i |>.re

omit [Nonempty I] in
private theorem column_inverse_row (D : CMatrix I I) (i : I) (U : Matrix.unitaryGroup I ℂ) :
    haarColumnExpectation D i U = (((U⁻¹).val * D * ((U⁻¹).val)ᴴ) i i).re := by
  have h : (U⁻¹).val = U.valᴴ := rfl
  rw [h,Matrix.conjTranspose_conjTranspose]
  rfl

omit [Nonempty I] in
private theorem rowEntry_continuous (D : CMatrix I I) (i : I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => (U.val * D * U.valᴴ) i i) :=
  (((continuous_subtype_val.mul continuous_const).mul
    continuous_subtype_val.matrix_conjTranspose)).matrix_elem i i

omit [Nonempty I] in
private theorem rowEntry_real (D : CMatrix I I) (hD : D.IsHermitian) (i : I)
    (U : Matrix.unitaryGroup I ℂ) :
    ((U.val * D * U.valᴴ) i i).im = 0 := by
  have h : (U.val * D * U.valᴴ).IsHermitian := by
    change (U.val * D * U.valᴴ)ᴴ = U.val * D * U.valᴴ
    simp [Matrix.conjTranspose_mul,hD.eq,Matrix.mul_assoc]
  have hi := congrArg Complex.im (h.apply i i)
  simp at hi
  linarith

/-- Haar averaging supplies the exact second moment of the source's
unbiased Pauli expectation. -/
theorem haar_column_expectation_second_moment (D : CMatrix I I) (hD : D.IsHermitian)
    (htrace : D.trace = 0) (hSq : D*D = 1) (i : I) :
    (∫ U, haarColumnExpectation D i U ^ 2 ∂(frameHaar (I:=I))) = 1 / (Fintype.card I + 1) := by
  let μ := frameHaar (I:=I)
  let f (U : Matrix.unitaryGroup I ℂ) := (U.val * D * U.valᴴ) i i
  have hF : Integrable (fun U => f U * f U) μ :=
    ((rowEntry_continuous D i).mul (rowEntry_continuous D i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc := frameHaar_row_quadratic_product i D D
  rw [htrace,hSq,Matrix.trace_one,zero_mul,zero_add] at hc
  change (∫ U, f U * f U ∂μ) = _ at hc
  have hcancel : (Fintype.card I : ℂ) / ((Fintype.card I : ℂ) * (Fintype.card I + 1)) =
      (1 : ℂ) / (Fintype.card I + 1) := by
    have hc0 : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_comm,div_mul_eq_div_div_swap,div_self hc0]
  have hreal (U : Matrix.unitaryGroup I ℂ) : (f U).re^2 = (f U * f U).re := by
    change (f U).re ^ 2 = _
    rw [Complex.mul_re,show (f U).im = 0 from rowEntry_real D hD i U]
    ring
  have hcast : ((1 : ℂ) / (Fintype.card I + 1)).re = (1 : ℝ) / (Fintype.card I + 1) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_div,
      Complex.ofReal_re]
  calc
    _ = ∫ U, (f U⁻¹).re ^ 2 ∂μ := by simp only [μ,f,column_inverse_row]
    _ = ∫ U, (f U).re ^ 2 ∂μ := integral_inv_eq_self (fun U => (f U).re ^ 2) μ
    _ = ∫ U, (f U * f U).re ∂μ := integral_congr_ae (Filter.Eventually.of_forall hreal)
    _ = _ := by
      have h := integral_re hF
      change (∫ U, (f U * f U).re ∂μ) = (∫ U, f U * f U ∂μ).re at h
      rw [h,hc,hcancel,hcast]

set_option maxHeartbeats 600000 in
/-- The part of the original small-ball argument where the Pauli projection
could have length below sqrt(3)/2 costs at most four divided by dimension plus one. -/
theorem haar_column_large_bias (D : CMatrix I I) (hD : D.IsHermitian)
    (htrace : D.trace = 0) (hSq : D*D = 1) (i : I) :
    (frameHaar (I:=I)).real {U | 1/2 < |haarColumnExpectation D i U|} ≤
      4 / (Fintype.card I + 1) := by
  let μ := frameHaar (I:=I)
  let S := {U | 1/2 < |haarColumnExpectation D i U|}
  have hcontinuous : Continuous (haarColumnExpectation D i) := by
    rw [show haarColumnExpectation D i = (fun U => (((U⁻¹).val * D * ((U⁻¹).val)ᴴ) i i).re)
      from funext (column_inverse_row D i)]
    exact (Complex.continuous_re.comp (rowEntry_continuous D i)).comp continuous_inv
  have hs : MeasurableSet S := measurableSet_lt continuous_const.measurable hcontinuous.abs.measurable
  have hF : Integrable (fun U => 4 * haarColumnExpectation D i U ^ 2) μ :=
    (continuous_const.mul (hcontinuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, S.indicator (fun _ => (1 : ℝ)) U ∂μ := (integral_indicator_one hs).symm
    _ ≤ ∫ U, 4 * haarColumnExpectation D i U ^ 2 ∂μ := by
      apply integral_mono ((integrable_const _).indicator hs) hF
      intro U
      by_cases hu : U ∈ S
      · rw [Set.indicator_of_mem hu]
        change (1/2 : ℝ) < |haarColumnExpectation D i U| at hu
        have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/2 by norm_num) hu.le (n:=2)
        rw [sq_abs] at hsq
        linarith
      · rw [Set.indicator_of_notMem hu]
        positivity
    _ = _ := by
      rw [integral_const_mul,haar_column_expectation_second_moment D hD htrace hSq i]
      ring

#print axioms haar_column_expectation_second_moment
#print axioms haar_column_large_bias

end SixBirdsBH.Replica.Scrambling
