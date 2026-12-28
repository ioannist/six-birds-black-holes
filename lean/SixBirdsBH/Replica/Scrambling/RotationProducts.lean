import SixBirdsBH.Replica.Scrambling.MomentNorm
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Products of small rotations generate the flow of a sum of skew-adjoint generators. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter Asymptotics NormedSpace

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance : NormedAlgebra ℚ (CMatrix I I) := NormedAlgebra.restrictScalars ℚ ℂ _

private theorem contraction_power_difference (U V : CMatrix I I) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (n : ℕ) : ‖U ^ n - V ^ n‖ ≤ n * ‖U - V‖ := by
  have hpow (k : ℕ) : ‖V ^ k‖ ≤ 1 := by
    induction k with
    | zero => simpa only [pow_zero] using matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
    | succ k ih =>
      rw [pow_succ]
      exact ((norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg (V ^ k)) hV)).trans ih
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : U ^ (n + 1) - V ^ (n + 1) = ((U ^ n - V ^ n) * U) + V ^ n * (U - V) := by
      simp only [pow_succ, sub_mul, mul_sub]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖(U ^ n - V ^ n) * U‖ + ‖V ^ n * (U - V)‖ := norm_add_le _ _
      _ ≤ ‖U ^ n - V ^ n‖ + ‖U - V‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hpow n)))
      _ ≤ _ := by push_cast; linarith

private theorem rotation_product_first_order_remainder (X Y : CMatrix I I) :
    (fun t : ℂ => exp (t • X) * exp (t • Y) - exp (t • (X + Y))) =o[𝓝 0] fun t => t := by
  have h (A : CMatrix I I) : HasDerivAt (fun t : ℂ => exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℂ)
  have hd := ((h X).mul (h Y)).sub (h (X + Y))
  have hzero :
      HasDerivAt (fun t : ℂ => exp (t • X) * exp (t • Y) - exp (t • (X + Y))) 0 0 := by
    simpa [add_comm X Y] using hd
  simpa using hasDerivAt_iff_isLittleO.mp hzero

private theorem exp_inv_nat_smul_unitary (X : CMatrix I I) (hX : star X = -X) (n : ℕ) :
    exp ((n : ℂ)⁻¹ • X) ∈ Matrix.unitaryGroup I ℂ := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star ((n : ℂ)⁻¹ • X) = -((n : ℂ)⁻¹ • X)
  simp [star_smul, hX]

/-- Operator-norm product formula for the finite skew-adjoint generators.
Each small factor is unitary, so the error grows at most linearly in the
number of factors and the vanishing first-order remainder suffices. -/
theorem unitary_rotation_product_limit (X Y : CMatrix I I)
    (hX : star X = -X) (hY : star Y = -Y) :
    Tendsto (fun n : ℕ => (exp ((n : ℂ)⁻¹ • X) * exp ((n : ℂ)⁻¹ • Y)) ^ n)
      atTop (𝓝 (exp (X + Y))) := by
  let t (n : ℕ) : ℂ := (n : ℂ)⁻¹
  let U (n : ℕ) := exp (t n • X) * exp (t n • Y)
  let V (n : ℕ) := exp (t n • (X + Y))
  have hT : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    simpa [t, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h
  have hU (n : ℕ) : ‖U n‖ ≤ 1 := matrix_unitary_norm_le_one
    ⟨_, (Matrix.unitaryGroup I ℂ).mul_mem
      (exp_inv_nat_smul_unitary X hX n) (exp_inv_nat_smul_unitary Y hY n)⟩
  have hXY : star (X + Y) = -(X + Y) := by rw [star_add, hX, hY, neg_add]
  have hV (n : ℕ) : ‖V n‖ ≤ 1 := matrix_unitary_norm_le_one
    ⟨_, exp_inv_nat_smul_unitary (X + Y) hXY n⟩
  have hpow (n : ℕ) (hn : 0 < n) : V n ^ n = exp (X + Y) := by
    change exp (t n • (X + Y)) ^ n = _
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [t]
    rw [mul_inv_cancel₀ hc, one_smul]
  have hsmall : (fun n => U n - V n) =o[atTop] t :=
    (rotation_product_first_order_remainder X Y).comp_tendsto hT
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hs := (isLittleO_iff.mp hsmall) (half_pos hε)
  rw [eventually_atTop] at hs
  obtain ⟨N, hN⟩ := hs
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : 0 < n := (by omega)
  change dist (U n ^ n) (exp (X + Y)) < ε
  rw [← hpow n hnpos, dist_eq_norm]
  have hscale : ‖t n‖ = (n : ℝ)⁻¹ := by simp [t, norm_inv]
  have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  calc
    _ ≤ n * ‖U n - V n‖ := contraction_power_difference _ _ (hU n) (hV n) n
    _ ≤ n * ((ε / 2) * ‖t n‖) := mul_le_mul_of_nonneg_left (hN n (by omega)) (Nat.cast_nonneg n)
    _ = ε / 2 := by rw [hscale]; field_simp
    _ < ε := half_lt_self hε

/-- In a closed family of executable matrices, complete one-parameter
rotations remain admissible when their skew-adjoint generators are added. -/
theorem rotation_add_mem_closed_submonoid (G : Submonoid (CMatrix I I))
    (hG : IsClosed (G : Set (CMatrix I I))) (X Y : CMatrix I I)
    (hX : star X = -X) (hY : star Y = -Y)
    (hGX : ∀ t : ℝ, exp ((t : ℂ) • X) ∈ G) (hGY : ∀ t : ℝ, exp ((t : ℂ) • Y) ∈ G) :
    ∀ t : ℝ, exp ((t : ℂ) • (X + Y)) ∈ G := by
  intro t
  have hx : star ((t : ℂ) • X) = -((t : ℂ) • X) := by simp [hX]
  have hy : star ((t : ℂ) • Y) = -((t : ℂ) • Y) := by simp [hY]
  rw [smul_add]
  apply hG.mem_of_tendsto (unitary_rotation_product_limit _ _ hx hy)
  refine Eventually.of_forall fun n => G.pow_mem (G.mul_mem ?_ ?_) n
  · simpa only [smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      using hGX ((n : ℝ)⁻¹ * t)
  · simpa only [smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      using hGY ((n : ℝ)⁻¹ * t)

/-- Every finite-dimensional unitary is the exponential of a skew-adjoint
matrix. The argument function need only be continuous on its finite spectrum. -/
theorem matrix_unitary_exponential (U : Matrix.unitaryGroup I ℂ) :
    ∃ X : CMatrix I I, star X = -X ∧ exp X = U.val := by
  letI : CStarAlgebra (CMatrix I I) := {}
  let A : CMatrix I I := U.val
  have hU : A ∈ unitary (CMatrix I I) := U.property
  have hA : IsStarNormal A := (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU).1
  have harg : ContinuousOn Complex.arg (spectrum ℂ A) :=
    A.finite_spectrum.continuousOn _
  let H := cfc (fun z : ℂ => (z.arg : ℂ)) A
  have hs : IsSelfAdjoint H := IsSelfAdjoint.cfc_arg A
  refine ⟨Complex.I • H, ?_, ?_⟩
  · simp [star_smul, hs.star_eq]
  · change exp (Complex.I • cfc (fun z : ℂ => (z.arg : ℂ)) A) = A
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ A]
    refine cfc_congr fun z hz => ?_
    have hn : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hU hz
    have hlog : Complex.I * z.arg = Complex.log z :=
      Complex.ext (by simp [Complex.log_re, hn]) (by simp [Complex.log_im])
    have hz0 : z ≠ 0 := by intro h; simp [h] at hn
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log hz0

#print axioms unitary_rotation_product_limit
#print axioms rotation_add_mem_closed_submonoid
#print axioms matrix_unitary_exponential

end SixBirdsBH.Replica.Scrambling
