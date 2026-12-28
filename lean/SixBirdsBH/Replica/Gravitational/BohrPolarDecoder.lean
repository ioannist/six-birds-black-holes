import SixBirdsBH.Recovery.QuantumChannel
import SixBirdsBH.Replica.Scrambling.Frames
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Radiation-only polar decoding of the ground column, including the
trace-preserving action off the range of the polar frame. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Replica.Scrambling
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal

namespace SixBirdsBH.Replica.Gravitational

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

def bohrRectangularPolarFrame (A : Matrix R I ℂ) : Matrix R I ℂ :=
  A * (CFC.sqrt (Aᴴ * A))⁻¹

theorem bohr_rectangular_polar (A : Matrix R I ℂ) (hA : (Aᴴ * A).PosDef) :
    IsEncoding (bohrRectangularPolarFrame A) ∧
      (bohrRectangularPolarFrame A)ᴴ * A = CFC.sqrt (Aᴴ * A) := by
  let S := CFC.sqrt (Aᴴ * A)
  have hSpos : S.PosDef := (hA.isStrictlyPositive.sqrt).posDef
  have hS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSpos.isUnit
  have hH : (S⁻¹)ᴴ = S⁻¹ := hSpos.isHermitian.inv.eq
  have hs : S * S = Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  change IsEncoding (A * S⁻¹) ∧ (A * S⁻¹)ᴴ * A = S
  constructor
  · apply normalizedFrame_isEncoding A S⁻¹ hH
    change S⁻¹ * (Aᴴ * A) * S⁻¹ = 1
    rw [← hs, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hS,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hS]
  · rw [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc, ← hs,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul]

def bohrPolarDecoderOperations (W : Matrix R I ℂ) (reset : I) : Option R → Matrix I R ℂ
  | none => Wᴴ
  | some r => Matrix.single reset r (1 : ℂ) * (1 - W * Wᴴ)

theorem bohr_polar_decoder_complete (W : Matrix R I ℂ) (reset : I) (hW : IsEncoding W) :
    ∑ k, (bohrPolarDecoderOperations W reset k)ᴴ * bohrPolarDecoderOperations W reset k = 1 := by
  let P := W * Wᴴ
  let F := 1 - P
  have hPstar : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hF : Fᴴ = F := by simp [F, hPstar]
  have hP : P * P = P := by
    change (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W Wᴴ, show Wᴴ * W = 1 from hW, Matrix.one_mul]
  have hFF : F * F = F := by dsimp [F]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, hP, sub_self, sub_zero]
  have hsingle (r : R) :
      ((Matrix.single reset r (1 : ℂ) * F)ᴴ * (Matrix.single reset r (1 : ℂ) * F)) =
        F * (Matrix.single r r (1 : ℂ)) * F := by
    rw [Matrix.conjTranspose_mul, hF, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc (F * Matrix.single r reset (1 : ℂ)),
      Matrix.mul_assoc F (Matrix.single r reset (1 : ℂ)) (Matrix.single reset r (1 : ℂ)),
      Matrix.single_mul_single_same, mul_one]
  rw [Fintype.sum_option]
  change (Wᴴ)ᴴ * Wᴴ + ∑ r : R, (Matrix.single reset r (1 : ℂ) * F)ᴴ *
    (Matrix.single reset r (1 : ℂ) * F) = 1
  simp_rw [hsingle]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one, hFF,
    Matrix.conjTranspose_conjTranspose]
  change P + (1 - P) = 1
  abel

/-- This channel uses the polar left inverse on its successful subspace.
Each orthogonal input component has a finite reset Kraus operator. -/
def bohrPolarDecoder (A : Matrix R I ℂ) (hA : (Aᴴ * A).PosDef) (reset : I) :
    KrausFamily R I (Option R) where
  op := bohrPolarDecoderOperations (bohrRectangularPolarFrame A) reset
  complete := bohr_polar_decoder_complete _ reset (bohr_rectangular_polar A hA).1

theorem bohr_polar_decoder_ground_branch (A : Matrix R I ℂ) (hA : (Aᴴ * A).PosDef) (reset : I) :
    (bohrPolarDecoder A hA reset).op none * A = CFC.sqrt (Aᴴ * A) :=
  (bohr_rectangular_polar A hA).2

def bohrRadiationBranch (V : Matrix (R × I) I ℂ) (j : I) : Matrix R I ℂ :=
  fun r i => V (r, j) i

omit [DecidableEq I] [DecidableEq R] in
theorem bohr_radiation_branch_completeness (V : Matrix (R × I) I ℂ) :
    ∑ j, (bohrRadiationBranch V j)ᴴ * bohrRadiationBranch V j = Vᴴ * V := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bohrRadiationBranch, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq R] in
theorem bohr_polar_ground_gram_bounds (A : Matrix R I ℂ) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hlo : (1 - η) • (1 : Matrix I I ℂ) ≤ Aᴴ * A) (hhi : Aᴴ * A ≤ 1) :
    let S := CFC.sqrt (Aᴴ * A)
    (Aᴴ * A).PosDef ∧ ‖S‖ ≤ 1 ∧ ‖1 - S‖ ≤ 1 - Real.sqrt (1 - η) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let G := Aᴴ * A
  let S := CFC.sqrt G
  let c : ℝ≥0 := ⟨1 - η, sub_nonneg.mpr hη₁.le⟩
  have hlopos : ((1 - η) • (1 : Matrix I I ℂ)).PosDef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    apply Matrix.PosDef.diagonal
    intro i
    change 0 < (1 - η) • (1 : ℂ)
    rw [Complex.real_smul, mul_one]
    exact_mod_cast sub_pos.mpr hη₁
  have hG : G.PosDef := (hlopos.isStrictlyPositive.of_le hlo).posDef
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg G
  have hSupper : S ≤ 1 := by simpa [S] using (CFC.sqrt_le_sqrt G 1 hhi)
  have hSlo : Real.sqrt (1 - η) • (1 : Matrix I I ℂ) ≤ S := by
    have hC : (algebraMap ℝ≥0 (Matrix I I ℂ) c) = (1 - η) • (1 : Matrix I I ℂ) := by
      rw [IsScalarTower.algebraMap_apply ℝ≥0 ℝ, Algebra.algebraMap_eq_smul_one]
      rfl
    have hroot :
        (algebraMap ℝ≥0 (Matrix I I ℂ) (NNReal.sqrt c)) =
          Real.sqrt (1 - η) • (1 : Matrix I I ℂ) := by
      rw [IsScalarTower.algebraMap_apply ℝ≥0 ℝ, Algebra.algebraMap_eq_smul_one]
      change (NNReal.sqrt c : ℝ) • (1 : Matrix I I ℂ) = Real.sqrt (1 - η) • 1
      rw [Real.coe_sqrt]
      rfl
    have h := CFC.sqrt_le_sqrt (algebraMap ℝ≥0 (Matrix I I ℂ) c) G (hC.symm ▸ hlo)
    rwa [CFC.sqrt_algebraMap, hroot] at h
  have hd : 0 ≤ 1 - Real.sqrt (1 - η) := by
    exact sub_nonneg.mpr (by simpa using Real.sqrt_le_sqrt (show 1 - η ≤ 1 by linarith))
  refine ⟨hG, (CStarAlgebra.norm_le_iff_le_algebraMap S zero_le_one hS0).mpr (by simpa), ?_⟩
  apply (CStarAlgebra.norm_le_iff_le_algebraMap (1 - S) hd (sub_nonneg.mpr hSupper)).mpr
  rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
  exact sub_le_sub_left hSlo 1

#print axioms bohr_rectangular_polar
#print axioms bohr_polar_decoder_complete
#print axioms bohr_polar_decoder_ground_branch
#print axioms bohr_radiation_branch_completeness
#print axioms bohr_polar_ground_gram_bounds

end SixBirdsBH.Replica.Gravitational
