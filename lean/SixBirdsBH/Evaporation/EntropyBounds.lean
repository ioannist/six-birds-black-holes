import SixBirdsBH.Evaporation.PauliSpectral
import SixBirdsQGGR.Foundation.Frobenius
import SixBirdsQGGR.Tensors.CutReduction

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {I : Type*} [Fintype I] [DecidableEq I]

def purity (ρ : Density I) : ℝ := (Matrix.trace (ρ.matrix*ρ.matrix)).re

theorem purity_spectral (ρ : Density I) :
    purity ρ = ∑ i, (ρ.positive.isHermitian.eigenvalues i)^2 := by
  rw [purity, ← powerMoment_two_eq_purity,
    powerMoment_spectral 2 ρ.matrix ρ.positive.isHermitian]
  simp only [Real.rpow_two]

theorem purity_pos (ρ : Density I) : 0 < purity ρ := by
  rw [purity, ← powerMoment_two_eq_purity]
  exact powerMoment_pos 2 ρ

theorem purity_le_one (ρ : Density I) : purity ρ ≤ 1 := by
  rw [purity_spectral, ← density_eigenvalues_sum_one ρ]
  apply Finset.sum_le_sum
  intro i _
  have hi := density_eigenvalues_mem_unit ρ i
  nlinarith

theorem one_le_card_mul_purity (ρ : Density I) :
    1 ≤ (Fintype.card I : ℝ) * purity ρ := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := ρ.positive.isHermitian.eigenvalues)
  simpa only [Finset.card_univ, density_eigenvalues_sum_one ρ, one_pow, ← purity_spectral ρ] using h

theorem density_card_pos (ρ : Density I) : 0 < (Fintype.card I : ℝ) := by
  have h := one_le_card_mul_purity ρ
  have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
  by_contra hh
  have hz : (Fintype.card I : ℝ) = 0 := le_antisymm (le_of_not_gt hh) hn
  norm_num [hz] at h

theorem inv_card_le_purity (ρ : Density I) : (Fintype.card I : ℝ)⁻¹ ≤ purity ρ := by
  rw [← one_div]
  apply (div_le_iff₀ (density_card_pos ρ)).mpr
  simpa [mul_comm] using one_le_card_mul_purity ρ

theorem renyiTwoBits_nonneg (ρ : Density I) : 0 ≤ renyiTwoBits ρ := by
  rw [renyiTwoBits_eq_purity]
  apply div_nonneg
  · exact neg_nonneg.mpr (Real.log_nonpos (le_of_lt (purity_pos ρ)) (purity_le_one ρ))
  · exact le_of_lt (Real.log_pos (by norm_num))

/-- Every actual finite density has Rényi-2 entropy at most log2 of the
Hilbert dimension. No stabilizer-spectrum or supplied-entropy hypothesis. -/
theorem renyiTwoBits_le_log_card (ρ : Density I) :
    renyiTwoBits ρ ≤ Real.log (Fintype.card I) / Real.log 2 := by
  rw [renyiTwoBits_eq_purity]
  apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  change -Real.log (purity ρ) ≤ Real.log (Fintype.card I)
  have hlog := Real.log_le_log (inv_pos.mpr (density_card_pos ρ)) (inv_card_le_purity ρ)
  rw [Real.log_inv] at hlog
  linarith

/-- In the actual n-qubit function basis, the dimension bound is n bits. -/
theorem renyiTwoBits_le_qubits {W : Type*} [Fintype W] [DecidableEq W]
    (ρ : Density (Basis W)) : renyiTwoBits ρ ≤ Fintype.card W := by
  have h := renyiTwoBits_le_log_card ρ
  have hdim : Fintype.card (Basis W) = 2 ^ Fintype.card W := by simp [Basis, Qubit]
  rw [hdim, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simpa [hlog] using h

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- For an actual pure bipartite matrix, tracing either side gives the same
purity. The source hypothesis is full state factorization, not entropy equality. -/
theorem pure_marginal_purity (ρ : Density (I × J)) (Z : CMatrix I J)
    (hpure : ρ.matrix = IsometricCut.pureMatrix Z) :
    purity ρ.marginalRight = purity (ρ.reindex (Equiv.prodComm I J)).marginalRight := by
  have hswap : (ρ.reindex (Equiv.prodComm I J)).matrix =
      IsometricCut.pureMatrix Z.transpose := by
    change ρ.matrix.submatrix Prod.swap Prod.swap = _
    rw [hpure]
    rfl
  change matrixPurity (partialTraceRight ρ.matrix) =
    matrixPurity (partialTraceRight (ρ.reindex (Equiv.prodComm I J)).matrix)
  rw [hpure, hswap, IsometricCut.partialTrace_pureMatrix, IsometricCut.partialTrace_pureMatrix]
  exact pure_complement_purity Z

theorem pure_marginal_renyiTwoBits (ρ : Density (I × J)) (Z : CMatrix I J)
    (hpure : ρ.matrix = IsometricCut.pureMatrix Z) :
    renyiTwoBits ρ.marginalRight = renyiTwoBits (ρ.reindex (Equiv.prodComm I J)).marginalRight := by
  rw [renyiTwoBits_eq_purity, renyiTwoBits_eq_purity]
  exact congrArg (fun x : ℝ => -Real.log x / Real.log 2) (pure_marginal_purity ρ Z hpure)

/-- Complementary entropy bound in a qubit cut. Applying B=hole or
B=hole+Ref gives the classical or conditioned quantum shift respectively. -/
theorem pure_marginal_le_complement_qubits {R B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (ρ : Density (Basis R × Basis B)) (Z : CMatrix (Basis R) (Basis B))
    (hpure : ρ.matrix = IsometricCut.pureMatrix Z) :
    renyiTwoBits ρ.marginalRight ≤ Fintype.card B := by
  rw [pure_marginal_renyiTwoBits ρ Z hpure]
  exact renyiTwoBits_le_qubits (ρ.reindex (Equiv.prodComm _ _)).marginalRight

end SixBirdsBH.Evaporation
