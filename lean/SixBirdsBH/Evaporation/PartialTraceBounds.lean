import SixBirdsBH.Evaporation.EntropyBounds

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem normSq_sum_le_card {J : Type*} [Fintype J] (v : J → ℂ) :
    Complex.normSq (∑ j, v j) ≤ (Fintype.card J : ℝ) * ∑ j, Complex.normSq (v j) := by
  have hr := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => (v j).re)
  have hi := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => (v j).im)
  simp only [Finset.card_univ] at hr hi
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    ← sq, Finset.sum_add_distrib, mul_add]
  linarith

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial trace has squared Hilbert--Schmidt norm at most the traced
dimension times the original squared norm. This holds for every matrix. -/
theorem partialTrace_frobenius_le (A : CMatrix (I × J) (I × J)) :
    frobeniusSq (partialTraceRight A) ≤ (Fintype.card J : ℝ) * frobeniusSq A := by
  have hd : (∑ i, ∑ k, ∑ j, Complex.normSq (A (i,j) (k,j))) ≤ frobeniusSq A := by
    calc
      _ ≤ ∑ i, ∑ k, ∑ j, ∑ l, Complex.normSq (A (i,j) (k,l)) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro k _
        apply Finset.sum_le_sum; intro j _
        exact Finset.single_le_sum
          (fun l _ => Complex.normSq_nonneg (A (i,j) (k,l))) (Finset.mem_univ j)
      _ = frobeniusSq A := by
        simp only [frobeniusSq, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
  calc
    _ ≤ ∑ i, ∑ k, (Fintype.card J : ℝ) * ∑ j, Complex.normSq (A (i,j) (k,j)) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro k _
      exact normSq_sum_le_card _
    _ = (Fintype.card J : ℝ) * (∑ i, ∑ k, ∑ j, Complex.normSq (A (i,j) (k,j))) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem partialTrace_purity_le (ρ : Density (I × J)) :
    purity ρ.marginalRight ≤ (Fintype.card J : ℝ) * purity ρ := by
  change matrixPurity (partialTraceRight ρ.matrix) ≤ _ * matrixPurity ρ.matrix
  have hm : (partialTraceRight ρ.matrix).IsHermitian := ρ.marginalRight.positive.isHermitian
  rw [← frobeniusSq_hermitian _ ρ.positive.isHermitian,
    ← frobeniusSq_hermitian _ hm]
  exact partialTrace_frobenius_le ρ.matrix

variable [DecidableEq I] [DecidableEq J]

/-- Tracing d dimensions lowers Rényi-2 entropy by at most log2 d.
No stabilizer hypothesis is used. -/
theorem partialTrace_renyiTwoBits_ge (ρ : Density (I × J))
    (hd : 0 < Fintype.card J) :
    renyiTwoBits ρ - Real.log (Fintype.card J) / Real.log 2 ≤
      renyiTwoBits ρ.marginalRight := by
  have hd' : (0 : ℝ) < Fintype.card J := by exact_mod_cast hd
  have hlog := Real.log_le_log (purity_pos ρ.marginalRight) (partialTrace_purity_le ρ)
  rw [Real.log_mul (ne_of_gt hd') (ne_of_gt (purity_pos ρ))] at hlog
  rw [renyiTwoBits_eq_purity, renyiTwoBits_eq_purity]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  simp only [purity] at hlog
  linarith

end SixBirdsBH.Evaporation
