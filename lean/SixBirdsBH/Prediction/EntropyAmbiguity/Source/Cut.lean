import SixBirdsBH.Prediction.EntropyAmbiguity.Source.BellCut

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

theorem partial_trace_add (A B : CMatrix (I×J) (I×J)) :
    partialTraceRight (A+B)=partialTraceRight A+partialTraceRight B := by
  ext i j
  simp [partialTraceRight,Matrix.add_apply,Finset.sum_add_distrib]

theorem partial_trace_smul (c : ℂ) (A : CMatrix (I×J) (I×J)) :
    partialTraceRight (c • A)=c • partialTraceRight A := by
  ext i j
  simp [partialTraceRight,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem cat_marginal_matrix (a c : I) (b d : J) (h : (a,b)≠(c,d)) :
    ((catDensity (a,b) (c,d) h).marginalRight).matrix =
      (1/2 : ℂ) • (cross a a + (if b=d then cross a c else 0) +
        (if d=b then cross c a else 0) + cross c c) := by
  change partialTraceRight (catDensity (a,b) (c,d) h).matrix = _
  rw [catDensity_matrix,partial_trace_smul]
  simp only [partial_trace_add,trace_cross_product,ite_true]

theorem cat_marginal_trace (a c : I) (b d : J) (h : (a,b)≠(c,d)) :
    Matrix.trace (((catDensity (a,b) (c,d) h).marginalRight).matrix *
      ((catDensity (a,b) (c,d) h).marginalRight).matrix) =
        if a=c ∨ b=d then (1 : ℂ) else 1/2 := by
  rw [cat_marginal_matrix]
  by_cases ha : a=c
  · subst c
    have hb : b≠d := fun he => h (by rw [he])
    simp [hb,Ne.symm hb,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      cross_mul,trace_cross,Matrix.trace_add,Matrix.trace_smul,smul_smul]
    norm_num
  · by_cases hb : b=d
    · subst d
      simp [ha,Ne.symm ha,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
        cross_mul,trace_cross,Matrix.trace_add,Matrix.trace_smul,smul_smul]
      norm_num
    · simp [ha,Ne.symm ha,hb,Ne.symm hb,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
        cross_mul,trace_cross,Matrix.trace_add,Matrix.trace_smul,smul_smul]
      norm_num

theorem cat_marginal_purity (a c : I) (b d : J) (h : (a,b)≠(c,d)) :
    purity (catDensity (a,b) (c,d) h).marginalRight = if a=c ∨ b=d then 1 else 1/2 := by
  unfold purity
  rw [cat_marginal_trace]
  split_ifs <;> norm_num

theorem cat_reindex (a b : K) (h : a≠b) (e : K≃I) :
    (catDensity a b h).reindex e=catDensity (e a) (e b) (e.injective.ne h) := by
  apply density_ext
  ext i j
  simp [catDensity,Density.reindex,Density.pure,Matrix.vecMulVec_apply,catKet,Equiv.symm_apply_eq]

theorem cat_cut_purity (a b : K) (h : a≠b) (cut : K≃I×J) :
    purity (((catDensity a b h).reindex cut).marginalRight) =
      if (cut a).1=(cut b).1 ∨ (cut a).2=(cut b).2 then 1 else 1/2 := by
  rw [cat_reindex]
  exact cat_marginal_purity _ _ _ _ _

theorem cat_cut_entropy (a b : K) (h : a≠b) (cut : K≃I×J) :
    renyiTwoBits (((catDensity a b h).reindex cut).marginalRight) =
      if (cut a).1=(cut b).1 ∨ (cut a).2=(cut b).2 then 0 else 1 := by
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity (((catDensity a b h).reindex cut).marginalRight)) / Real.log 2 = _
  rw [cat_cut_purity]
  split_ifs
  · simp
  · have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [show (1/2 : ℝ)=(2 : ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]
    exact div_self hl

#print axioms cat_marginal_matrix
#print axioms cat_marginal_trace
#print axioms cat_marginal_purity
#print axioms cat_reindex
#print axioms cat_cut_purity
#print axioms cat_cut_entropy
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
