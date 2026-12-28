import SixBirdsBH.Replica.Scrambling.HaarCutPurity
import SixBirdsBH.Replica.Scrambling.MomentChannels
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The selected word's purity error uses the operator norm of the
literal cut-swap observable, without a Hilbert-space dimension loss. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeMomentPurity

private def leftCopySwap (A B : Type*) : Equiv.Perm ((A × B) × (A × B)) where
  toFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem perm_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (M : CMatrix I I) (i j : I) :
    (σ.permMatrix ℂ * M) i j = M (σ i) j := by
  change ((σ.toPEquiv.toMatrix : CMatrix I I) * M) i j = _
  rw [PEquiv.toMatrix_mul_apply,Equiv.toPEquiv_apply]

private theorem partial_trace_swap {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : CMatrix (A × B) (A × B)) :
    Matrix.trace ((leftCopySwap A B).permMatrix ℂ * (M ⊗ₖ M)) =
      Matrix.trace (partialTraceRight M * partialTraceRight M) := by
  simp only [Matrix.trace,Matrix.diag_apply,perm_mul_apply,Matrix.kroneckerMap_apply,
    leftCopySwap,Equiv.coe_fn_mk,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,partialTraceRight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm (M (j,b) (i,b)) (M (i,a) (j,a))

private def cutCopySwap {I A B : Type*} (e : I ≃ A × B) : Equiv.Perm (I × I) :=
  (e.prodCongr e).trans ((leftCopySwap A B).trans (e.prodCongr e).symm)

private theorem cut_copy_swap_trace {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : I ≃ A × B) (M : CMatrix I I) :
    Matrix.trace ((cutCopySwap e).permMatrix ℂ * (M ⊗ₖ M)) =
      Matrix.trace (partialTraceRight (relocate e M) * partialTraceRight (relocate e M)) := by
  rw [← partial_trace_swap (relocate e M)]
  simp only [Matrix.trace,Matrix.diag_apply,perm_mul_apply,Matrix.kroneckerMap_apply]
  let g (p : (A × B) × (A × B)) := (relocate e M) ((leftCopySwap A B) p).1 p.1 *
    (relocate e M) ((leftCopySwap A B) p).2 p.2
  change _ = ∑ p, g p
  rw [← (e.prodCongr e).sum_comp g]
  apply Finset.sum_congr rfl
  intro p _
  simp [g,cutCopySwap,relocate]

variable {W R H : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

private abbrev UnitarySource (W : Type*) [Fintype W] [DecidableEq W] := Matrix.unitaryGroup (Basis W) ℂ

local instance : MeasurableSpace (CMatrix (Basis W) (Basis W)) := borel _
local instance : BorelSpace (CMatrix (Basis W) (Basis W)) := ⟨rfl⟩
local instance : CompactSpace (UnitarySource W) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar

def encodedCutPurity (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (U : UnitarySource W) : ℝ :=
  purity (((ρ.encode U.val U.property.1).reindex (cutBasisEquiv cut)).marginalRight)

private theorem encoded_cut_purity_trace (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (U : UnitarySource W) :
    encodedCutPurity cut ρ U =
      (Matrix.trace ((cutCopySwap (cutBasisEquiv cut)).permMatrix ℂ *
        ((U.val ⊗ₖ U.val) * (ρ.matrix ⊗ₖ ρ.matrix) * (U.val ⊗ₖ U.val)ᴴ))).re := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    cut_copy_swap_trace]
  rfl

private theorem encoded_cut_purity_continuous (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) :
    Continuous (encodedCutPurity cut ρ) := by
  rw [show encodedCutPurity cut ρ = _ from funext (encoded_cut_purity_trace cut ρ)]
  have hU : Continuous (fun U : UnitarySource W => U.val ⊗ₖ U.val) := by
    apply continuous_matrix
    intro p q
    exact (continuous_subtype_val.matrix_elem p.1 q.1).mul (continuous_subtype_val.matrix_elem p.2 q.2)
  let tr := (Matrix.traceLinearMap (Basis W × Basis W) ℝ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp (tr.continuous.comp
    (continuous_const.mul ((hU.mul continuous_const).mul hU.matrix_conjTranspose)))

/-- Pointwise upper perturbation of the exact native cut purity under
phase-aligned operator-norm approximation. -/
theorem selected_cut_purity_pointwise_bound (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (U V : UnitarySource W) {η : ℝ} (close : phaseClose η V.val U.val) :
    encodedCutPurity cut ρ V ≤ encodedCutPurity cut ρ U + 4*η := by
  obtain ⟨z,hz,hclose⟩ := close
  let S := (cutCopySwap (cutBasisEquiv cut)).permMatrix ℂ
  let X := ρ.matrix ⊗ₖ ρ.matrix
  let f (P : UnitarySource W) := (P.val ⊗ₖ P.val) * X * (P.val ⊗ₖ P.val)ᴴ
  have htr : traceNorm X = 1 := by
    change traceNorm (ρ.tensor ρ).matrix = 1
    rw [traceNorm,CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (ρ.tensor ρ).positive),
      (ρ.tensor ρ).trace_one]
    rfl
  have hdiff := twoCopyConjugation_difference_bound U V X z hz hclose.le
  rw [htr,mul_one] at hdiff
  have h : (Matrix.trace (S*f V)).re - (Matrix.trace (S*f U)).re ≤ 4*η := by
    rw [← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub]
    exact ((trace_pair_le_traceNorm S (f V-f U)).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all _) (Matrix.permMatrix_l2_opNorm_le _))).trans hdiff
  rw [encoded_cut_purity_trace,encoded_cut_purity_trace]
  change (Matrix.trace (S*f V)).re ≤ (Matrix.trace (S*f U)).re + 4*η
  linarith

/-- The mean cut-purity estimate on the actual finite native selector,
with the same retained Haar input for the native and Haar readouts. -/
theorem selected_cut_purity_mean_bound [Nonempty W] (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 0 < r) (hρ : purity ρ = 1/r) (V : UnitarySource W → UnitarySource W)
    (hV : Measurable V) {η : ℝ} (close : ∀ U, phaseClose η (V U).val U.val) :
    (∫ U, encodedCutPurity cut ρ (V U) ∂(frameHaar (I := Basis W))) ≤
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r + 4*η := by
  let μ := frameHaar (I := Basis W)
  let f := encodedCutPurity cut ρ
  have hc : Continuous f := encoded_cut_purity_continuous cut ρ
  have hf : Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVint : Integrable (fun U => f (V U)) μ := by
    refine Integrable.of_bound (hc.measurable.comp hV).aestronglyMeasurable 1 (ae_of_all _ (fun U => ?_))
    change ‖purity (((ρ.encode (V U).val (V U).property.1).reindex
      (cutBasisEquiv cut)).marginalRight)‖ ≤ 1
    rw [Real.norm_of_nonneg (purity_pos _).le]
    exact purity_le_one _
  calc
    _ ≤ ∫ U, f U + 4*η ∂μ :=
      integral_mono hVint (hf.add (integrable_const (4*η)))
        (fun U => selected_cut_purity_pointwise_bound cut ρ U (V U) (close U))
    _ = _ := by
      rw [integral_add hf (integrable_const (4*η)),integral_const,probReal_univ,one_smul]
      congr 1
      exact haar_cut_rankr_purity_mean cut ρ r hr hρ

/-- At input purity one half this is the second moment of the defect from
reference independence, written using the two physical marginal purities. -/
def encodedDecouplingEnergy (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (U : UnitarySource W) : ℝ :=
  encodedCutPurity cut ρ U - (1/2)*encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ U

omit [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H] in
private theorem cut_swap_comm (cut : W ≃ R ⊕ H) :
    (cutCopySwap (cutBasisEquiv (cut.trans (Equiv.sumComm R H)))).permMatrix ℂ =
      (cutCopySwap (cutBasisEquiv cut)).permMatrix ℂ * fullSwapMatrix := by
  have he : cutBasisEquiv (cut.trans (Equiv.sumComm R H)) =
      (cutBasisEquiv cut).trans (Equiv.prodComm _ _) := by
    ext x <;> rfl
  have hop (p : Basis W × Basis W) :
      cutCopySwap ((cutBasisEquiv cut).trans (Equiv.prodComm _ _)) p =
        (cutCopySwap (cutBasisEquiv cut) p).swap := by
    rcases p with ⟨i,j⟩
    rfl
  rw [he]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [mul_fullSwapMatrix_apply]
  simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,hop,Prod.swap_eq_iff_eq_swap]

private theorem full_swap_isometry {I : Type*} [Fintype I] [DecidableEq I] :
    (fullSwapMatrix (I:=I))ᴴ * fullSwapMatrix = 1 := by
  rw [fullSwapMatrix_hermitian]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [fullSwapMatrix_mul_apply,fullSwapMatrix,Matrix.one_apply,and_comm]

private theorem full_swap_self_mul {I : Type*} [Fintype I] [DecidableEq I] :
    fullSwapMatrix (I:=I) * fullSwapMatrix = 1 := by
  simpa only [fullSwapMatrix_hermitian] using (full_swap_isometry (I:=I))

set_option maxHeartbeats 800000 in
private theorem centered_swap_traceNorm (ρ : Density (Basis W)) :
    traceNorm (fullSwapMatrix * (ρ.matrix ⊗ₖ ρ.matrix) - (1/2 : ℝ) • (ρ.matrix ⊗ₖ ρ.matrix)) ≤
      1 - (1/2)*purity ρ := by
  let S : CMatrix (Basis W × Basis W) (Basis W × Basis W) := fullSwapMatrix
  let X := ρ.matrix ⊗ₖ ρ.matrix
  let Y := X - (1/2 : ℝ) • (S*X)
  have hS : Sᴴ = S := fullSwapMatrix_hermitian
  have hs : S*S = 1 := full_swap_self_mul
  have hSX : S*X = X*S := fullSwapMatrix_commutes ρ.matrix
  have hY : Y.PosSemidef := by
    have hX : X.PosSemidef := (ρ.tensor ρ).positive
    have h := (hX.smul (by norm_num : (0:ℝ) ≤ 1/2)).add
      ((hX.conjTranspose_mul_mul_same (1-S)).smul (by norm_num : (0:ℝ) ≤ 1/4))
    change Y.PosSemidef
    convert h using 1
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← hSX, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S X, hs, Matrix.one_mul]
    module
  have hSY : S*Y = S*X - (1/2 : ℝ) • X := by
    change S*(X-(1/2:ℝ) • (S*X)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc S S X, hs, Matrix.one_mul]
  let U : Matrix.unitaryGroup (Basis W × Basis W) ℂ :=
    ⟨S, Matrix.mem_unitaryGroup_iff'.mpr full_swap_isometry⟩
  change traceNorm (S*X - (1/2 : ℝ) • X) ≤ _
  rw [← hSY]
  calc
    _ ≤ ‖S‖ * traceNorm Y := traceNorm_mul_left S Y
    _ ≤ traceNorm Y := mul_le_of_le_one_left (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one U)
    _ = _ := by
      rw [traceNorm,CFC.abs_of_nonneg Y (Matrix.nonneg_iff_posSemidef.mpr hY)]
      change (Matrix.trace (X-(1/2:ℝ) • (S*X))).re = _
      rw [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re]
      have hx : X.trace = 1 := (ρ.tensor ρ).trace_one
      rw [hx, fullSwap_trace_pair]
      simp [purity,Complex.real_smul]

set_option maxHeartbeats 800000 in
private theorem encoded_decoupling_trace (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (U : UnitarySource W) :
    encodedDecouplingEnergy cut ρ U =
      (Matrix.trace ((cutCopySwap (cutBasisEquiv (cut.trans (Equiv.sumComm R H)))).permMatrix ℂ *
        ((U.val ⊗ₖ U.val) *
          (fullSwapMatrix * (ρ.matrix ⊗ₖ ρ.matrix) - (1/2 : ℝ) • (ρ.matrix ⊗ₖ ρ.matrix)) *
          (U.val ⊗ₖ U.val)ᴴ))).re := by
  let P := U.val ⊗ₖ U.val
  let X := ρ.matrix ⊗ₖ ρ.matrix
  let S := (cutCopySwap (cutBasisEquiv (cut.trans (Equiv.sumComm R H)))).permMatrix ℂ
  let T := (cutCopySwap (cutBasisEquiv cut)).permMatrix ℂ
  have hp : fullSwapMatrix * P = P * fullSwapMatrix := fullSwapMatrix_commutes U.val
  have hS : S = T*fullSwapMatrix := cut_swap_comm cut
  have hT : S*fullSwapMatrix = T := by
    rw [hS,Matrix.mul_assoc,full_swap_self_mul,Matrix.mul_one]
  rw [encodedDecouplingEnergy,encoded_cut_purity_trace,encoded_cut_purity_trace]
  change (Matrix.trace (T * (P*X*Pᴴ))).re - 1/2*(Matrix.trace (S*(P*X*Pᴴ))).re =
    (Matrix.trace (S*(P*(fullSwapMatrix*X-(1/2:ℝ) • X)*Pᴴ))).re
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  congr 2
  simp only [← Matrix.mul_assoc, ← hp, hT]

/-- The centered two-copy input pays three quarters of the selector's
full moment error on the actual rank-two physical preparation. -/
theorem selected_decoupling_energy_mean [Nonempty W] (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (hρ : purity ρ = 1/2) (V : UnitarySource W → UnitarySource W) (hV : Measurable V)
    {η : ℝ} (close : ∀ U, phaseClose η (V U).val U.val) :
    (∫ U, encodedDecouplingEnergy cut ρ (V U) ∂(frameHaar (I:=Basis W))) ≤
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) 2 -
      (1/2)*invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 + 3*η := by
  let μ := frameHaar (I:=Basis W)
  let f := encodedCutPurity cut ρ
  let g := encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ
  have hf : Continuous f := encoded_cut_purity_continuous cut ρ
  have hg : Continuous g := encoded_cut_purity_continuous _ ρ
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K := fullSwapMatrix * (ρ.matrix ⊗ₖ ρ.matrix) - (1/2:ℝ) • (ρ.matrix ⊗ₖ ρ.matrix)
  let S := (cutCopySwap (cutBasisEquiv (cut.trans (Equiv.sumComm R H)))).permMatrix ℂ
  let act (U : UnitarySource W) := (U.val ⊗ₖ U.val)*K*(U.val ⊗ₖ U.val)ᴴ
  have hk : traceNorm K ≤ 3/4 := by
    have hx := centered_swap_traceNorm ρ
    rw [hρ] at hx
    exact hx.trans (by norm_num)
  have hpoint (U : UnitarySource W) : encodedDecouplingEnergy cut ρ (V U) ≤
      encodedDecouplingEnergy cut ρ U + 3*η := by
    obtain ⟨z,hz,hclose⟩ := close U
    have hη : 0 ≤ η := (norm_nonneg _).trans hclose.le
    have hd := twoCopyConjugation_difference_bound U (V U) K z hz hclose.le
    have ht : (Matrix.trace (S*act (V U))).re - (Matrix.trace (S*act U)).re ≤ 3*η := by
      rw [← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub]
      calc
        _ ≤ ‖S‖ * traceNorm (act (V U)-act U) := trace_pair_le_traceNorm _ _
        _ ≤ traceNorm (act (V U)-act U) :=
          mul_le_of_le_one_left (traceNorm_nonneg_all _) (Matrix.permMatrix_l2_opNorm_le _)
        _ ≤ 4*η*traceNorm K := hd
        _ ≤ 3*η := by linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ 4*η by positivity)]
    rw [encoded_decoupling_trace,encoded_decoupling_trace]
    exact sub_le_iff_le_add'.mp ht
  have hi (cut : W ≃ R ⊕ H) : Integrable (fun U => encodedCutPurity cut ρ (V U)) μ := by
    refine Integrable.of_bound ((encoded_cut_purity_continuous cut ρ).measurable.comp hV).aestronglyMeasurable
      1 (ae_of_all _ (fun U => ?_))
    unfold encodedCutPurity
    rw [Real.norm_of_nonneg (purity_pos _).le]
    exact purity_le_one _
  have hj : Integrable (fun U => encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ (V U)) μ := by
    refine Integrable.of_bound (hg.measurable.comp hV).aestronglyMeasurable 1 (ae_of_all _ (fun U => ?_))
    unfold encodedCutPurity
    rw [Real.norm_of_nonneg (purity_pos _).le]
    exact purity_le_one _
  calc
    _ ≤ ∫ U, encodedDecouplingEnergy cut ρ U + 3*η ∂μ :=
      integral_mono ((hi cut).sub (hj.const_mul _)) ((hfi.sub (hgi.const_mul _)).add (integrable_const _)) hpoint
    _ = _ := by
      change (∫ U, (f U - (1/2)*g U) + 3*η ∂μ) = _
      have hfg : Integrable (fun U => f U - (1/2)*g U) μ := hfi.sub (hgi.const_mul _)
      rw [integral_add hfg (integrable_const _),integral_const,probReal_univ,one_smul,
        integral_sub hfi (hgi.const_mul _),integral_const_mul]
      rw [show (∫ U, f U ∂μ) = _ from haar_cut_rankr_purity_mean cut ρ 2 (by norm_num) hρ,
        show (∫ U, g U ∂μ) = _ from
          haar_cut_rankr_purity_mean (cut.trans (Equiv.sumComm R H)) ρ 2 (by norm_num) hρ]

#print axioms selected_cut_purity_pointwise_bound
#print axioms selected_cut_purity_mean_bound
#print axioms selected_decoupling_energy_mean

end SixBirdsBH.Replica.Scrambling
