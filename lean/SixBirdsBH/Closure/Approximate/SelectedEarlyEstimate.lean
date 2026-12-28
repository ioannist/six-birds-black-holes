import SixBirdsBH.Closure.Approximate.SelectedLateDefect
import SixBirdsBH.Replica.Scrambling.HaarCutPurity

/-! The reference/access trace statistic on the physical early subsystem.
The projective native selector is compared with the literal Haar input. -/
noncomputable section
set_option maxHeartbeats 1600000
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker ENNReal

namespace SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open NativeLaw SelectedNativeHistory SelectedReferencePurity SelectedReferenceDefect
open MeasureTheory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open scoped Matrix.Norms.Frobenius in
/-- The unnormalized Hilbert–Schmidt norm used in the original concentration
theorem. The circuit selector still uses the operator norm. -/
def hsNorm (A : CMatrix I J) : ℝ := ‖A‖

open scoped Matrix.Norms.Frobenius in
omit [DecidableEq I] [DecidableEq J] in
private theorem hs_nonneg (A : CMatrix I J) : 0 ≤ hsNorm A := norm_nonneg A

open scoped Matrix.Norms.Frobenius in
omit [DecidableEq I] [DecidableEq J] in
private theorem hs_mul_column (A : CMatrix I J) (v : J → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ hsNorm A * ‖WithLp.toLp 2 v‖ := by
  simpa only [hsNorm,← Matrix.replicateCol_mulVec,Matrix.frobenius_norm_replicateCol] using
    (Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit v))

open scoped Matrix.Norms.L2Operator

private theorem opNorm_le_hs (A : CMatrix I I) : ‖A‖ ≤ hsNorm A := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound
  · exact hs_nonneg A
  · intro v
    change ‖Matrix.toLpLin 2 2 A v‖ ≤ hsNorm A * ‖v‖
    rw [Matrix.toLpLin_apply]
    exact hs_mul_column A _

private theorem relocate_opNorm_le (e : I ≃ J) (A : CMatrix I I) : ‖relocate e A‖ ≤ ‖A‖ := by
  letI : CStarAlgebra (CMatrix I I) := {}
  letI : CStarAlgebra (CMatrix J J) := {}
  have hA : (‖A‖^2 • (1 : CMatrix I I)-Aᴴ*A).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    rw [sub_nonneg]
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a:=A))
  have hJ : (‖A‖^2 • (1 : CMatrix J J)-(relocate e A)ᴴ*relocate e A).PosSemidef := by
    have hh := hA.submatrix e.symm
    change (relocate e (‖A‖^2 • (1 : CMatrix I I)-Aᴴ*A)).PosSemidef at hh
    have he (X Y : CMatrix I I) : relocate e (X-Y) = relocate e X - relocate e Y := rfl
    have hs (c : ℝ) (X : CMatrix I I) : relocate e (c • X) = c • relocate e X := rfl
    rwa [he,hs,relocate_one,relocate_mul,relocate_adjoint] at hh
  have hb : (relocate e A)ᴴ*relocate e A ≤ algebraMap ℝ (CMatrix J J) (‖A‖^2) := by
    rw [← sub_nonneg,Algebra.algebraMap_eq_smul_one]
    exact hJ.nonneg
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖A‖)
    (Matrix.posSemidef_conjTranspose_mul_self (relocate e A)).nonneg).mpr hb
  rw [show (relocate e A)ᴴ*relocate e A = star (relocate e A)*relocate e A from rfl,
    CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg A,norm_nonneg (relocate e A)]

omit [DecidableEq I] in
private theorem partial_trace_pair (T : CMatrix I I) (X : CMatrix (I × J) (I × J)) :
    Matrix.trace ((T ⊗ₖ (1 : CMatrix J J))*X) = Matrix.trace (T*partialTraceRight X) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,partialTraceRight,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Restriction to a tensor factor after reindexing contracts the trace norm. -/
theorem partial_traceNorm_le {R : Type} [Fintype R] [DecidableEq R] (e : I ≃ J × R)
    (X : CMatrix I I) : traceNorm (partialTraceRight (relocate e X)) ≤ traceNorm X := by
  obtain ⟨T,hT,ht⟩ := traceNorm_attained (partialTraceRight (relocate e X))
  let Y : CMatrix (J × R) (J × R) := T ⊗ₖ (1 : CMatrix R R)
  let Yback : CMatrix I I := relocate e.symm Y
  have he : Matrix.trace (Y*relocate e X) = Matrix.trace (Yback*X) := by
    calc
      _ = (relocate e.symm (Y*relocate e X)).trace := (relocate_trace e.symm _).symm
      _ = _ := by rw [relocate_mul,relocate_symm]
  have hi : ‖(1 : CMatrix R R)‖ ≤ 1 :=
    matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ)
  have hy : ‖Y‖ ≤ 1 := (matrix_kronecker_opNorm_le T (1 : CMatrix R R)).trans
      (mul_le_one₀ hT (norm_nonneg (1 : CMatrix R R)) hi)
  have hback : ‖Yback‖ ≤ 1 := (relocate_opNorm_le e.symm Y).trans hy
  calc
    _ = (Matrix.trace (T*partialTraceRight (relocate e X))).re := ht.symm
    _ = (Matrix.trace (Yback*X)).re :=
      congrArg Complex.re ((partial_trace_pair T (relocate e X)).symm.trans he)
    _ ≤ _ := (trace_pair_le_traceNorm Yback X).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all X) hback)

variable {Z R H : Type} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
  [Fintype H] [DecidableEq H] {n : ℕ}

local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
local instance : MeasurableSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := borel _
local instance : IsProbabilityMeasure (frameHaar (I:=Basis (Physical Z))) := isProbabilityMeasure_frameHaar

abbrev SourceUnitary (Z : Type) [Fintype Z] [DecidableEq Z] :=
  Matrix.unitaryGroup (Basis (Physical Z)) ℂ

/-- The reference-and-access marginal of the original Bell/blank input after
the unitary, expressed in the exact chart used by the retained word. -/
def rawAccess (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) (U : SourceUnitary Z) :
    Density (Basis (Fin 1) × Basis R) :=
  ((physicalEvolution (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f)
    U.val U.property.1).reindex (referenceCut cut)).marginalRight

def accessDefect (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) (U : SourceUnitary Z) : ℝ :=
  traceNorm ((rawAccess cut f U).matrix - (maximallyMixed (Basis (Fin 1) × Basis R)).matrix)

private theorem full_evolution_close (ρ : Density (Basis (Physical Z) × Basis (Fin 1)))
    (U V : SourceUnitary Z) {η : ℝ} (hc : phaseClose η V.val U.val) :
    traceNorm ((physicalEvolution ρ V.val V.property.1).matrix -
      (physicalEvolution ρ U.val U.property.1).matrix) ≤ 2*η := by
  let T (M : SourceUnitary Z) : Matrix.unitaryGroup (Basis (Physical Z) × Basis (Fin 1)) ℂ :=
    ⟨M.val ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))),
      Matrix.kronecker_mem_unitary M.property (by simp)⟩
  obtain ⟨z,hz,hclose⟩ := hc
  have hc' : phaseClose η (T V).val (T U).val := by
    refine ⟨z,hz,?_⟩
    change ‖V.val ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))) -
      z • (U.val ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))))‖ < η
    rw [← Matrix.smul_kronecker]
    have he : V.val ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))) -
        (z • U.val) ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))) =
        (V.val - z • U.val) ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1))) := by
      ext ⟨a,r⟩ ⟨b,s⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]
    rw [he]
    exact ((matrix_kronecker_opNorm_le _ _).trans (mul_le_of_le_one_right
      (norm_nonneg (V.val-z • U.val)) (by simp))).trans_lt hclose
  have hm : traceNorm ρ.matrix = 1 := by
    rw [traceNorm,CFC.abs_of_nonneg _ ρ.positive.nonneg,ρ.trace_one]
    rfl
  have hd := phase_aligned_conjugation_difference (T U) (T V) ρ.matrix hc'
  rw [hm,mul_one] at hd
  exact hd

/-- The physical reference/access statistic changes by at most twice the
actual projective selector error, for every cut of the same preparation. -/
theorem access_defect_projective_close (cut : Physical Z ≃ R ⊕ H) (f : QCatalog)
    (U V : SourceUnitary Z) {η : ℝ} (hc : phaseClose η V.val U.val) :
    accessDefect cut f V - accessDefect cut f U ≤ 2*η := by
  let ρ := quantumScheduleInitial (D:=Fin 1) (Z:=Z) f
  let σ := maximallyMixed (Basis (Fin 1) × Basis R)
  let A := (physicalEvolution ρ V.val V.property.1).matrix
  let B := (physicalEvolution ρ U.val U.property.1).matrix
  let e := referenceCut (E:=Basis (Fin 1)) cut
  let X := (rawAccess cut f V).matrix
  let Y := (rawAccess cut f U).matrix
  have he : X-Y = partialTraceRight (relocate e (A-B)) := by
    ext a b
    change (∑ z, A (e.symm (a,z)) (e.symm (b,z))) - (∑ z, B (e.symm (a,z)) (e.symm (b,z))) = _
    rw [← Finset.sum_sub_distrib]
    rfl
  have hn := (he ▸ partial_traceNorm_le e (A-B)).trans (full_evolution_close ρ U V hc)
  have ht := traceNorm_add_le (X-Y) (Y-σ.matrix)
  have hcancel : X-Y+(Y-σ.matrix) = X-σ.matrix := by abel
  rw [hcancel] at ht
  change traceNorm (X-σ.matrix) - traceNorm (Y-σ.matrix) ≤ _
  linarith

private theorem access_defect_op_lipschitz (cut : Physical Z ≃ R ⊕ H) (f : QCatalog)
    (U V : SourceUnitary Z) :
    |accessDefect cut f V-accessDefect cut f U| ≤ 2*‖V.val-U.val‖ := by
  have hb (U V : SourceUnitary Z) : accessDefect cut f V-accessDefect cut f U ≤ 2*‖V.val-U.val‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hc : phaseClose (‖V.val-U.val‖+ε/2) V.val U.val := by
      refine ⟨1,by simp,?_⟩
      rw [one_smul]
      linarith
    linarith [access_defect_projective_close cut f U V hc]
  apply abs_le.mpr
  constructor
  · rw [← neg_le_neg_iff,neg_sub,neg_neg]
    rw [norm_sub_rev]
    exact hb V U
  · exact hb U V

theorem access_defect_hs_lipschitz (cut : Physical Z ≃ R ⊕ H) (f : QCatalog)
    (U V : SourceUnitary Z) :
    |accessDefect cut f V-accessDefect cut f U| ≤ 2*hsNorm (V.val-U.val) :=
  (access_defect_op_lipschitz cut f U V).trans
    (mul_le_mul_of_nonneg_left (opNorm_le_hs _) (by norm_num))

theorem access_defect_continuous (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) :
    Continuous (accessDefect cut f) := by
  have hl : LipschitzWith 2 (accessDefect cut f) := by
    apply LipschitzWith.of_dist_le_mul
    intro U V
    simpa [Real.dist_eq,Subtype.dist_eq,dist_eq_norm] using access_defect_op_lipschitz cut f V U
  exact hl.continuous

/-- The selected word realizes the same early statistic on every positive
clock, with the original Bell preparation and original accessible wires. -/
theorem selected_access_defect (order : Physical Z ≃ Fin (n+1)) (q : Physical Z)
    {η : ℝ} (net : SelectedNet (Physical Z) η) (U : SourceUnitary Z)
    (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) (t : ℕ) (ht : 0 < t) :
    referenceTraceDefect order (selectedHistory order q net U) t cut f - accessDefect cut f U ≤ 2*η := by
  let V := nativeGramWordUnitary net.length net.word (net.select U)
  have hm := padded_history_matrix order q net.length net.word (net.select U) t ht
  have he : referenceMarginal order (selectedHistory order q net U) t cut f = rawAccess cut f V := by
    unfold referenceMarginal rawAccess
    congr 2
    apply SixBirdsBH.Evaporation.density_ext
    simp only [physicalEvolution,Density.encode,selectedHistory,hm,V,nativeGramWordUnitary]
  rw [referenceTraceDefect,he]
  exact access_defect_projective_close cut f U V (net.close U)

/-- The purity statistic is Lipschitz on the full physical unitary group at
any cut, for every input density (including the formation-conditioned diary). -/
theorem encoded_cut_purity_lipschitz {W : Type} [Fintype W] [DecidableEq W]
    (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) :
    LipschitzWith 4 (encodedCutPurity cut ρ) ∧
    ∀ U V, |encodedCutPurity cut ρ V - encodedCutPurity cut ρ U| ≤ 4 * hsNorm (V.val-U.val) := by
  have oneSide (U V : Matrix.unitaryGroup (Basis W) ℂ) :
      encodedCutPurity cut ρ V - encodedCutPurity cut ρ U ≤ 4 * ‖V.val-U.val‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hc : phaseClose (‖V.val-U.val‖+ε/4) V.val U.val :=
      ⟨1, by simp, by rw [one_smul]; linarith⟩
    linarith [selected_cut_purity_pointwise_bound cut ρ U V hc]
  have both (U V : Matrix.unitaryGroup (Basis W) ℂ) :
      |encodedCutPurity cut ρ V - encodedCutPurity cut ρ U| ≤ 4 * ‖V.val-U.val‖ := by
    have rev := oneSide V U
    rw [norm_sub_rev] at rev
    exact abs_le.mpr ⟨by linarith, oneSide U V⟩
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro U V
    simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using both V U
  · exact fun U V => (both U V).trans (mul_le_mul_of_nonneg_left (opNorm_le_hs _) (by norm_num))

#print axioms access_defect_projective_close
#print axioms access_defect_hs_lipschitz
#print axioms selected_access_defect

end SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
