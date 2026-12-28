import SixBirdsBH.Closure.Approximate.SelectedReceiver127
import Mathlib.Analysis.Matrix.Order

/-! The spectral estimates on the actual receiver's reference/first-cell
density. They establish the full-rank domain and the overlap used by the
positive polar normalization. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PolarReceiverSpectrum
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativePurityLower SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Replica.Scrambling
open NativeLaw SelectedEntropy127 SelectedReferencePurity SelectedReferenceDefect

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
private theorem trace_cfc_real (A : CMatrix I I) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (cfc f A)).re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq]
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  change (Matrix.trace (U.val * D * U.valᴴ)).re = _
  have hU : U.valᴴ*U.val=1 := U.property.1
  rw [Matrix.trace_mul_comm (U.val * D) U.valᴴ,← Matrix.mul_assoc,hU,Matrix.one_mul]
  simp [D,Complex.re_sum]

private theorem shifted_traceNorm (ρ : Density I) (hI : Fintype.card I = 4) :
    traceNorm (ρ.matrix - (maximallyMixed I).matrix) =
      ∑ i, |ρ.positive.isHermitian.eigenvalues i - 1/4| := by
  have hA := ρ.positive.isHermitian
  have hsa : IsSelfAdjoint ρ.matrix := hA
  have hMix : (maximallyMixed I).matrix = (1/4 : ℝ) • (1 : CMatrix I I) := by
    ext i j
    by_cases h : i=j <;>
      norm_num [maximallyMixed,hI,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,
        Complex.real_smul,h]
  have hX : cfc (fun x : ℝ => x - 1/4) ρ.matrix = ρ.matrix - (maximallyMixed I).matrix := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => (1/4 : ℝ)) ρ.matrix,
      cfc_id' ℝ ρ.matrix hsa,cfc_const (1/4 : ℝ) ρ.matrix hsa,hMix,
      Algebra.algebraMap_eq_smul_one]
  have hp : IsSelfAdjoint (ρ.matrix - (maximallyMixed I).matrix) :=
    hsa.sub (maximallyMixed I).positive.isHermitian
  unfold traceNorm
  rw [CFC.abs_eq_cfc_norm _ hp,← hX,← cfc_comp (‖·‖) (fun x => x-1/4) ρ.matrix hsa,
    trace_cfc_real _ hA]
  simp only [Function.comp_apply,Real.norm_eq_abs]

/-- For four reference/output levels the trace-norm test bounds every
eigenvalue from below and supplies the actual positive-root trace. -/
theorem four_state_polar_spectrum (ρ : Density I) (hI : Fintype.card I = 4)
    (hx : traceNorm (ρ.matrix - (maximallyMixed I).matrix) ≤ 1/64) :
    (∀ i, (15/64 : ℝ) ≤ ρ.positive.isHermitian.eigenvalues i) ∧
      ρ.matrix.PosDef ∧
      1 - traceNorm (ρ.matrix - (maximallyMixed I).matrix)/2 ≤
        (Matrix.trace (CFC.sqrt ρ.matrix)).re/2 := by
  let eval := ρ.positive.isHermitian.eigenvalues
  have ht := shifted_traceNorm ρ hI
  have heval (i : I) : 0 ≤ eval i := ρ.positive.eigenvalues_nonneg i
  have hsum : ∑ i, eval i = 1 := by
    have hr := congrArg Complex.re ρ.positive.isHermitian.trace_eq_sum_eigenvalues
    simpa [eval,ρ.trace_one,Complex.re_sum] using hr.symm
  have hgap (i : I) : (15/64 : ℝ) ≤ eval i := by
    have hi := Finset.single_le_sum (f := fun j => |eval j - 1/4|)
      (fun j _ => abs_nonneg (eval j - 1/4)) (Finset.mem_univ i)
    have h := hi.trans (show (∑ j, |eval j - 1/4|) ≤ 1/64 from ht ▸ hx)
    linarith [(abs_le.mp h).1]
  refine ⟨hgap,ρ.positive.isHermitian.posDef_iff_eigenvalues_pos.mpr
    (fun i => (by norm_num : (0 : ℝ) < 15/64).trans_le (hgap i)),?_⟩
  have hsqrt : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [← show (1/2 : ℝ)^2 = 1/4 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpoint (i : I) : (eval i + 1/4 - |eval i - 1/4|)/2 ≤ Real.sqrt (eval i)/2 := by
    have hs := Real.sq_sqrt (heval i)
    rcases le_total (eval i) (1/4 : ℝ) with hlo | hhi
    · rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
      have h := Real.sqrt_le_sqrt hlo
      rw [hsqrt] at h
      nlinarith [mul_nonneg (Real.sqrt_nonneg (eval i)) (sub_nonneg.mpr h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
      have h := Real.sqrt_le_sqrt hhi
      rw [hsqrt] at h
      linarith
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hI,hsum] at hb
  have hte : traceNorm (ρ.matrix - (maximallyMixed I).matrix) = ∑ i, |eval i - 1/4| := ht
  rw [← hte] at hb
  norm_num at hb
  rw [CFC.sqrt_eq_real_sqrt _ ρ.positive.nonneg,
    cfcₙ_eq_cfc (hf0:=Real.sqrt_zero),trace_cfc_real _ ρ.positive.isHermitian]
  change 1 - traceNorm (ρ.matrix - (maximallyMixed I).matrix)/2 ≤ (∑ i, Real.sqrt (eval i))/2
  linarith only [hb]

/-- The spectral input is the actual clock-one state of Ref and the first
emitted cell, before the receiver has acted. -/
theorem first_cell_polar_spectrum {L : ℕ} (x : History emissionOrder L)
    (hx : referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i) ≤ 1/64) :
    let ρ := referenceMarginal emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i)
    (∀ i, (15/64 : ℝ) ≤ ρ.positive.isHermitian.eigenvalues i) ∧
      ρ.matrix.PosDef ∧
      IsUnit (CFC.sqrt ρ.matrix.transpose) ∧
      1 - referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i)/2 ≤
        (Matrix.trace (CFC.sqrt ρ.matrix)).re/2 := by
  intro ρ
  have hcard : Fintype.card (Basis (Fin 1) × Basis (Radiation emissionOrder 1)) = 4 := by
    rw [Fintype.card_prod]
    have hr := radiation_card emissionOrder 1 (by decide)
    simp [Basis,Qubit,hr]
  obtain ⟨hl,hp,ho⟩ := four_state_polar_spectrum ρ hcard hx
  exact ⟨hl,hp,(IsStrictlyPositive.sqrt hp.transpose.isStrictlyPositive).2,ho⟩

/-- The four columns are the Hole coefficients of the actual joint pure
state. The transpose in their Gram matrix comes from the ket convention. -/
def receiverJoint {L : ℕ} (x : History emissionOrder L) :
    Density ((Basis (Fin 1) × Basis (Radiation emissionOrder 1)) × Basis (Hole emissionOrder 1)) :=
  (physicalEvolution
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 126) (fun i : Fin 0 => Fin.elim0 i))
    ((nativeSampledSchedule emissionOrder x).prefixMatrix 1)
    ((nativeSampledSchedule emissionOrder x).prefix_isometry 1)).reindex
      (referenceCut (physicalCut emissionOrder 1))

private theorem pure_cut_gram {P H : Type*} [Fintype P] [Fintype H]
    (ρ : Density (P × H)) (Z : CMatrix P H)
    (hZ : ρ.matrix = IsometricCut.pureMatrix Z) :
    crossGram Zᵀ Zᵀ = ρ.marginalRight.matrixᵀ := by
  have hm : ρ.marginalRight.matrix = Z*Zᴴ := by
    change partialTraceRight ρ.matrix = _
    rw [hZ,IsometricCut.partialTrace_pureMatrix]
  rw [crossGram,hm,Matrix.transpose_mul,Matrix.conjTranspose_transpose,Matrix.transpose_conjTranspose]

theorem first_cell_whitened_given_columns {L : ℕ} (x : History emissionOrder L)
    (Z : CMatrix (Basis (Fin 1) × Basis (Radiation emissionOrder 1)) (Basis (Hole emissionOrder 1)))
    (hZ : (receiverJoint x).matrix = IsometricCut.pureMatrix Z)
    (hx : referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i) ≤ 1/64) :
    IsEncoding (Zᵀ * (CFC.sqrt (receiverJoint x).marginalRight.matrixᵀ)⁻¹) := by
  have hg := pure_cut_gram (receiverJoint x) Z hZ
  obtain ⟨_,hp,hunit,_⟩ := first_cell_polar_spectrum x hx
  let A := (receiverJoint x).marginalRight.matrixᵀ
  let S := CFC.sqrt A
  have hpA : A.PosDef := hp.transpose
  have hS : IsUnit S := hunit
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSinv : (S⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
  have hSS : S*S = A := CFC.sqrt_mul_sqrt_self A hpA.posSemidef.nonneg
  apply normalizedFrame_isEncoding Zᵀ S⁻¹ hSinv.eq
  rw [hg]
  change S⁻¹ * A * S⁻¹ = 1
  rw [← hSS,← Matrix.mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul,Matrix.mul_nonsing_inv _ hdet]

theorem first_cell_whitened_columns {L : ℕ} (x : History emissionOrder L)
    (hx : referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1) (fun i => Fin.elim0 i) ≤ 1/64) :
    ∃ Z : CMatrix (Basis (Fin 1) × Basis (Radiation emissionOrder 1)) (Basis (Hole emissionOrder 1)),
      (receiverJoint x).matrix = IsometricCut.pureMatrix Z ∧
      crossGram Zᵀ Zᵀ = (receiverJoint x).marginalRight.matrixᵀ ∧
      IsEncoding (Zᵀ * (CFC.sqrt (receiverJoint x).marginalRight.matrixᵀ)⁻¹) := by
  have hPure : HasPureKet (receiverJoint x) :=
    (physicalEvolution_pure _ (quantumScheduleInitial_pure _) _ _).reindex _
  obtain ⟨v,hv⟩ := hPure
  let Z : CMatrix (Basis (Fin 1) × Basis (Radiation emissionOrder 1)) (Basis (Hole emissionOrder 1)) :=
    fun a b => v (a,b)
  have hZ : (receiverJoint x).matrix = IsometricCut.pureMatrix Z := hv
  exact ⟨Z,hZ,pure_cut_gram _ _ hZ,first_cell_whitened_given_columns x Z hZ hx⟩

#print axioms four_state_polar_spectrum
#print axioms first_cell_polar_spectrum
#print axioms first_cell_whitened_columns

end SixBirdsBH.Closure.Approximate.PolarReceiverSpectrum
