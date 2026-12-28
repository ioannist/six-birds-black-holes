import SixBirdsBH.Closure.Smoothness.ThreePhysicalRealizations
import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory

/-! The two purity margins on one bare history, from the calibrated
unconditioned B/flagB marginal, its retained Bell-diary marginal at the
later cut, and the respective implementation distances. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open FourDReadouts UnifiedFourD FilteredPortSource ThreeRealizations
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Every eigenvalue of a traceless Hermitian matrix is bounded in
absolute value by half its trace norm. -/
private theorem traceless_op_bound (X : Matrix I I ℂ) (hX : X.IsHermitian) (hz : X.trace = 0) :
    ‖X‖ ≤ (1/2:ℝ) * traceNorm X := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let e := hX.eigenvalues
  have he0 : ∑ i, e i = 0 := by
    have := congrArg Complex.re hX.trace_eq_sum_eigenvalues
    simpa [hz, Complex.re_sum, e] using this.symm
  have ht : traceNorm X = ∑ i, |e i| := by
    rw [traceNorm, CFC.abs_eq_cfc_norm X hX, hX.cfc_eq, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [e, Matrix.trace_diagonal, Complex.re_sum]
  obtain ⟨x, hx, hnorm⟩ :=
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) X hX).1
  obtain ⟨i,rfl⟩ := hX.spectrum_real_eq_range_eigenvalues ▸ hx
  change |e i| = ‖X‖ at hnorm
  have hem := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
  rw [he0] at hem
  have he' : ∑ j ∈ Finset.univ.erase i, e j = -e i := by linarith
  have hpos := Finset.abs_sum_le_sum_abs e (Finset.univ.erase i)
  rw [he', abs_neg] at hpos
  have ht' := Finset.sum_erase_add Finset.univ (fun j => |e j|) (Finset.mem_univ i)
  rw [← hnorm, ht]
  linarith

private theorem peak_spectrum (ρ : Density I) :
    ∃ i, ρ.positive.1.eigenvalues i = ‖ρ.matrix‖ := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  obtain ⟨x,hx,hxnorm⟩ :=
    (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ)
      ρ.matrix ρ.positive.isHermitian).1
  obtain ⟨i,rfl⟩ := ρ.positive.1.spectrum_real_eq_range_eigenvalues ▸ hx
  exact ⟨i, by simpa [Real.norm_eq_abs, abs_of_nonneg (ρ.positive.eigenvalues_nonneg i)] using hxnorm⟩

private theorem peak_purity_bounds (ρ : Density I) :
    ‖ρ.matrix‖^2 ≤ purity ρ ∧ purity ρ ≤ ‖ρ.matrix‖^2 + (1-‖ρ.matrix‖)^2 := by
  obtain ⟨i, hi⟩ := peak_spectrum ρ
  let e := ρ.positive.1.eigenvalues
  have he : ∑ j, e j = 1 := density_eigenvalues_sum_one ρ
  have hrest := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
  have he' : ∑ j ∈ Finset.univ.erase i, e j = 1-e i := by linarith
  rw [purity_spectral, ← hi]
  constructor
  · exact Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
  · have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase i) (f := e)
          (fun j _ => ρ.positive.eigenvalues_nonneg j)
    rw [he'] at h
    have hs := Finset.sum_erase_add Finset.univ (fun j => (e j)^2) (Finset.mem_univ i)
    change ∑ j, (e j)^2 ≤ (e i)^2 + (1-e i)^2
    linarith

/-- An independent nominal state has top weight 8/9 before the
source-calibration cost. -/
theorem filtered_block_norm : ‖bBlock.matrix‖ = 8/9 := by
  have hdiag : bBlock.matrix = Matrix.diagonal (fun i : Qubit × Qubit => (bWeight i.1 i.2 : ℂ)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [b_block_entry, Matrix.diagonal_apply]
    simp [Prod.mk.injEq]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 8/9)).mpr
    rintro ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [bWeight, Complex.norm_real]
  · have h := norm_le_pi_norm (fun i : Qubit × Qubit => (bWeight i.1 i.2 : ℂ)) (0,0)
    simpa [bWeight, Complex.norm_real] using h

omit [DecidableEq I] [Nonempty I] in
private theorem tensor_purity {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : Density I) (σ : Density J) : purity (ρ.tensor σ) = purity ρ * purity σ := by
  change (Matrix.trace ((ρ.matrix ⊗ₖ σ.matrix) * (ρ.matrix ⊗ₖ σ.matrix))).re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re]
  have him := congrArg Complex.im (Matrix.trace_conjTranspose (ρ.matrix * ρ.matrix))
  rw [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq] at him
  simp only [Complex.star_def, Complex.conj_im] at him
  have hz : (ρ.matrix * ρ.matrix).trace.im = 0 := by linarith
  rw [hz, zero_mul, sub_zero]
  rfl

/-- The two margins used by the joint history. The same calibrated
filtered state supplies the early comparator and the late Bell-diary
comparator. The early executed density is the marginal of the late one. -/
theorem calibrated_prefix_purities {J : Type*} [Fintype J] [DecidableEq J]
    (nominal τ : Density I) (hnom : ‖nominal.matrix‖ = 8/9)
    (μ : Density J) (hμ : purity μ = 1/2) (ρ : Density (I × J)) (hcal : (1/2:ℝ) * traceNorm (τ.matrix-nominal.matrix) < 13/200)
    (asp : ℝ) (hsp : asp < 1/1024)
    (he : (1/2:ℝ)*traceNorm (ρ.marginalRight.matrix-τ.matrix) ≤ 1/256+asp)
    (hl : (1/2:ℝ)*traceNorm (ρ.matrix-(τ.tensor μ).matrix) ≤ 1/256+asp) :
    k11EarlyPurityFloor < purity ρ.marginalRight ∧ purity ρ < k11LatePurityCeil := by
  have htr := traceless_op_bound (τ.matrix-nominal.matrix)
    (τ.positive.isHermitian.sub nominal.positive.isHermitian)
    (by rw [Matrix.trace_sub, τ.trace_one, nominal.trace_one, sub_self])
  have hab := (abs_norm_sub_norm_le τ.matrix nominal.matrix).trans_lt (htr.trans_lt hcal)
  rw [hnom, abs_lt] at hab
  have hpeak := peak_purity_bounds τ
  have hp0 : 8/9-13/200 < ‖τ.matrix‖ := by linarith [hab.1]
  have hp1 : ‖τ.matrix‖ < 8/9+13/200 := by linarith [hab.2]
  have hlow : (8/9-13/200:ℝ)^2 < purity τ :=
    (sq_lt_sq' (by linarith) hp0).trans_le hpeak.1
  have hhigh : purity τ ≤ (8/9+13/200:ℝ)^2 + (1-(8/9+13/200:ℝ))^2 := by
    apply hpeak.2.trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le)
      (by linarith : 0 ≤ (8/9+13/200:ℝ) + ‖τ.matrix‖ - 1)]
  have he' := (abs_le.mp (prefix_purity_trace_distance ρ.marginalRight τ)).1
  have hl' := (abs_le.mp (prefix_purity_trace_distance ρ (τ.tensor μ))).2
  rw [tensor_purity, hμ] at hl'
  unfold k11EarlyPurityFloor k11LatePurityCeil
  constructor <;> linarith

/-- The returned inequalities are literally the two hypothesis types of
the matched-history master on one preparation, in the B/flagB chart with
the released diary retained. -/
theorem matched_history_prefix_margins {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × (Fin 16 × ((Qubit × Qubit) × Fin 2)))) (τ : Density (Qubit × Qubit))
    (hcal : (1/2:ℝ) * traceNorm (τ.matrix-bBlock.matrix) < 13/200)
    (asp : ℝ) (hsp : asp < 1/1024)
    (he : (1/2:ℝ)*traceNorm ((prepEarlyPrefixDensity ρ).matrix-τ.matrix) ≤ 1/256+asp)
    (hl : (1/2:ℝ)*traceNorm ((prepLatePrefixDensity ρ).matrix-
      (τ.tensor (maximallyMixed (Fin 2))).matrix) ≤ 1/256+asp) :
    k11EarlyPurityFloor < purity (prepEarlyPrefixDensity ρ) ∧
      purity (prepLatePrefixDensity ρ) < k11LatePurityCeil :=
  calibrated_prefix_purities bBlock τ filtered_block_norm (maximallyMixed (Fin 2))
    (by norm_num [maximallyMixed_purity]) (prepLatePrefixDensity ρ) hcal asp hsp he hl

#print axioms matched_history_prefix_margins
#print axioms filtered_block_norm
#print axioms calibrated_prefix_purities
end SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes

namespace SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling FilteredPortSource
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Separate the calibration from the two execution words. The actual
densities at distinct cuts need not be partial traces of one final matrix. -/
theorem measured_spectrum {b : ℝ} (hb : b ≤ 1/10) (hb₀ : 0 ≤ b) (nominal τ : Density I) (hnom : ‖nominal.matrix‖ = 8/9)
    (hcal : (1/2:ℝ) * traceNorm (τ.matrix-nominal.matrix) < b) :
    (8/9-b:ℝ)^2 < purity τ ∧
      purity τ ≤ (8/9+b:ℝ)^2 + (1-(8/9+b:ℝ))^2 := by
  have htr := traceless_op_bound (τ.matrix-nominal.matrix)
    (τ.positive.isHermitian.sub nominal.positive.isHermitian)
    (by rw [Matrix.trace_sub, τ.trace_one, nominal.trace_one, sub_self])
  have hab := (abs_norm_sub_norm_le τ.matrix nominal.matrix).trans_lt (htr.trans_lt hcal)
  rw [hnom, abs_lt] at hab
  have hpeak := peak_purity_bounds τ
  have hp0 : 8/9-b < ‖τ.matrix‖ := by linarith [hab.1]
  have hp1 : ‖τ.matrix‖ < 8/9+b := by linarith [hab.2]
  have hlow : (8/9-b:ℝ)^2 < purity τ :=
    (sq_lt_sq' (by linarith) hp0).trans_le hpeak.1
  have hhigh : purity τ ≤ (8/9+b:ℝ)^2 + (1-(8/9+b:ℝ))^2 := by
    apply hpeak.2.trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le)
      (by linarith : 0 ≤ (8/9+b:ℝ) + ‖τ.matrix‖ - 1)]
  exact ⟨hlow,hhigh⟩

theorem calibrated_spectrum (nominal τ : Density I) (hnom : ‖nominal.matrix‖ = 8/9)
    (hcal : (1/2:ℝ) * traceNorm (τ.matrix-nominal.matrix) < 13/200) :
    (8/9-13/200:ℝ)^2 < purity τ ∧
      purity τ ≤ (8/9+13/200:ℝ)^2 + (1-(8/9+13/200:ℝ))^2 :=
  measured_spectrum (by norm_num) (by norm_num) nominal τ hnom hcal

omit [DecidableEq I] [Nonempty I] in
theorem comparator_tensor {J : Type} [Fintype J] [DecidableEq J]
    (ρ : Density I) (σ : Density J) : purity (ρ.tensor σ) = purity ρ * purity σ :=
  tensor_purity ρ σ

theorem filtered_data_norm : ‖bData.matrix‖ = 8/9 := by
  have hdiag : bData.matrix = Matrix.diagonal (fun a : Qubit =>
      if a=0 then (8/9:ℂ) else 1/9) := by
    ext a b
    rw [b_data_entry, Matrix.diagonal_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 8/9)).mpr
    intro i
    fin_cases i <;> norm_num
  · have h := norm_le_pi_norm (fun a : Qubit => if a=0 then (8/9:ℂ) else 1/9) 0
    simpa using h

end SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes
