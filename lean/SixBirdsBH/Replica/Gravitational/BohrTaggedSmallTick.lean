import SixBirdsBH.Replica.Gravitational.BohrEmissionInstrument
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Infinitesimal tagged records of the exact conserving instrument at
fixed finite source. The spectral argument also covers degenerate blocks. -/
noncomputable section
open Matrix Finset Filter Set
open scoped BigOperators Matrix Topology ComplexOrder

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_kick_rate_right_limit (r : ℝ) :
    Tendsto (fun δ => emissionTickFactor δ r / δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hk : HasDerivAt (fun δ => emissionTickFactor δ r) 1 0 := by
    by_cases hr : 0 < r
    · have hExp : HasDerivAt (fun δ : ℝ => Real.exp (-δ * r)) (-r) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const r).exp)
      simpa only [emissionTickFactor, if_pos hr, neg_neg, div_self hr.ne'] using
        (hExp.const_sub 1).div_const r
    · simpa [emissionTickFactor, hr, id] using hasDerivAt_id (0 : ℝ)
  have hzero : emissionTickFactor 0 r = 0 := by simp [emissionTickFactor]
  simpa only [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hk.tendsto_slope_zero_right

private theorem bohr_scaled_kick_cfc_tendsto
    (R : Matrix I I ℂ) (hR : R.IsHermitian) :
    Tendsto (fun δ => cfc (fun x => Real.sqrt (emissionTickFactor δ x / δ)) R)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : Matrix I I ℂ)) := by
  let U := (hR.eigenvectorUnitary : Matrix I I ℂ)
  have hD : Tendsto (fun δ => Matrix.diagonal (fun k : I =>
      (Real.sqrt (emissionTickFactor δ (hR.eigenvalues k) / δ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : Matrix I I ℂ)) := by
    have hfun : Tendsto (fun δ k => (Real.sqrt (emissionTickFactor δ (hR.eigenvalues k) / δ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (fun _ : I => (1 : ℂ))) := by
      apply tendsto_pi_nhds.mpr
      intro k
      have hs : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by
        have h := Real.continuous_sqrt.continuousAt (x := (1 : ℝ))
        change Tendsto Real.sqrt (𝓝 1) (𝓝 (Real.sqrt 1)) at h
        simpa only [Real.sqrt_one] using h
      have hf : Tendsto Complex.ofReal (𝓝 1) (𝓝 1) := by
        simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
      exact hf.comp (hs.comp (bohr_kick_rate_right_limit (hR.eigenvalues k)))
    have hd : Tendsto (Matrix.diagonal : (I → ℂ) → Matrix I I ℂ)
        (𝓝 (fun _ : I => (1 : ℂ))) (𝓝 (1 : Matrix I I ℂ)) := by
      simpa using (continuous_id.matrix_diagonal.continuousAt (x := fun _ : I => (1 : ℂ)))
    exact hd.comp hfun
  have hU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.prop hR.eigenvectorUnitary)
  simp_rw [hR.cfc_eq]
  change Tendsto (fun δ => U * Matrix.diagonal (fun k : I =>
    (Real.sqrt (emissionTickFactor δ (hR.eigenvalues k) / δ) : ℂ)) * Uᴴ) _ _
  simpa only [Matrix.mul_one, hU] using
    ((tendsto_const_nhds (x := U)).mul hD).mul (tendsto_const_nhds (x := Uᴴ))

def bohrScaledTaggedOperation (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (ω : EmissionFrequency E) : Matrix I I ℂ :=
  emissionFreePhase E δ * bohrEmissionOperator E O g Ω ω *
    cfc (fun x => Real.sqrt (emissionTickFactor δ x / δ)) (bohrEmissionRate E O g Ω)

/-- The scaled positive-frequency Kraus operation converges with its
original phases and all matrix entries intact. -/
theorem bohr_scaled_tagged_operation_tendsto (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (ω : EmissionFrequency E) :
    Tendsto (fun δ => bohrScaledTaggedOperation E O g Ω δ ω) (𝓝[>] (0 : ℝ))
      (𝓝 (bohrEmissionOperator E O g Ω ω)) := by
  have hU : Continuous (emissionFreePhase E) := by
    unfold emissionFreePhase
    apply continuous_matrix
    intro i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have h0 : emissionFreePhase E 0 = 1 := by simp [emissionFreePhase]
  have hphase : Tendsto (emissionFreePhase E) (𝓝[>] (0 : ℝ)) (𝓝 (1 : Matrix I I ℂ)) := by
    rw [← h0]
    exact hU.continuousAt.continuousWithinAt
  have hR := (bohr_emission_rate_positive E O g Ω).isHermitian
  simpa only [bohrScaledTaggedOperation, Matrix.one_mul, Matrix.mul_one] using
    (hphase.mul (tendsto_const_nhds (x := bohrEmissionOperator E O g Ω ω))).mul
      (bohr_scaled_kick_cfc_tendsto _ hR)

theorem bohr_actual_tagged_operation_scale (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (ω : EmissionFrequency E) :
    finiteEmissionOperations E O g Ω δ (some ω) =
      (Real.sqrt δ : ℂ) • bohrScaledTaggedOperation E O g Ω δ ω := by
  let R := bohrEmissionRate E O g Ω
  have hR := (bohr_emission_rate_positive E O g Ω).isHermitian
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hf (x : ℝ) : Real.sqrt δ * Real.sqrt (emissionTickFactor δ x / δ) =
      emissionKickWeight δ x := by
    rw [Real.sqrt_div' _ hδ.le]
    have ht : emissionKickWeight δ x = Real.sqrt (emissionTickFactor δ x) := by
      unfold emissionKickWeight emissionTickFactor
      split_ifs <;> rfl
    rw [ht, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hs
  have hc : (Real.sqrt δ : ℂ) • cfc (fun x => Real.sqrt (emissionTickFactor δ x / δ)) R =
      cfc (emissionKickWeight δ) R := by
    rw [hR.cfc_eq, hR.cfc_eq]
    let U := (hR.eigenvectorUnitary : Matrix I I ℂ)
    change (Real.sqrt δ : ℂ) • (U * Matrix.diagonal (fun k : I =>
      (Real.sqrt (emissionTickFactor δ (hR.eigenvalues k) / δ) : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun k : I => (emissionKickWeight δ (hR.eigenvalues k) : ℂ)) * Uᴴ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst j
      simpa [Matrix.smul_apply, Complex.ofReal_mul] using
        congrArg Complex.ofReal (hf (hR.eigenvalues i))
    · simp [Matrix.smul_apply, h]
  unfold finiteEmissionOperations bohrScaledTaggedOperation
  rw [← Matrix.mul_smul, hc]

def bohrTagMap {F : Type*} [Fintype F] (A : F → Matrix I I ℂ) (tag : F → ℝ)
    (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ ω, (tag ω : ℂ) • (A ω * X * (A ω)ᴴ)

private theorem bohr_tag_map_limit {F : Type*} [Fintype F]
    {A : ℝ → F → Matrix I I ℂ} {B : F → Matrix I I ℂ} {X : ℝ → Matrix I I ℂ}
    {Y : Matrix I I ℂ} (tag : F → ℝ)
    (hA : ∀ ω, Tendsto (fun δ => A δ ω) (𝓝[>] (0 : ℝ)) (𝓝 (B ω)))
    (hX : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 Y)) :
    Tendsto (fun δ => bohrTagMap (A δ) tag (X δ)) (𝓝[>] (0 : ℝ)) (𝓝 (bohrTagMap B tag Y)) := by
  unfold bohrTagMap
  refine tendsto_finset_sum _ (fun ω _ => ?_)
  exact tendsto_const_nhds.smul (((hA ω).mul hX).mul
    (continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp (hA ω)))

theorem bohr_tag_map_input_smul {F : Type*} [Fintype F]
    (A : F → Matrix I I ℂ) (tag : F → ℝ) (c : ℂ) (X : Matrix I I ℂ) :
    bohrTagMap A tag (c • X) = c • bohrTagMap A tag X := by
  unfold bohrTagMap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  exact smul_comm _ _ _

theorem bohr_actual_tag_map_scale (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (tag : EmissionFrequency E → ℝ) (X : Matrix I I ℂ) :
    bohrTagMap (fun ω => finiteEmissionOperations E O g Ω δ (some ω)) tag X =
      (δ : ℂ) • bohrTagMap (bohrScaledTaggedOperation E O g Ω δ) tag X := by
  unfold bohrTagMap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hr : (Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ) = (δ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hδ.le
  simp only [bohr_actual_tagged_operation_scale E O g Ω hδ, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_smul (Real.sqrt δ : ℂ) (Real.sqrt δ : ℂ), hr]
  exact smul_comm _ _ _

omit [DecidableEq I] in
private theorem bohr_matrix_trace_real_continuous : Continuous (fun X : Matrix I I ℂ => X.trace.re) := by
  unfold Matrix.trace Matrix.diag
  fun_prop

/-- Take the clock limit on the actual one- and two-tick tagged Born
records at a fixed realization, without diagonalizing the input state
or assuming a simple source spectrum. -/
theorem bohr_finite_tagged_rate_limits (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (tag₁ tag₂ : EmissionFrequency E → ℝ) (X : Matrix I I ℂ) :
    let M (δ : ℝ) (tag : EmissionFrequency E → ℝ) :=
      bohrTagMap (fun ω => finiteEmissionOperations E O g Ω δ (some ω)) tag
    let L (tag : EmissionFrequency E → ℝ) := bohrTagMap (bohrEmissionOperator E O g Ω) tag
    Tendsto (fun δ => (M δ tag₁ X).trace.re / δ) (𝓝[>] (0 : ℝ)) (𝓝 (L tag₁ X).trace.re) ∧
    Tendsto (fun δ => (M δ tag₂ (M δ tag₁ X)).trace.re / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (L tag₂ (L tag₁ X)).trace.re) := by
  dsimp only
  have hA := bohr_scaled_tagged_operation_tendsto E O g Ω
  have h₁ := bohr_tag_map_limit tag₁ hA (tendsto_const_nhds (x := X))
  have h₂ := bohr_tag_map_limit tag₂ hA h₁
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ :=
    eventually_mem_nhdsWithin
  constructor
  · apply (bohr_matrix_trace_real_continuous.continuousAt.tendsto.comp h₁).congr'
    filter_upwards [hpos] with δ hδ
    rw [bohr_actual_tag_map_scale E O g Ω hδ, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    simp only [Function.comp_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hδ.ne'] <;> ring
  · apply (bohr_matrix_trace_real_continuous.continuousAt.tendsto.comp h₂).congr'
    filter_upwards [hpos] with δ hδ
    rw [bohr_actual_tag_map_scale E O g Ω hδ, bohr_actual_tag_map_scale E O g Ω hδ,
      bohr_tag_map_input_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re]
    simp only [Function.comp_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hδ.ne'] <;> ring

/-- On a supported first tag the clock limit of the actual conditional
second-tag row is the ratio of the two unnormalized intensities. -/
theorem bohr_finite_tagged_conditional_rate_limit (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    (tag₁ tag₂ : EmissionFrequency E → ℝ) (X : Matrix I I ℂ)
    (hSupport : 0 < (bohrTagMap (bohrEmissionOperator E O g Ω) tag₁ X).trace.re) :
    let M (δ : ℝ) (tag : EmissionFrequency E → ℝ) :=
      bohrTagMap (fun ω => finiteEmissionOperations E O g Ω δ (some ω)) tag
    let L (tag : EmissionFrequency E → ℝ) := bohrTagMap (bohrEmissionOperator E O g Ω) tag
    Tendsto (fun δ => ((M δ tag₂ (M δ tag₁ X)).trace.re / (M δ tag₁ X).trace.re) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((L tag₂ (L tag₁ X)).trace.re / (L tag₁ X).trace.re)) := by
  let M (δ : ℝ) (tag : EmissionFrequency E → ℝ) :=
    bohrTagMap (fun ω => finiteEmissionOperations E O g Ω δ (some ω)) tag
  let L (tag : EmissionFrequency E → ℝ) := bohrTagMap (bohrEmissionOperator E O g Ω) tag
  let p (δ : ℝ) := (M δ tag₁ X).trace.re
  let q (δ : ℝ) := (M δ tag₂ (M δ tag₁ X)).trace.re
  obtain ⟨hp, hq⟩ := bohr_finite_tagged_rate_limits E O g Ω tag₁ tag₂ X
  change Tendsto (fun δ => (q δ / p δ) / δ) _ _
  apply (hq.div hp hSupport.ne').congr'
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  have hsupp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < p δ / δ :=
    (tendsto_order.mp hp).1 0 hSupport
  filter_upwards [hpos, hsupp] with δ hδ hδp
  have hpδ : 0 < p δ := (div_pos_iff_of_pos_right hδ).mp hδp
  change (q δ / δ ^ 2) / (p δ / δ) = (q δ / p δ) / δ
  field_simp [hδ.ne', hpδ.ne'] <;> ring

#print axioms bohr_scaled_tagged_operation_tendsto
#print axioms bohr_actual_tagged_operation_scale
#print axioms bohr_finite_tagged_rate_limits
#print axioms bohr_finite_tagged_conditional_rate_limit

end SixBirdsBH.Replica.Gravitational
