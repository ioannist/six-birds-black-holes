import SixBirdsBH.Architecture.FewBodyProfile

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Access

theorem local_pauli_entry_norm (s : Fin 4) (a b : Qubit) : ‖localPauli s a b‖≤1 := by
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    norm_num [localPauli,xMatrix,yMatrix,zMatrix,Matrix.one_apply]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem pauli_tensor_entry_norm (s : W → Fin 4) (a b : Basis W) : ‖pauliTensor s a b‖≤1 := by
  simp only [pauliTensor,FiniteTensor.matrix_apply,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => local_pauli_entry_norm (s w) (a w) (b w))

theorem pauli_sign_abs (s : W → Fin 4) (h : Basis W) : |pauliSign s h|=1 := by
  unfold pauliSign
  rw [Finset.abs_prod]
  have hl (w : W) : |localSign (s w) (h w)|=1 := by
    unfold localSign
    split_ifs <;> norm_num
  simp_rw [hl]
  simp

theorem pauli_trace_probability_bound (ρ σ : Density (Basis W)) (ε : ℝ) (s : W → Fin 4)
    (hp : ∀ h,|outcomeProbability (tomographyPOVM s) h ρ-outcomeProbability (tomographyPOVM s) h σ|≤ε) :
    ‖Matrix.trace (pauliTensor s*(ρ.matrix-σ.matrix))‖≤(Fintype.card (Basis W) : ℝ)*ε := by
  rw [Matrix.mul_sub,Matrix.trace_sub,pauli_trace_from_probabilities,pauli_trace_from_probabilities,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have he : (∑ h,pauliSign s h*outcomeProbability (tomographyPOVM s) h ρ)-
      (∑ h,pauliSign s h*outcomeProbability (tomographyPOVM s) h σ)=
        ∑ h,pauliSign s h*(outcomeProbability (tomographyPOVM s) h ρ-outcomeProbability (tomographyPOVM s) h σ) := by
    simp [mul_sub,Finset.sum_sub_distrib]
  rw [he]
  calc
    _≤∑ h : Basis W,|pauliSign s h*(outcomeProbability (tomographyPOVM s) h ρ-outcomeProbability (tomographyPOVM s) h σ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _ : Basis W,ε := by
      apply Finset.sum_le_sum
      intro h _
      simpa only [abs_mul,pauli_sign_abs,one_mul] using hp h
    _=_ := by simp [nsmul_eq_mul]

/-- Explicit conversion from probability-coordinate precision to full complex
matrix-entry precision. This dimension-dependent constant is not suppressed. -/
theorem density_entry_probability_bound (ρ σ : Density (Basis W)) (ε : ℝ) (hε : 0≤ε)
    (hp : ∀ s : W → Fin 4,∀ h,
      |outcomeProbability (tomographyPOVM s) h ρ-outcomeProbability (tomographyPOVM s) h σ|≤ε)
    (a b : Basis W) :
    ‖ρ.matrix a b-σ.matrix a b‖≤(Fintype.card (W → Fin 4) : ℝ)*ε := by
  let M := ρ.matrix-σ.matrix
  have he := congrArg (fun P : CMatrix (Basis W) (Basis W) => P a b) (pauli_matrix_reconstruction M)
  have hnorm := congrArg norm he
  have hd : 0<(Fintype.card (Basis W) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : ‖∑ s : W → Fin 4,Matrix.trace (pauliTensor s*M)*(pauliTensor s a b)‖≤
      (Fintype.card (W → Fin 4) : ℝ)*((Fintype.card (Basis W) : ℝ)*ε) := by
    calc
      _≤∑ s : W → Fin 4,‖Matrix.trace (pauliTensor s*M)*(pauliTensor s a b)‖ := norm_sum_le _ _
      _≤∑ _ : W → Fin 4,(Fintype.card (Basis W) : ℝ)*ε := by
        apply Finset.sum_le_sum
        intro s _
        rw [norm_mul]
        calc
          _≤‖Matrix.trace (pauliTensor s*M)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (pauli_tensor_entry_norm s a b)
          _≤_ := pauli_trace_probability_bound ρ σ ε s (hp s)
      _=_ := by simp [nsmul_eq_mul]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hnorm
  rw [norm_mul,Complex.norm_natCast] at hnorm
  have hmain : (Fintype.card (Basis W) : ℝ)*‖ρ.matrix a b-σ.matrix a b‖≤
      (Fintype.card (W → Fin 4) : ℝ)*((Fintype.card (Basis W) : ℝ)*ε) := by
    change (Fintype.card (Basis W) : ℝ)*‖M a b‖≤_
    rw [← hnorm]
    exact hb
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _≤_ := hmain
    _=_ := by ring

theorem same_local_profile_matrix_bound {k N : ℕ} (hN : 0<N)
    (ρ σ : Density (Basis W)) (he : localProfile k N ρ=localProfile k N σ)
    (A : Finset W) (hA : A.card≤k) (a b : Basis (Selected A)) :
    ‖(fewBodyDensity A ρ).matrix a b-(fewBodyDensity A σ).matrix a b‖≤
      (Fintype.card (Selected A → Fin 4) : ℝ)/(N : ℝ) := by
  have hn : 0<(N : ℝ) := by exact_mod_cast hN
  have hp (s : Selected A → Fin 4) (h : Basis (Selected A)) :=
    (same_local_profile_probability_close hN ρ σ he (⟨⟨A,hA⟩,s,h⟩ : LocalProbe W k)).le
  simpa only [div_eq_mul_inv,one_div,one_mul] using
    density_entry_probability_bound (fewBodyDensity A ρ) (fewBodyDensity A σ) (1/(N : ℝ)) (by positivity) hp a b

end SixBirdsBH.Architecture
