import SixBirdsBH.Limits.UniformPurity.Cut

/-! Pending focused kernel receipt. Actual radiation purity mean at EVERY
physical wire cut; all coefficient means are earned, not supplied fields. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {P R H : Type*} [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

theorem radiation_coefficient_mean (cut : P ≃ R ⊕ H) (ρ : Density (Basis P)) (s : R→Fin 4) :
    (∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
      (Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)).re^2)=
      if s=(fun _=>0) then 1 else
        ((Fintype.card (Basis P) : ℝ)*purity ρ-1)/
          ((Fintype.card (Basis P) : ℝ)^2-1) := by
  by_cases hs:s=(fun _=>0)
  · subst s
    rw [if_pos rfl]
    have ht (C : PhysicalNormalizerChannel P) :
        Matrix.trace (pauliTensor (fun _ : R=>0)*(cutRadiation cut C ρ).matrix)=1 := by
      rw [pauli_tensor_zero,Matrix.one_mul]
      exact (cutRadiation cut C ρ).trace_one
    simp_rw [ht]
    simpa using (uniformChannelLaw (W:=P)).total
  · rw [if_neg hs]
    exact radiation_noncentral_coefficient cut ρ s hs

/-- Positive-size global source: d=dim(radiation), N=dim(physical). No
normalizer-group cardinal, flat spectrum or radiation-moment premise. -/
theorem radiation_mean_purity [Nonempty P] (cut : P ≃ R ⊕ H) (ρ : Density (Basis P)) :
    (∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
      purity (cutRadiation cut C ρ))=
      (Fintype.card (Basis R) : ℝ)⁻¹ *
        (1+((Fintype.card (Basis R) : ℝ)^2-1)*
          (((Fintype.card (Basis P) : ℝ)*purity ρ-1)/
            ((Fintype.card (Basis P) : ℝ)^2-1))) := by
  let a : ℝ := ((Fintype.card (Basis P) : ℝ)*purity ρ-1)/
    ((Fintype.card (Basis P) : ℝ)^2-1)
  have hparseval (C : PhysicalNormalizerChannel P) :
      (Fintype.card (Basis R) : ℝ)*purity (cutRadiation cut C ρ)=
        ∑ s : R→Fin 4,(Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)).re^2 :=
    (density_pauli_parseval _).symm
  have h : (Fintype.card (Basis R) : ℝ)*
      (∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
        purity (cutRadiation cut C ρ))=
      ∑ s : R→Fin 4,if s=(fun _=>0) then 1 else a := by
    rw [Finset.mul_sum]
    calc
      _=∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
          ((Fintype.card (Basis R) : ℝ)*purity (cutRadiation cut C ρ)) := by
        apply Finset.sum_congr rfl
        intro C _
        ring
      _=∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
          (∑ s : R→Fin 4,(Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)).re^2) := by
        simp_rw [hparseval]
      _=∑ s : R→Fin 4,∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
          (Matrix.trace (pauliTensor s*(cutRadiation cut C ρ).matrix)).re^2 := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _=_ := by
        apply Finset.sum_congr rfl
        intro s _
        exact radiation_coefficient_mean cut ρ s
  have hs : (∑ s : R→Fin 4,if s=(fun _=>0) then (1 : ℝ) else a)=
      1+((Fintype.card (Basis R) : ℝ)^2-1)*a := by
    have hp (s : R→Fin 4) : (if s=(fun _=>0) then (1 : ℝ) else a)=
        a+(if s=(fun _=>0) then 1-a else 0) := by
      by_cases he:s=(fun _=>0) <;> simp [he] <;> ring
    simp_rw [hp]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [nsmul_eq_mul,tensor_label_card,Nat.cast_pow]
    ring
  rw [hs] at h
  have hd : (Fintype.card (Basis R) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card (Basis R) : ℝ)⁻¹,← div_eq_mul_inv]
  apply (eq_div_iff hd).2
  simpa only [mul_comm] using h

/-- Empty radiation has purity1 for every actual source, not a zero-denominator
specialization of the positive-size coefficient law. -/
theorem empty_radiation_purity [IsEmpty R] (cut : P ≃ R ⊕ H)
    (C : PhysicalNormalizerChannel P) (ρ : Density (Basis P)) :
    purity (cutRadiation cut C ρ)=1 := by
  have hc : Fintype.card (Basis R)=1 := by simp [Basis,Qubit]
  have hlo := inv_card_le_purity (cutRadiation cut C ρ)
  rw [hc] at hlo
  norm_num at hlo
  exact le_antisymm (purity_le_one _) hlo

/-- n=0 return: the actual empty physical carrier forces empty radiation;
its purity mean is1, with no division by N²-1. -/
theorem zero_physical_radiation_mean [IsEmpty P] (cut : P ≃ R ⊕ H) (ρ : Density (Basis P)) :
    (∑ C : PhysicalNormalizerChannel P,(uniformChannelLaw (W:=P)).mass C*
      purity (cutRadiation cut C ρ))=1 := by
  letI : IsEmpty R := ⟨fun r=>isEmptyElim (cut.symm (.inl r))⟩
  simp_rw [empty_radiation_purity]
  simpa using (uniformChannelLaw (W:=P)).total

#print axioms radiation_coefficient_mean
#print axioms radiation_mean_purity
#print axioms empty_radiation_purity
#print axioms zero_physical_radiation_mean
end SixBirdsBH.Limits.UniformPurity
