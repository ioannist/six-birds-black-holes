import SixBirdsBH.Evaporation.ScheduleDynamics

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

def splitComplementBasis (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    (Basis (Hole order t) × Basis E) ≃
      ((Basis (Hole order (t+1)) × Basis E) × Qubit) :=
  (sumBasisEquiv _ _).symm.trans
    ((complementSuccessorBasis order t ht).trans
      (Equiv.prodCongr (sumBasisEquiv _ _) (Equiv.refl _)))

omit [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E] in
theorem schedule_emission_diagram (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    (LegalSchedule.chart (E:=E) order t).trans
      ((Equiv.prodCongr (Equiv.refl _) (splitComplementBasis order t ht)).trans
        (emissionRegroup _ _ Qubit)) =
    (LegalSchedule.chart (E:=E) order (t+1)).trans
      (Equiv.prodCongr (radiationSuccessorBasis order t ht) (Equiv.refl _)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · apply Prod.ext <;> rfl

namespace LegalSchedule
variable {order : P ≃ Fin n}

theorem entropy_of_le (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : t ≤ n) :
    S.entropy ρ t = renyiTwoBits (S.atCut ρ t).marginalRight := by
  exact congrArg (fun j : ℕ => renyiTwoBits (S.atCut ρ j).marginalRight)
    (show min t n = t by omega)

/-- The one-bit step on the actual cumulative legal circuit and actual moving
cut. Full purity comes from the initial density, not a supplied entropy bound. -/
theorem entropy_step (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (hρ : HasPureKet ρ) (t : ℕ) (ht : t < n) :
    S.entropy ρ t - 1 ≤ S.entropy ρ (t+1) ∧
      S.entropy ρ (t+1) ≤ S.entropy ρ t + 1 := by
  let e := Equiv.prodCongr (Equiv.refl (Basis (Radiation order t)))
    (splitComplementBasis (E:=E) order t ht)
  let τ := ((S.state ρ (t+1)).reindex (chart order t)).reindex e
  have hp := ((S.state_hasPureKet hρ (t+1)).reindex (chart order t)).reindex e
  obtain ⟨v,hv⟩ := hp
  have hs := pure_one_qubit_emission_step τ (fun a b => v (a,b)) hv
  have hpre : renyiTwoBits τ.marginalRight = S.entropy ρ t := by
    rw [S.entropy_of_le ρ t (by omega)]
    change renyiTwoBits (((S.state ρ (t+1)).reindex (chart order t)).reindex e).marginalRight = _
    rw [density_marginal_reindex_prod, S.radiation_preserved_before_emission ρ t ht]
    rfl
  have hfull : τ.reindex (emissionRegroup _ _ Qubit) =
      (S.atCut ρ (t+1)).reindex
        (Equiv.prodCongr (radiationSuccessorBasis order t ht) (Equiv.refl _)) := by
    change (((S.state ρ (t+1)).reindex (chart order t)).reindex e).reindex _ = _
    rw [density_reindex_trans, density_reindex_trans]
    change (S.state ρ (t+1)).reindex ((chart order t).trans (e.trans _)) = _
    rw [schedule_emission_diagram]
    rfl
  have hpost : renyiTwoBits (τ.reindex (emissionRegroup _ _ Qubit)).marginalRight =
      S.entropy ρ (t+1) := by
    rw [hfull, density_marginal_reindex_prod, renyiTwoBits_reindex,
      S.entropy_of_le ρ (t+1) (by omega)]
  rwa [hpre,hpost] at hs

theorem entropy_nonneg (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    0 ≤ S.entropy ρ t := renyiTwoBits_nonneg _

theorem entropy_le_radiation (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (ht : t ≤ n) : S.entropy ρ t ≤ t := by
  rw [S.entropy_of_le ρ t ht]
  have h := renyiTwoBits_le_qubits (S.atCut ρ t).marginalRight
  rwa [radiation_card order t ht] at h

theorem entropy_initial_zero (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    S.entropy ρ 0 = 0 := by
  apply le_antisymm
  · simpa using S.entropy_le_radiation ρ 0 (by omega)
  · exact S.entropy_nonneg ρ 0

end LegalSchedule

theorem renyiTwoBits_le_wire_product {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Density (Basis A × Basis B)) :
    renyiTwoBits ρ ≤ (Fintype.card A : ℝ) + Fintype.card B := by
  have h := renyiTwoBits_le_log_card ρ
  have hd : Fintype.card (Basis A × Basis B) = 2 ^ (Fintype.card A + Fintype.card B) := by
    simp [Basis,Qubit,pow_add]
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simpa [hlog,Nat.cast_add] using h

namespace LegalSchedule
variable {order : P ≃ Fin n}

theorem entropy_le_complement (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (hρ : HasPureKet ρ) (t : ℕ) (ht : t ≤ n) :
    S.entropy ρ t ≤ (n : ℝ) - t + Fintype.card E := by
  rw [S.entropy_of_le ρ t ht]
  have hp := (S.state_hasPureKet hρ t).reindex (chart order t)
  change HasPureKet (S.atCut ρ t) at hp
  rw [hp.marginal_entropy]
  have h := renyiTwoBits_le_wire_product
    ((S.atCut ρ t).reindex (Equiv.prodComm _ _)).marginalRight
  rw [hole_card] at h
  simpa only [Nat.cast_sub ht] using h

end LegalSchedule
end SixBirdsBH.Evaporation
