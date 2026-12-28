import SixBirdsBH.Evaporation.PreparedEntropy

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W E R B : Type*} [Fintype W] [DecidableEq W]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def environmentCut (cut : W ≃ (R ⊕ B)) : (W ⊕ E) ≃ (R ⊕ (B ⊕ E)) :=
  (Equiv.sumCongr cut (Equiv.refl E)).trans (Equiv.sumAssoc R B E)

theorem environmentCut_basis (cut : W ≃ (R ⊕ B)) :
    (sumBasisEquiv W E).symm.trans (cutBasisEquiv (environmentCut (E:=E) cut)) =
      (Equiv.prodCongr (cutBasisEquiv cut) (Equiv.refl (Basis E))).trans
        ((Equiv.prodAssoc (Basis R) (Basis B) (Basis E)).trans
          (Equiv.prodCongr (Equiv.refl (Basis R)) (sumBasisEquiv B E).symm)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · funext r
    rfl
  · funext be
    cases be <;> rfl

theorem marginal_environmentCut (cut : W ≃ (R ⊕ B)) (ρ : Density (Basis W × Basis E)) :
    ((ρ.reindex (sumBasisEquiv W E).symm).reindex
      (cutBasisEquiv (environmentCut (E:=E) cut))).marginalRight =
      (ρ.marginalRight.reindex (cutBasisEquiv cut)).marginalRight := by
  rw [density_reindex_trans,environmentCut_basis]
  apply density_ext
  ext r s
  change (∑ be : Basis (B ⊕ E),ρ.matrix
      ((cutBasisEquiv cut).symm (r,fun b => be (.inl b)),fun e => be (.inr e))
      ((cutBasisEquiv cut).symm (s,fun b => be (.inl b)),fun e => be (.inr e))) =
    ∑ b : Basis B,∑ e : Basis E,ρ.matrix ((cutBasisEquiv cut).symm (r,b),e)
      ((cutBasisEquiv cut).symm (s,b),e)
  simpa only [Fintype.sum_prod_type] using (sumBasisEquiv B E).sum_comp
    (fun p => ρ.matrix ((cutBasisEquiv cut).symm (r,p.1),p.2)
      ((cutBasisEquiv cut).symm (s,p.1),p.2))

theorem evolved_marginal_environment (cut : W ≃ (R ⊕ B))
    (word : List (CliffordGate W)) (ρ : Density (Basis W × Basis E)) :
    (evolvedAtCut (environmentCut (E:=E) cut)
      (word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ E)))
      (ρ.reindex (sumBasisEquiv W E).symm)).marginalRight =
      (evolvedAtCut cut word ρ.marginalRight).marginalRight := by
  let U := cliffordCircuitMatrix word
  let hU := (cliffordCircuit_isClifford word).1
  let hfull := local_product_isometry U (1 : CMatrix (Basis E) (Basis E)) hU (by simp [IsEncoding])
  have he : (ρ.reindex (sumBasisEquiv W E).symm).encode
      (cliffordCircuitMatrix (word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ E))))
        (cliffordCircuit_isClifford _).1 =
      (ρ.encode (U ⊗ₖ 1) hfull).reindex (sumBasisEquiv W E).symm := by
    apply density_ext
    change cliffordCircuitMatrix _ * relocate (sumBasisEquiv W E).symm ρ.matrix *
      (cliffordCircuitMatrix _)ᴴ = relocate (sumBasisEquiv W E).symm ((U ⊗ₖ 1)*ρ.matrix*(U ⊗ₖ 1)ᴴ)
    rw [cliffordWord_map_inl]
    simp only [tensorOnSum,relocate_mul,relocate_adjoint]
    rfl
  have hm : (ρ.encode (U ⊗ₖ 1) hfull).marginalRight=ρ.marginalRight.encode U hU := by
    apply density_ext
    exact partialTraceRight_local_isometry U (1 : CMatrix (Basis E) (Basis E)) (by simp [IsEncoding]) ρ.matrix
  unfold evolvedAtCut
  rw [he,marginal_environmentCut,hm]

theorem prepared_purification_entropy_integral (ρ : Density (Basis W × Basis E))
    (hρ : HasCliffordPreparation (ρ.reindex (sumBasisEquiv W E).symm))
    (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧ renyiTwoBits (evolvedAtCut cut word ρ.marginalRight).marginalRight=s := by
  obtain ⟨s,hs,he⟩ := hρ.entropy_integral (environmentCut (E:=E) cut)
    (word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ E)))
  exact ⟨s,hs,by rwa [evolved_marginal_environment] at he⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem quantumFormationAverage_entropy_integral (cut : QuantumWires D F Z ≃ (R ⊕ B))
    (word : List (CliffordGate (QuantumWires D F Z))) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧
      renyiTwoBits (evolvedAtCut cut word (quantumFormationAverage (D:=D) (F:=F) (Z:=Z))).marginalRight=s := by
  have h := prepared_purification_entropy_integral (quantumFormationPurified (D:=D) (F:=F) (Z:=Z))
    quantumFormationPurified_prepared cut word
  rwa [quantumFormationPurified_marginal] at h

theorem classicalFormationAverage_entropy_integral (d : D → Bool)
    (cut : ClassicalWires D F Z ≃ (R ⊕ B)) (word : List (CliffordGate (ClassicalWires D F Z))) :
    ∃ s : ℕ,s ≤ Fintype.card R ∧
      renyiTwoBits (evolvedAtCut cut word (classicalFormationAverage (F:=F) (Z:=Z) d)).marginalRight=s := by
  have h := prepared_purification_entropy_integral (classicalFormationPurified (F:=F) (Z:=Z) d)
    (classicalFormationPurified_prepared d) cut word
  rwa [classicalFormationPurified_marginal] at h

end SixBirdsBH.Evaporation
