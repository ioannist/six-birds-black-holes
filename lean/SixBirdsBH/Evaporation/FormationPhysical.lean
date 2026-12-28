import SixBirdsBH.Evaporation.Formation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def referenceEnvironmentRegroup (R P E : Type*) : ((R × P) × E) ≃ ((R × E) × P) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {R P E : Type*} [Fintype R] [DecidableEq R]
  [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

omit [DecidableEq R] [DecidableEq P] [DecidableEq E] in
theorem reference_environment_trace (ρ : Density ((R × P) × E)) :
    ((ρ.reindex (referenceEnvironmentRegroup R P E)).reindex
      (Equiv.prodComm (R × E) P)).marginalRight =
    (ρ.marginalRight.reindex (Equiv.prodComm R P)).marginalRight := by
  apply density_ext
  ext p q
  change (∑ re : R × E, ρ.matrix ((re.1,p),re.2) ((re.1,q),re.2)) =
    ∑ r : R, ∑ e : E, ρ.matrix ((r,p),e) ((r,q),e)
  rw [Fintype.sum_prod_type]

theorem interiorEvolution_physical_marginal (ρ : Density (R × P))
    (V : CMatrix P P) (hV : IsEncoding V) :
    ((interiorEvolution ρ V hV).reindex (Equiv.prodComm R P)).marginalRight =
      ((ρ.reindex (Equiv.prodComm R P)).marginalRight).encode V hV := by
  have hs : relocate (Equiv.prodComm R P) ((1 : CMatrix R R) ⊗ₖ V) =
      V ⊗ₖ (1 : CMatrix R R) := by
    ext ⟨p,r⟩ ⟨q,s⟩
    simp [relocate, mul_comm]
  unfold interiorEvolution
  rw [density_reindex_encode]
  apply density_ext
  change partialTraceRight (_ * (ρ.reindex (Equiv.prodComm R P)).matrix * _) = _
  rw [hs, partialTraceRight_local_isometry V (1 : CMatrix R R) (by simp [IsEncoding])]
  rfl

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def quantumPhysicalReferenceEquiv : Basis (QuantumWires D F Z) ≃
    (Basis D × Basis (ClassicalWires D F Z)) :=
  quantumReferenceEquiv.trans
    (Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv D (F ⊕ Z)).symm)

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] in
/-- The full-source reference split is compatible with first tracing E_F and
then using the original quantum-diary physical/reference split. -/
theorem quantumFormation_reference_diagram :
    quantumFormationReferenceEquiv (D:=D) (F:=F) (Z:=Z) =
      (Equiv.prodCongr quantumPhysicalReferenceEquiv (Equiv.refl (Basis F))).trans
        (referenceEnvironmentRegroup (Basis D) (Basis (ClassicalWires D F Z)) (Basis F)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  · funext w
    rcases w with d | (f | z) <;> rfl

theorem quantumFormation_physical_marginal :
    (((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
      quantumFormationReferenceEquiv).reindex (Equiv.prodComm _ _)).marginalRight =
    (((quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).reindex
      quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).marginalRight := by
  rw [quantumFormation_reference_diagram, ← density_reindex_trans,
    reference_environment_trace, density_marginal_reindex_prod,
    quantumFormationPurified_marginal]

/-- The m+k return on the actual uniform catalog mixture, with V acting only
on physical diary/formation/zero wires. Both inaccessible registers were
traced by a proved commuting diagram, not identified with physical wires. -/
theorem quantumFormationAverage_full_physical_entropy
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    renyiTwoBits
      (((((quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).reindex
        quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).marginalRight).encode V hV) =
      (Fintype.card D : ℝ) + Fintype.card F := by
  rw [← quantumFormation_physical_marginal, ← interiorEvolution_physical_marginal]
  exact quantumFormation_full_emission_entropy V hV

theorem quantumConditioned_full_physical_entropy (f : F → Bool)
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    renyiTwoBits
      ((interiorEvolution ((quantumConditioned (D:=D) (Z:=Z) f).reindex
        quantumPhysicalReferenceEquiv) V hV).reindex (Equiv.prodComm _ _)).marginalRight =
      Fintype.card D := by
  have hp := (quantumConditioned_hasPureKet (D:=D) (Z:=Z) f).reindex
    quantumPhysicalReferenceEquiv
  have hu := hp.encode (1 ⊗ₖ V) (local_product_isometry 1 V (by simp [IsEncoding]) hV)
  change HasPureKet (interiorEvolution _ V hV) at hu
  rw [← hu.marginal_entropy, interiorEvolution_marginal]
  unfold quantumPhysicalReferenceEquiv
  rw [← density_reindex_trans, density_marginal_reindex_prod, quantumConditioned_reference]
  exact maximallyMixed_qubits_entropy D

end SixBirdsBH.Evaporation
