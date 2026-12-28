import SixBirdsBH.Evaporation.FormationRegisters

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

/-- This is the complete flag catalog, not an injection selecting some words. -/
def flagWordEquiv (W : Type*) : (W → Bool) ≃ Basis W :=
  Equiv.piCongrRight (fun _ => finTwoEquiv.symm)

theorem flagWordEquiv_apply {W : Type*} (f : W → Bool) : flagWordEquiv W f = flagWord f := by
  funext w
  change finTwoEquiv.symm (f w) = if f w then 1 else 0
  cases f w <;> rfl

def formationRetainedRegroup (I J K : Type*) :
    (((I × I) × K) × J) ≃ ((I × I) × (J × K)) where
  toFun p := (p.1.1,(p.2,p.1.2))
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def formationRetainedEquiv :
    (((Basis D × Basis D) × Basis Z) × Basis F) ≃ Basis (QuantumWires D F Z) :=
  (formationRetainedRegroup (Basis D) (Basis F) (Basis Z)).trans
    ((Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv F Z).symm).trans quantumSeedEquiv.symm)

def quantumFormationBase : Density ((Basis D × Basis D) × Basis Z) :=
  (bellDensity (Basis D)).tensor (basisState (zeroWord Z))

/-- Uniformly unknown formation, retaining the diary reference. -/
def quantumFormationAverage : Density (Basis (QuantumWires D F Z)) :=
  (formationAverage (F:=Basis F) (quantumFormationBase (D:=D) (Z:=Z))).reindex
    formationRetainedEquiv

/-- E_F is a separate, final register. This constructor is a full pure state,
including the separate diary reference and all formation-environment degrees. -/
def quantumFormationPurified : Density (Basis (QuantumWires D F Z) × Basis F) :=
  (formationPurified (F:=Basis F) (quantumFormationBase (D:=D) (Z:=Z))).reindex
    (Equiv.prodCongr formationRetainedEquiv (Equiv.refl _))

theorem quantumFormationPurified_marginal :
    (quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).marginalRight =
      quantumFormationAverage := by
  unfold quantumFormationPurified quantumFormationAverage
  rw [density_marginal_reindex_prod, formationPurified_marginal]

/-- Explicit return from one complete formation basis word to the original
conditioned quantum catalog. No quantum-diary label is introduced. -/
theorem quantumConditioned_formation_basis (f : F → Bool) :
    (((quantumFormationBase (D:=D) (Z:=Z)).tensor (basisState (flagWord f))).reindex
      formationRetainedEquiv) = quantumConditioned f := by
  apply density_ext
  ext a b
  change ((bellDensity (Basis D)).matrix (quantumSeedEquiv a).1 (quantumSeedEquiv b).1 *
    (basisState (zeroWord Z)).matrix
      (fun z => (quantumSeedEquiv a).2 (.inr z))
      (fun z => (quantumSeedEquiv b).2 (.inr z))) *
    (basisState (flagWord f)).matrix
      (fun x => (quantumSeedEquiv a).2 (.inl x))
      (fun x => (quantumSeedEquiv b).2 (.inl x)) =
    (bellDensity (Basis D)).matrix (quantumSeedEquiv a).1 (quantumSeedEquiv b).1 *
      (basisState (flagWord (formationFlags (Z:=Z) f))).matrix
        (quantumSeedEquiv a).2 (quantumSeedEquiv b).2
  simp only [basisState, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply]
  have hh (w : Basis (F ⊕ Z)) :
      w = flagWord (formationFlags (Z:=Z) f) ↔
        (fun z => w (.inr z)) = zeroWord Z ∧ (fun x => w (.inl x)) = flagWord f := by
    constructor
    · intro h
      subst w
      exact ⟨rfl,rfl⟩
    · rintro ⟨hz,hf⟩
      funext x
      cases x with
      | inl x => exact congrFun hf x
      | inr z => exact congrFun hz z
  simp only [hh]
  split_ifs <;> simp_all

theorem quantumFormationAverage_catalog_matrix :
    (quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f : F → Bool,
        (quantumConditioned (D:=D) (Z:=Z) f).matrix := by
  have hc : Fintype.card (Basis F) = Fintype.card (F → Bool) :=
    Fintype.card_congr (flagWordEquiv F).symm
  have hs : (∑ b : Basis F,
      (((quantumFormationBase (D:=D) (Z:=Z)).tensor (basisState b)).reindex
        formationRetainedEquiv).matrix) =
        ∑ f : F → Bool, (quantumConditioned (D:=D) (Z:=Z) f).matrix := by
    rw [← Equiv.sum_comp (flagWordEquiv F)]
    apply Finset.sum_congr rfl
    intro f _
    rw [flagWordEquiv_apply, quantumConditioned_formation_basis]
  rw [← hs]
  unfold quantumFormationAverage
  change (formationAverage (quantumFormationBase (D:=D) (Z:=Z))).matrix.submatrix
    formationRetainedEquiv.symm formationRetainedEquiv.symm = _
  rw [formationAverage_matrix, hc]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Density.reindex]

theorem quantumFormationAverage_evolved_catalog_matrix
    (U : CMatrix (Basis (QuantumWires D F Z)) (Basis (QuantumWires D F Z)))
    (hU : IsEncoding U) :
    ((quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).encode U hU).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f : F → Bool,
        ((quantumConditioned (D:=D) (Z:=Z) f).encode U hU).matrix := by
  change U*(quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).matrix*Uᴴ = _
  rw [quantumFormationAverage_catalog_matrix, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  rfl

theorem quantumFormationPurified_evolved_marginal
    (U : CMatrix (Basis (QuantumWires D F Z)) (Basis (QuantumWires D F Z)))
    (hU : IsEncoding U) :
    ((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).encode
      (U ⊗ₖ (1 : CMatrix (Basis F) (Basis F)))
      (local_product_isometry U 1 hU (by simp [IsEncoding]))).marginalRight =
      (quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).encode U hU := by
  classical
  apply density_ext
  change partialTraceRight ((U ⊗ₖ (1 : CMatrix (Basis F) (Basis F))) * _ *
    (U ⊗ₖ (1 : CMatrix (Basis F) (Basis F)))ᴴ) = _
  rw [partialTraceRight_local_isometry U (1 : CMatrix (Basis F) (Basis F))
    (by simp [IsEncoding])]
  change U*(quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).marginalRight.matrix*Uᴴ =
    U*(quantumFormationAverage (D:=D) (F:=F) (Z:=Z)).matrix*Uᴴ
  rw [quantumFormationPurified_marginal]

def physicalSeedEquiv : Basis (ClassicalWires D F Z) ≃ (Basis D × (Basis F × Basis Z)) :=
  (sumBasisEquiv D (F ⊕ Z)).trans
    (Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv F Z))

def quantumFormationReferenceEquiv :
    (Basis (QuantumWires D F Z) × Basis F) ≃
      ((Basis D × Basis F) × Basis (ClassicalWires D F Z)) :=
  (Equiv.prodCongr formationRetainedEquiv.symm (Equiv.refl _)).trans
    ((formationReferenceRegroup (Basis D) (Basis F) (Basis Z)).trans
      (Equiv.prodCongr (Equiv.refl _) physicalSeedEquiv.symm))

theorem quantumFormationPurified_reference :
    ((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
      quantumFormationReferenceEquiv).marginalRight = maximallyMixed (Basis D × Basis F) := by
  classical
  unfold quantumFormationReferenceEquiv
  rw [← density_reindex_trans, ← density_reindex_trans]
  unfold quantumFormationPurified
  rw [show Equiv.prodCongr (formationRetainedEquiv (D:=D) (F:=F) (Z:=Z)).symm
      (Equiv.refl (Basis F)) =
    (Equiv.prodCongr formationRetainedEquiv (Equiv.refl (Basis F))).symm from rfl,
    density_reindex_symm, density_marginal_reindex_prod]
  exact formationPurified_reference _

theorem quantumFormationPurified_hasPureKet :
    HasPureKet (quantumFormationPurified (D:=D) (F:=F) (Z:=Z)) := by
  classical
  have hD : HasPureKet (bellDensity (Basis D)) := ⟨_,rfl⟩
  have hF : HasPureKet (bellDensity (Basis F)) := ⟨_,rfl⟩
  exact (((hD.tensor (basisState_hasPureKet (zeroWord Z))).tensor hF).reindex _).reindex _

/-- Full-emission entropy of the formation-averaged physical radiation is
m+k, under any physical isometry, with Ref and E_F both untouched. -/
theorem quantumFormation_full_emission_entropy
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    renyiTwoBits
      ((interiorEvolution ((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
        quantumFormationReferenceEquiv) V hV).reindex
          (Equiv.prodComm _ _)).marginalRight =
        (Fintype.card D : ℝ) + Fintype.card F := by
  have hp := (quantumFormationPurified_hasPureKet (D:=D) (F:=F) (Z:=Z)).reindex
    quantumFormationReferenceEquiv
  have hu := hp.encode (1 ⊗ₖ V) (local_product_isometry 1 V (by simp [IsEncoding]) hV)
  change HasPureKet (interiorEvolution _ V hV) at hu
  rw [← hu.marginal_entropy, interiorEvolution_marginal, quantumFormationPurified_reference]
  exact maximallyMixed_qubit_product_entropy D F

end SixBirdsBH.Evaporation
