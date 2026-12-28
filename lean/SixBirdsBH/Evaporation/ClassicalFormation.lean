import SixBirdsBH.Evaporation.FormationPhysical

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem renyiTwoBits_reindex (ρ : Density I) (e : I ≃ J) :
    renyiTwoBits (ρ.reindex e) = renyiTwoBits ρ := by
  rw [renyiTwoBits_eq_purity, renyiTwoBits_eq_purity]
  have ht (M : CMatrix I I) : Matrix.trace (relocate e M) = Matrix.trace M :=
    Equiv.sum_comp e.symm (fun i => M i i)
  change -Real.log ((Matrix.trace (relocate e ρ.matrix * relocate e ρ.matrix)).re) / _ = _
  rw [← relocate_mul, ht]

theorem renyiTwoBits_encode (ρ : Density I) (U : CMatrix I I) (hU : IsEncoding U) :
    renyiTwoBits (ρ.encode U hU) = renyiTwoBits ρ := by
  unfold renyiTwoBits
  rw [show (ρ.encode U hU).matrix = U*ρ.matrix*Uᴴ from rfl,
    renyiEntropy_isometry 2 (by norm_num) U hU ρ.matrix ρ.positive.isHermitian]

theorem basisState_tensor (a : I) (b : J) :
    (basisState a).tensor (basisState b) = basisState (a,b) := by
  apply density_ext
  ext ⟨c,d⟩ ⟨e,f⟩
  simp [basisState, Density.pure, Density.tensor, Matrix.vecMulVec, Prod.mk.injEq,
    mul_ite]
  split_ifs <;> simp_all

variable [Nonempty J]

theorem formationAverage_entropy_of_pure (ρ : Density I) (hρ : HasPureKet ρ) :
    renyiTwoBits (formationAverage (F:=J) ρ) = Real.log (Fintype.card J) / Real.log 2 := by
  have hp : purity (formationAverage (F:=J) ρ) = purity (maximallyMixed J) := by
    unfold purity
    change (Matrix.trace ((ρ.matrix ⊗ₖ (maximallyMixed J).matrix) *
      (ρ.matrix ⊗ₖ (maximallyMixed J).matrix))).re = _
    rw [← Matrix.mul_kronecker_mul, hρ.idempotent, Matrix.trace_kronecker,
      ρ.trace_one, one_mul]
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity (formationAverage (F:=J) ρ)) / _ = _
  rw [hp, maximallyMixed_purity, Real.log_inv, neg_neg]

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def classicalFormationRetainedEquiv :
    ((Basis D × Basis Z) × Basis F) ≃ Basis (ClassicalWires D F Z) :=
  (show ((Basis D × Basis Z) × Basis F) ≃ (Basis D × (Basis F × Basis Z)) from
    { toFun := fun p => (p.1.1,(p.2,p.1.2))
      invFun := fun p => ((p.1,p.2.2),p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans physicalSeedEquiv.symm

def classicalFormationAverage (d : D → Bool) : Density (Basis (ClassicalWires D F Z)) :=
  (formationAverage (F:=Basis F) (basisState (flagWord d,zeroWord Z))).reindex
    classicalFormationRetainedEquiv

def classicalFormationPurified (d : D → Bool) :
    Density (Basis (ClassicalWires D F Z) × Basis F) :=
  (formationPurified (F:=Basis F) (basisState (flagWord d,zeroWord Z))).reindex
    (Equiv.prodCongr classicalFormationRetainedEquiv (Equiv.refl _))

theorem classicalFormationPurified_marginal (d : D → Bool) :
    (classicalFormationPurified (F:=F) (Z:=Z) d).marginalRight =
      classicalFormationAverage d := by
  unfold classicalFormationPurified classicalFormationAverage
  rw [density_marginal_reindex_prod, formationPurified_marginal]

theorem classicalConditioned_formation_basis (d : D → Bool) (f : F → Bool) :
    (((basisState (flagWord d,zeroWord Z)).tensor (basisState (flagWord f))).reindex
      classicalFormationRetainedEquiv) = classicalConditioned d f := by
  rw [basisState_tensor, basisState_reindex]
  change basisState _ = basisState (flagWord (classicalFlags d f))
  congr 1
  funext w
  rcases w with d | (f | z) <;> rfl

theorem classicalFormationAverage_catalog_matrix (d : D → Bool) :
    (classicalFormationAverage (F:=F) (Z:=Z) d).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f : F → Bool,
        (classicalConditioned (Z:=Z) d f).matrix := by
  have hc : Fintype.card (Basis F) = Fintype.card (F → Bool) :=
    Fintype.card_congr (flagWordEquiv F).symm
  have hs : (∑ b : Basis F,
      (((basisState (flagWord d,zeroWord Z)).tensor (basisState b)).reindex
        classicalFormationRetainedEquiv).matrix) =
        ∑ f : F → Bool, (classicalConditioned (Z:=Z) d f).matrix := by
    rw [← Equiv.sum_comp (flagWordEquiv F)]
    apply Finset.sum_congr rfl
    intro f _
    rw [flagWordEquiv_apply, classicalConditioned_formation_basis]
  rw [← hs]
  unfold classicalFormationAverage
  change (formationAverage (basisState (flagWord d,zeroWord Z))).matrix.submatrix
    classicalFormationRetainedEquiv.symm classicalFormationRetainedEquiv.symm = _
  rw [formationAverage_matrix, hc]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Density.reindex]

theorem classicalFormationAverage_evolved_catalog_matrix (d : D → Bool)
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    ((classicalFormationAverage (F:=F) (Z:=Z) d).encode V hV).matrix =
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f : F → Bool,
        ((classicalConditioned (Z:=Z) d f).encode V hV).matrix := by
  change V*(classicalFormationAverage (F:=F) (Z:=Z) d).matrix*Vᴴ = _
  rw [classicalFormationAverage_catalog_matrix, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  rfl

theorem classicalFormationPurified_hasPureKet (d : D → Bool) :
    HasPureKet (classicalFormationPurified (F:=F) (Z:=Z) d) := by
  classical
  have hf : HasPureKet (bellDensity (Basis F)) := ⟨_,rfl⟩
  exact (((basisState_hasPureKet (flagWord d,zeroWord Z)).tensor hf).reindex _).reindex _

theorem classicalFormationPurified_evolved_marginal (d : D → Bool)
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    ((classicalFormationPurified (F:=F) (Z:=Z) d).encode
      (V ⊗ₖ (1 : CMatrix (Basis F) (Basis F)))
      (local_product_isometry V 1 hV (by simp [IsEncoding]))).marginalRight =
      (classicalFormationAverage (F:=F) (Z:=Z) d).encode V hV := by
  apply density_ext
  change partialTraceRight ((V ⊗ₖ (1 : CMatrix (Basis F) (Basis F))) * _ *
    (V ⊗ₖ (1 : CMatrix (Basis F) (Basis F)))ᴴ) = _
  rw [partialTraceRight_local_isometry V (1 : CMatrix (Basis F) (Basis F))
    (by simp [IsEncoding])]
  change V*(classicalFormationPurified (F:=F) (Z:=Z) d).marginalRight.matrix*Vᴴ =
    V*(classicalFormationAverage (F:=F) (Z:=Z) d).matrix*Vᴴ
  rw [classicalFormationPurified_marginal]

theorem classicalFormationAverage_full_emission_entropy (d : D → Bool)
    (V : CMatrix (Basis (ClassicalWires D F Z)) (Basis (ClassicalWires D F Z)))
    (hV : IsEncoding V) :
    renyiTwoBits ((classicalFormationAverage (F:=F) (Z:=Z) d).encode V hV) =
      Fintype.card F := by
  rw [renyiTwoBits_encode]
  unfold classicalFormationAverage
  rw [renyiTwoBits_reindex, formationAverage_entropy_of_pure _ (basisState_hasPureKet _)]
  exact (maximallyMixed_entropy (Basis F)).symm.trans (maximallyMixed_qubits_entropy F)

end SixBirdsBH.Evaporation
