import SixBirdsBH.Evaporation.PureStates

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def referenceRegroup (I C : Type*) : ((I × I) × C) ≃ (I × (I × C)) where
  toFun p := (p.1.2,(p.1.1,p.2))
  invFun p := ((p.2.1,p.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {I C : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype C] [DecidableEq C]

theorem bell_spectator_reference (σ : Density C) :
    (((bellDensity I).tensor σ).reindex (referenceRegroup I C)).marginalRight =
      maximallyMixed I := by
  apply density_ext
  ext i j
  change (∑ p : I × C, (bellDensity I).matrix (p.1,i) (p.1,j) * σ.matrix p.2 p.2) = _
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
  have ht : (∑ c, σ.matrix c c) = 1 := σ.trace_one
  rw [ht]
  simp only [mul_one]
  have hs : ∀ a, (bellDensity I).matrix (a,i) (a,j) = (bellDensity I).matrix (i,a) (j,a) := by
    intro a
    exact congrArg (fun τ : Density (I × I) => τ.matrix (i,a) (j,a)) (bellDensity_swap I)
  simp_rw [hs]
  exact congrArg (fun τ : Density I => τ.matrix i j) (bellDensity_marginal I)

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def quantumSeedEquiv : Basis (QuantumWires D F Z) ≃ ((Basis D × Basis D) × Basis (F ⊕ Z)) :=
  (sumBasisEquiv (D ⊕ D) (F ⊕ Z)).trans
    (Equiv.prodCongr (sumBasisEquiv D D) (Equiv.refl _))

theorem quantumConditioned_seed (f : F → Bool) :
    (quantumConditioned (D:=D) (Z:=Z) f).reindex quantumSeedEquiv =
      (bellDensity (Basis D)).tensor (basisState (flagWord (formationFlags (Z:=Z) f))) := by
  apply density_ext
  ext a b
  rfl

def quantumReferenceEquiv : Basis (QuantumWires D F Z) ≃ (Basis D × (Basis D × Basis (F ⊕ Z))) :=
  quantumSeedEquiv.trans (referenceRegroup _ _)

theorem quantumConditioned_reference (f : F → Bool) :
    ((quantumConditioned (D:=D) (Z:=Z) f).reindex quantumReferenceEquiv).marginalRight =
      maximallyMixed (Basis D) := by
  unfold quantumReferenceEquiv
  rw [← density_reindex_trans, quantumConditioned_seed]
  exact bell_spectator_reference _

/-- At full physical emission the radiation entropy is m=|D|, for every
physical unitary with Ref untouched. The initial reference state and full
purity are derived from the actual conditioned constructor. -/
theorem quantum_full_emission_entropy (f : F → Bool)
    (V : CMatrix (Basis D × Basis (F ⊕ Z)) (Basis D × Basis (F ⊕ Z))) (hV : IsEncoding V) :
    renyiTwoBits
      ((interiorEvolution ((quantumConditioned (D:=D) (Z:=Z) f).reindex quantumReferenceEquiv) V hV).reindex
        (Equiv.prodComm (Basis D) (Basis D × Basis (F ⊕ Z)))).marginalRight = Fintype.card D := by
  have hp := (quantumConditioned_hasPureKet (D:=D) (Z:=Z) f).reindex quantumReferenceEquiv
  have hu := hp.encode (1 ⊗ₖ V) (local_product_isometry 1 V (by simp [IsEncoding]) hV)
  change HasPureKet (interiorEvolution _ V hV) at hu
  rw [← hu.marginal_entropy, interiorEvolution_marginal, quantumConditioned_reference]
  exact maximallyMixed_qubits_entropy D

end SixBirdsBH.Evaporation
