import SixBirdsBH.Evaporation.BellPreparation

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem classicalConditioned_prepared (d : D → Bool) (f : F → Bool) :
    HasCliffordPreparation (classicalConditioned (Z:=Z) d f) := basis_hasCliffordPreparation _

theorem quantumBaseline_prepared :
    HasCliffordPreparation (quantumBaseline (D:=D) (F:=F) (Z:=Z)) :=
  (bell_hasCliffordPreparation D).tensor HasCliffordPreparation.zero

theorem quantumConditioned_prepared (f : F → Bool) :
    HasCliffordPreparation (quantumConditioned (D:=D) (Z:=Z) f) :=
  (bell_hasCliffordPreparation D).tensor (basis_hasCliffordPreparation _)

def quantumPurificationRegroup (D F Z : Type*) :
    (((D ⊕ D) ⊕ Z) ⊕ (F ⊕ F)) ≃ (QuantumWires D F Z ⊕ F) where
  toFun
    | .inl (.inl dr) => .inl (.inl dr)
    | .inl (.inr z) => .inl (.inr (.inr z))
    | .inr (.inl f) => .inl (.inr (.inl f))
    | .inr (.inr e) => .inr e
  invFun
    | .inl (.inl dr) => .inl (.inl dr)
    | .inl (.inr (.inl f)) => .inr (.inl f)
    | .inl (.inr (.inr z)) => .inl (.inr z)
    | .inr e => .inr (.inr e)
  left_inv w := by rcases w with (dr | z) | (f | e) <;> rfl
  right_inv w := by rcases w with (dr | (f | z)) | e <;> rfl

/-- The actual full quantum formation purification, with separate Ref and
E_F coordinates, is a typed Clifford-prepared state. No trace or terminal
entropy value is substituted for the full-density identity. -/
theorem quantumFormationPurified_prepared :
    HasCliffordPreparation ((quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
      (sumBasisEquiv (QuantumWires D F Z) F).symm) := by
  have h := (((bell_hasCliffordPreparation D).tensor
    (HasCliffordPreparation.zero (W:=Z))).tensor (bell_hasCliffordPreparation F)).relabel
      (quantumPurificationRegroup D F Z)
  have he : (wireTensor (wireTensor (bellWireDensity D) (basisState (zeroWord Z)))
      (bellWireDensity F)).reindex (wireBasisEquiv (quantumPurificationRegroup D F Z)) =
      (quantumFormationPurified (D:=D) (F:=F) (Z:=Z)).reindex
        (sumBasisEquiv (QuantumWires D F Z) F).symm := by
    apply density_ext
    ext a b
    rfl
  rwa [he] at h

def classicalPurificationRegroup (D F Z : Type*) :
    ((D ⊕ Z) ⊕ (F ⊕ F)) ≃ (ClassicalWires D F Z ⊕ F) where
  toFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr z) => .inl (.inr (.inr z))
    | .inr (.inl f) => .inl (.inr (.inl f))
    | .inr (.inr e) => .inr e
  invFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr (.inl f)) => .inr (.inl f)
    | .inl (.inr (.inr z)) => .inl (.inr z)
    | .inr e => .inr (.inr e)
  left_inv w := by rcases w with (d | z) | (f | e) <;> rfl
  right_inv w := by rcases w with (d | (f | z)) | e <;> rfl

theorem classicalFormationPurified_prepared (d : D → Bool) :
    HasCliffordPreparation ((classicalFormationPurified (F:=F) (Z:=Z) d).reindex
      (sumBasisEquiv (ClassicalWires D F Z) F).symm) := by
  have h := (((basis_hasCliffordPreparation (flagWord d)).tensor
    (HasCliffordPreparation.zero (W:=Z))).tensor (bell_hasCliffordPreparation F)).relabel
      (classicalPurificationRegroup D F Z)
  have he : (wireTensor (wireTensor (basisState (flagWord d)) (basisState (zeroWord Z)))
      (bellWireDensity F)).reindex (wireBasisEquiv (classicalPurificationRegroup D F Z)) =
      (classicalFormationPurified (F:=F) (Z:=Z) d).reindex
        (sumBasisEquiv (ClassicalWires D F Z) F).symm := by
    unfold classicalFormationPurified formationPurified
    rw [← basisState_tensor]
    apply density_ext
    ext a b
    rfl
  rwa [he] at h

end SixBirdsBH.Evaporation
