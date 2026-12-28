import SixBirdsBH.Decoding.PartialCut.ClassicalFrame

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem classicalInputZ_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalInputZ S c J hs d).matrixᴴ = (classicalInputZ S c J hs d).matrix := by
  apply pauli_no_overlap_hermitian _ (classicalInputZ_phase S c J hs d)
  intro w
  rw [classicalInputZ_x_zero]
  rfl

theorem classicalPhysicalZ_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalPhysicalZ S c J hs d).matrixᴴ = (classicalPhysicalZ S c J hs d).matrix := by
  unfold classicalPhysicalZ
  rw [← pauliAfter_matrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,classicalInputZ_hermitian,Matrix.mul_assoc]

/-- Global Hermiticity of the actual signed radiation representative, with
its evolved phase retained. -/
theorem classicalRadiationZ_hermitian (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (classicalRadiationZ S c J hs d).matrixᴴ = (classicalRadiationZ S c J hs d).matrix := by
  classical
  have hp := supported_pauli_matrix_return _ _ (classicalPhysicalZ_supported S c J hs d)
  have hh := congrArg (relocate (physicalSelectionChart (accessSet (order:=order) c J)))
    (classicalPhysicalZ_hermitian S c J hs d)
  rw [relocate_adjoint,hp,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] at hh
  exact tensor_identity_injective _ _ hh

/-- The whole extracted classical logical-Z family commutes globally. No
compatibility of its individual one-wire factors is assumed. -/
theorem classicalRadiationZ_commute (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d e : D) :
    (classicalRadiationZ S c J hs d).matrix * (classicalRadiationZ S c J hs e).matrix =
      (classicalRadiationZ S c J hs e).matrix * (classicalRadiationZ S c J hs d).matrix := by
  apply pauli_pairing_zero_commute
  unfold classicalRadiationZ
  rw [pairing_accessPauli _ _ _ (classicalPhysicalZ_supported S c J hs d)]
  unfold classicalPhysicalZ
  rw [← wordBinary_actual,← wordBinary_actual,wordBinary_pairing]
  simp [labelPairing_apply,dotProduct,Pauli.binary,classicalInputZ_x_zero,bitValue]

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.classicalRadiationZ_hermitian
#print axioms SixBirdsBH.Decoding.PartialCut.classicalRadiationZ_commute
