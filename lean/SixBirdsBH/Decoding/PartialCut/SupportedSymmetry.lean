import SixBirdsBH.Recovery.CoherentStabilizer

/-! Direct actual-Pauli symmetry bridge for the partial-cut compiler.
No coefficient enumeration or decoder existence is supplied. The remaining
source application must construct the Bell-attached, physically evolved
Pauli and prove this actual full-density symmetry and its support. -/

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {R A C : Type*} [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem actual_supported_pauli_reference_symmetry
    (ρ : Density (Basis R × (Basis A × Basis C)))
    (p : Pauli ((R ⊕ C) ⊕ A)) (hp : p.rightPart.TrivialBits)
    (hs : relocate rcaBasisChart p.matrix * ρ.matrix *
      (relocate rcaBasisChart p.matrix)ᴴ = ρ.matrix) :
    referenceEncode (referenceAccess ρ) p.leftPart.leftPart.matrix
      p.leftPart.leftPart.isometry = referenceAccess ρ := by
  rw [rca_pauli_local p hp] at hs
  have hh := congrArg (fun M => partialTraceRight
    (relocate (Equiv.prodAssoc (Basis R) (Basis A) (Basis C)).symm M)) hs
  dsimp only at hh
  rw [relocate_mul, relocate_mul, relocate_adjoint, rca_unitary_assoc,
    partialTraceRight_local_isometry _ _ p.leftPart.rightPart.isometry] at hh
  apply density_ext
  exact hh

/-- This is the exact reference-label conclusion needed for source cleaning.
The only substantive application inputs are the actual source's injective
response and the constructed supported-Pauli matrix symmetry. -/
theorem actual_supported_pauli_reference_trivial
    (ρ : Density (Basis R × (Basis A × Basis C)))
    (hinj : Function.Injective (encodedOperator (referenceAccess ρ)))
    (p : Pauli ((R ⊕ C) ⊕ A)) (hp : p.rightPart.TrivialBits)
    (hs : relocate rcaBasisChart p.matrix * ρ.matrix *
      (relocate rcaBasisChart p.matrix)ᴴ = ρ.matrix) :
    p.leftPart.leftPart.TrivialBits := by
  exact pauli_scalar_trivial _ (reference_symmetry_scalar _ hinj _ _
    (actual_supported_pauli_reference_symmetry ρ p hp hs))

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.actual_supported_pauli_reference_symmetry
#print axioms SixBirdsBH.Decoding.PartialCut.actual_supported_pauli_reference_trivial
