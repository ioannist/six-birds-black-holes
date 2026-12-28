import SixBirdsBH.Evaporation.EmissionStep

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]

/-- Actual full-state ket factorization survives an arbitrary matrix encoding.
This identity is independent of the normalizer and of all entropy claims. -/
theorem encode_pure_factorization (ρ : Density (A × C))
    (Z : CMatrix A C) (hpure : ρ.matrix = IsometricCut.pureMatrix Z)
    (U : CMatrix (A × C) (A × C)) (hU : IsEncoding U) :
    (ρ.encode U hU).matrix = IsometricCut.pureMatrix
      (fun a c => (U *ᵥ (fun p => Z p.1 p.2)) (a,c)) := by
  change U * ρ.matrix * Uᴴ = _
  rw [hpure]
  change U * Matrix.vecMulVec (fun p => Z p.1 p.2) (star (fun p => Z p.1 p.2)) * Uᴴ =
    Matrix.vecMulVec (U *ᵥ (fun p => Z p.1 p.2)) (star (U *ᵥ (fun p => Z p.1 p.2)))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

def interiorEvolution (ρ : Density (A × C)) (V : CMatrix C C) (hV : IsEncoding V) :
    Density (A × C) :=
  ρ.encode ((1 : CMatrix A A) ⊗ₖ V)
    (local_product_isometry 1 V (by simp [IsEncoding]) hV)

/-- All current radiation information survives legal complement-only gates,
for arbitrary mixed or pure input states. -/
theorem interiorEvolution_marginal (ρ : Density (A × C))
    (V : CMatrix C C) (hV : IsEncoding V) :
    (interiorEvolution ρ V hV).marginalRight = ρ.marginalRight := by
  apply density_ext
  change partialTraceRight ((1 ⊗ₖ V)*ρ.matrix*(1 ⊗ₖ V)ᴴ) = _
  rw [partialTraceRight_local_isometry 1 V hV]
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- A genuine evaporation step: any interior isometry, then emission of one
qubit, on the full pure state including all inaccessible references. -/
theorem interior_one_qubit_emission_step (ρ : Density (A × (B × Qubit)))
    (Z : CMatrix A (B × Qubit)) (hpure : ρ.matrix = IsometricCut.pureMatrix Z)
    (V : CMatrix (B × Qubit) (B × Qubit)) (hV : IsEncoding V) :
    renyiTwoBits ρ.marginalRight - 1 ≤
        renyiTwoBits ((interiorEvolution ρ V hV).reindex
          (emissionRegroup A B Qubit)).marginalRight ∧
      renyiTwoBits ((interiorEvolution ρ V hV).reindex
          (emissionRegroup A B Qubit)).marginalRight ≤
        renyiTwoBits ρ.marginalRight + 1 := by
  have hp := encode_pure_factorization ρ Z hpure (1 ⊗ₖ V)
    (local_product_isometry 1 V (by simp [IsEncoding]) hV)
  have h := pure_one_qubit_emission_step (interiorEvolution ρ V hV) _ hp
  rw [interiorEvolution_marginal] at h
  exact h

end SixBirdsBH.Evaporation
