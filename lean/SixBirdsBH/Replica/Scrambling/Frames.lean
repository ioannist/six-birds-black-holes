import SixBirdsBH.Limits.NativeMomentRepresentation

/-! Algebra of the actual relative observable in a retained two-frame Gram.

The diagonal blocks are RᴴR and CᴴC; the retained off-diagonal block is RᴴC.
No Haar/design law, Gaussian integration, positive-root existence, boundary
implementation, or physical dynamics is a field or theorem premise. The
inverse-square-root application is a separate mathematical source return.

Definitions and common-isometry invariance allow rectangular ambient frames.
The unitary conclusion deliberately uses SQUARE normalized frames: two unrelated
rectangular isometries alone do not make their overlap unitary.

Source-only construction. Root owns compiler checks and routine repairs.
-/
noncomputable section
open scoped Matrix ComplexOrder

namespace SixBirdsBH.Replica.Scrambling

open SixBirdsQGGR
open SixBirdsBH.Limits.NativeMomentRepresentation

variable {I H J : Type*}
  [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

/-- Literal off-diagonal subblock of [R C]ᴴ[R C]. -/
def crossGram (R C : CMatrix H I) : CMatrix I I := Rᴴ * C

/-- Gram-defined normalized relative overlap. In the positive full-rank
source Ainv=(RᴴR)^(-1/2), Binv=(CᴴC)^(-1/2); no such identification is
silently assumed for arbitrary supplied matrices here. -/
def relativeFrame (R C : CMatrix H I) (Ainv Binv : CMatrix I I) : CMatrix I I :=
  Ainv * crossGram R C * Binv

theorem crossGram_reverse (R C : CMatrix H I) :
    (crossGram R C)ᴴ = crossGram C R := by
  simp only [crossGram, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem crossGram_self_hermitian (R : CMatrix H I) :
    (crossGram R R)ᴴ = crossGram R R := crossGram_reverse R R

/-- Equality with the actual two normalized-frame overlap, not an assumed
unitarity or a desired design moment. Only Ainv Hermiticity is used. -/
theorem relativeFrame_eq_normalized (R C : CMatrix H I) (Ainv Binv : CMatrix I I)
    (hA : Ainvᴴ = Ainv) :
    relativeFrame R C Ainv Binv = (R * Ainv)ᴴ * (C * Binv) := by
  simp only [relativeFrame, crossGram, Matrix.conjTranspose_mul, hA, Matrix.mul_assoc]

/-- A common ambient isometry preserves the full off-diagonal Gram exactly.
The same V acts on BOTH retained blocks. -/
theorem crossGram_common_isometry (R C : CMatrix H I) (V : CMatrix J H)
    (hV : IsEncoding V) :
    crossGram (V * R) (V * C) = crossGram R C := by
  simp only [crossGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V C, hV, Matrix.one_mul]

/-- Gauge invariance is earned from actual Gram preservation. It also applies
to a common isometric change of ambient realization, without a gauge choice. -/
theorem relativeFrame_common_gauge (R C : CMatrix H I) (Ainv Binv : CMatrix I I)
    (V : CMatrix J H) (hV : IsEncoding V) :
    relativeFrame (V * R) (V * C) Ainv Binv = relativeFrame R C Ainv Binv := by
  unfold relativeFrame
  rw [crossGram_common_isometry R C V hV]

/-- Actual Gram whitening gives the normalized-frame isometry equation. -/
theorem normalizedFrame_isEncoding (R : CMatrix H I) (Ainv : CMatrix I I)
    (hA : Ainvᴴ = Ainv) (hwhite : Ainv * crossGram R R * Ainv = 1) :
    IsEncoding (R * Ainv) := by
  change (R * Ainv)ᴴ * (R * Ainv) = 1
  simpa only [crossGram, Matrix.conjTranspose_mul, hA, Matrix.mul_assoc] using hwhite

/-- SQUARE frame isometries make their relative overlap an actual unitary.
The square condition is necessary; no design claim is hidden in these inputs. -/
theorem relativeFrame_isEncoding (R C Ainv Binv : CMatrix I I)
    (hA : Ainvᴴ = Ainv) (hR : IsEncoding (R * Ainv)) (hC : IsEncoding (C * Binv)) :
    IsEncoding (relativeFrame R C Ainv Binv) := by
  rw [relativeFrame_eq_normalized R C Ainv Binv hA]
  exact square_isometry_mul _ _ (square_isometry_adjoint _ hR) hC

theorem relativeFrame_unitary (R C Ainv Binv : CMatrix I I)
    (hA : Ainvᴴ = Ainv) (hR : IsEncoding (R * Ainv)) (hC : IsEncoding (C * Binv)) :
    (relativeFrame R C Ainv Binv)ᴴ * relativeFrame R C Ainv Binv = 1 ∧
      relativeFrame R C Ainv Binv * (relativeFrame R C Ainv Binv)ᴴ = 1 := by
  have hu := relativeFrame_isEncoding R C Ainv Binv hA hR hC
  exact ⟨hu, mul_eq_one_comm.mp hu⟩

/-- Explicit factorized raw frames return their relative unitary component.
The inverse witnesses are on the actual raw right factors P,Q. No polar
factor is extracted from one block and declared gauge invariant. -/
theorem relativeFrame_factorized (QR QC : CMatrix H I)
    (P Q Ainv Binv : CMatrix I I) (hA : Ainvᴴ = Ainv)
    (hP : P * Ainv = 1) (hQ : Q * Binv = 1) :
    relativeFrame (QR * P) (QC * Q) Ainv Binv = QRᴴ * QC := by
  rw [relativeFrame_eq_normalized _ _ Ainv Binv hA]
  simp only [Matrix.mul_assoc, hP, hQ, Matrix.mul_one]

theorem relativeFrame_of_factorizations (R C QR QC : CMatrix H I)
    (P Q Ainv Binv : CMatrix I I) (hR : R = QR * P) (hC : C = QC * Q)
    (hA : Ainvᴴ = Ainv) (hP : P * Ainv = 1) (hQ : Q * Binv = 1) :
    relativeFrame R C Ainv Binv = QRᴴ * QC := by
  rw [hR, hC]
  exact relativeFrame_factorized QR QC P Q Ainv Binv hA hP hQ

#print axioms crossGram
#print axioms relativeFrame
#print axioms crossGram_reverse
#print axioms crossGram_self_hermitian
#print axioms relativeFrame_eq_normalized
#print axioms crossGram_common_isometry
#print axioms relativeFrame_common_gauge
#print axioms normalizedFrame_isEncoding
#print axioms relativeFrame_isEncoding
#print axioms relativeFrame_unitary
#print axioms relativeFrame_factorized
#print axioms relativeFrame_of_factorizations

end SixBirdsBH.Replica.Scrambling
