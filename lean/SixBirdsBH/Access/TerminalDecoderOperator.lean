import SixBirdsBH.Access.TerminalDecoderFloor
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! The private-copy block decomposition for a positive decoder with a
retained reference. Positivity is required on the joint output and reference. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open SixBirdsQGGR

namespace SixBirdsBH.Access

variable {J : Type*} [Fintype J] [DecidableEq J]

local instance terminalMatrixCStar : CStarAlgebra (Matrix J J ℂ) := {}

private def functionalMatrix (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) : Matrix J J ℂ :=
  fun i j => φ (Matrix.single j i 1)

private theorem functional_matrix_pairing (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) (X : Matrix J J ℂ) :
    (functionalMatrix φ * X).trace = φ X := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, functionalMatrix, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private theorem functional_matrix_positive (φ : Matrix J J ℂ →ₗ[ℂ] ℂ)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ φ X) (hstar : ∀ X, φ (star X) = star (φ X)) :
    (functionalMatrix φ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (φ (Matrix.single i j 1)) = φ (Matrix.single j i 1)
    rw [← hstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  · intro x
    have hX : 0 ≤ Matrix.vecMulVec x (star x) :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star x)
    have he := functional_matrix_pairing φ (Matrix.vecMulVec x (star x))
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at he
    rw [he]
    exact hpos _ hX

variable {I A : Type*} [Fintype I] [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Diagonal reference effect tensored with identity on the decoded system. -/
def terminalRefEffect (a : I) : Matrix (I × I) (I × I) ℂ :=
  ∑ b : I, Matrix.single (b, a) (b, a) 1

private theorem terminal_ref_effect_nonneg (a : I) : 0 ≤ terminalRefEffect a := by
  apply Finset.sum_nonneg
  intro b _
  apply Matrix.nonneg_iff_posSemidef.mpr
  convert Matrix.PosSemidef.diagonal (d := Pi.single (b, a) (1 : ℂ)) ?_ using 1
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.single_apply, h, Pi.single_apply]
      exact fun hi hj => h (hi.symm.trans hj)
  · intro i
    simp only [Pi.zero_apply, Pi.single_apply]
    split <;> simp

private theorem terminal_ref_effect_total : ∑ a : I, terminalRefEffect a = 1 := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [terminalRefEffect, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply,
      Prod.ext_iff, h₁, h₂, and_assoc, and_left_comm, and_comm, ite_and]

private def compressedFunctional (ω : A →ₚ[ℂ] ℂ)
    (D : Matrix (I × I) (I × I) ℂ →ₚ[ℂ] A) (p : A) :
    Matrix (I × I) (I × I) ℂ →ₗ[ℂ] ℂ :=
  ω.toLinearMap.comp ((LinearMap.mulLeftRight ℂ (p, p)).comp D.toLinearMap)

/-- Positive output blocks for the projection of the retained private copy. -/
def terminalDecodedBlocks (ω : A →ₚ[ℂ] ℂ) (D : Matrix (I × I) (I × I) ℂ →ₚ[ℂ] A)
    (P : I → A) (s : I) : Matrix (I × I) (I × I) ℂ :=
  functionalMatrix (compressedFunctional ω D (P s))

/-- The private-copy/reference joint probabilities in the original state,
computed using the actual reference effects preserved by the decoder. -/
def terminalPrivateReferenceMass (ω : A →ₚ[ℂ] ℂ) (R P : I → A) (s a : I) : ℝ :=
  (ω (P s * R a)).re

/-- A normalized positive state and a reference-preserving positive joint
decoder give exactly the blocks, mass and marginal needed in the Bell bound.
Normal completely positive decoders satisfy this positivity on the retained
reference. No representation of the downstream algebra by finite matrices is
assumed. -/
theorem terminal_private_copy_blocks (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (D : Matrix (I × I) (I × I) ℂ →ₚ[ℂ] A) (hD : D 1 = 1)
    (P R : I → A) (hstar : ∀ s, star (P s) = P s)
    (hproj : ∀ s, P s * P s = P s) (hP : ∑ s, P s = 1)
    (hcommute : ∀ s X, Commute (P s) (D X))
    (href : ∀ a, D (terminalRefEffect a) = R a) :
    let S := terminalDecodedBlocks ω D P
    let q := terminalPrivateReferenceMass ω R P
    (∀ s, (S s).PosSemidef) ∧ (∀ s a, 0 ≤ q s a) ∧ (∑ s, ∑ a, q s a) = 1 ∧
      (∀ s a, (∑ b, S s (b, a) (b, a)).re = q s a) ∧
      (∑ s, S s) = functionalMatrix (ω.toLinearMap.comp D.toLinearMap) := by
  dsimp only
  have hcompressed (s : I) (X : Matrix (I × I) (I × I) ℂ) :
      P s * D X * P s = P s * D X := by
    calc
      P s * D X * P s = D X * P s * P s := congrArg (· * P s) (hcommute s X).eq
      _ = D X * P s := by rw [mul_assoc, hproj s]
      _ = P s * D X := (hcommute s X).eq.symm
  have hblock (s : I) : (terminalDecodedBlocks ω D P s).PosSemidef := by
    apply functional_matrix_positive
    · intro X hX
      change 0 ≤ ω (P s * D X * P s)
      apply ω.map_nonneg
      simpa only [hstar s] using star_left_conjugate_nonneg (D.map_nonneg hX) (P s)
    · intro X
      change ω (P s * D (star X) * P s) = star (ω (P s * D X * P s))
      rw [← map_star, star_mul, star_mul, hstar s, map_star, mul_assoc]
  have hmarginal (s a : I) :
      (∑ b, terminalDecodedBlocks ω D P s (b, a) (b, a)).re =
        terminalPrivateReferenceMass ω R P s a := by
    change (∑ b : I, compressedFunctional ω D (P s) (Matrix.single (b, a) (b, a) 1)).re = _
    rw [← map_sum]
    change (ω (P s * D (terminalRefEffect a) * P s)).re = _
    rw [hcompressed, href]
    rfl
  refine ⟨hblock, ?_, ?_, hmarginal, ?_⟩
  · intro s a
    change 0 ≤ (ω (P s * R a)).re
    rw [← href, ← hcompressed]
    have h := star_left_conjugate_nonneg (D.map_nonneg (terminal_ref_effect_nonneg a)) (P s)
    rw [hstar s] at h
    exact (RCLike.nonneg_iff.mp (ω.map_nonneg h)).1
  · have hR : ∑ a, R a = 1 := by
      simp_rw [← href]
      rw [← map_sum, terminal_ref_effect_total, hD]
    simp_rw [terminalPrivateReferenceMass, ← Complex.re_sum, ← map_sum, ← Finset.mul_sum,
      hR, mul_one, hP, hω, Complex.one_re]
  · ext i j
    simp only [Matrix.sum_apply]
    change (∑ s, ω (P s * D (Matrix.single j i 1) * P s)) = _
    simp_rw [hcompressed]
    rw [← map_sum, ← Finset.sum_mul, hP, one_mul]
    rfl

/-- The decoder output on the original state with its reference retained. -/
def terminalDecodedState (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (D : Matrix (I × I) (I × I) ℂ →ₚ[ℂ] A) (hD : D 1 = 1) : Density (I × I) where
  matrix := functionalMatrix (ω.toLinearMap.comp D.toLinearMap)
  positive := functional_matrix_positive _ (fun X hX => ω.map_nonneg (D.map_nonneg hX))
    (fun X => by change ω (D (star X)) = star (ω (D X)); rw [map_star, map_star])
  trace_one := by
    have h := functional_matrix_pairing (ω.toLinearMap.comp D.toLinearMap) 1
    rw [Matrix.mul_one] at h
    rw [h]
    change ω (D 1) = 1
    rw [hD, hω]

variable [Nonempty I]

/-- Every such decoder has both error floors at the corresponding reference
dimension and calibration. The distance is from the actual earlier state to
the whole decoded state, with no projection or conditioning on its output. -/
theorem terminal_reference_preserving_decoder_floors
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (D : Matrix (I × I) (I × I) ℂ →ₚ[ℂ] A) (hD : D 1 = 1)
    (P R : I → A) (hstar : ∀ s, star (P s) = P s)
    (hproj : ∀ s, P s * P s = P s) (hP : ∑ s, P s = 1)
    (hcommute : ∀ s X, Commute (P s) (D X))
    (href : ∀ a, D (terminalRefEffect a) = R a) (early : Density (I × I)) :
    let m := privateCopyMismatch (terminalPrivateReferenceMass ω R P)
    let f := terminalBellOverlap early.matrix
    let error := traceNorm (early.matrix - (terminalDecodedState ω hω D hD).matrix) / 2
    (Fintype.card I = 2 → 63 / 64 ≤ f → m ≤ 1 / 64 →
      (31 - Real.sqrt 63) / 64 ≤ error ∧ 1 / 3 < error) ∧
    (Fintype.card I = 4 → 62 / 64 ≤ f → m ≤ 2 / 64 →
      (45 - Real.sqrt 93) / 64 ≤ error ∧ 1 / 2 < error) := by
  obtain ⟨hpos, hq, htotal, hmarginal, hsum⟩ :=
    terminal_private_copy_blocks ω hω D hD P R hstar hproj hP hcommute href
  dsimp only
  constructor
  · intro hd hf hm
    exact terminal_two_dimensional_floor hd early (terminalDecodedState ω hω D hD)
      _ hpos hsum _ hq htotal hmarginal hf hm
  · intro hd hf hm
    exact terminal_four_dimensional_floor hd early (terminalDecodedState ω hω D hD)
      _ hpos hsum _ hq htotal hmarginal hf hm

#print axioms terminal_private_copy_blocks
#print axioms terminal_reference_preserving_decoder_floors

end SixBirdsBH.Access
