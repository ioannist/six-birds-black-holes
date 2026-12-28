import SixBirdsBH.Limits.NativeCutSourceBridge
import SixBirdsBH.Limits.NativePolynomialTranslate
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Bad loci in the INITIAL iid native word variable, conditional on one
whole retained suffix. Their quartic degrees, properness on the actual SU
carrier and physical event inclusions are constructed here. An algebraic
escape theorem is not assumed or asserted by these finite adapters. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.NativeAlgebraicLoci
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCutPolynomials
open SixBirdsBH.Limits.NativeCutProperness SixBirdsBH.Limits.NativeCutSourceBridge
open SixBirdsBH.Limits.NativePolynomialTranslate
variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
variable {n : ℕ}

theorem native_word_mem_specialUnitaryGroup (hW : 4 ≤ Fintype.card W)
    (w : List (NativeLetter W)) :
    nativeListMatrix w ∈ Matrix.specialUnitaryGroup (Basis W) ℂ := by
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    exact native_list_isometry w
  · exact native_word_determinant hW w

def sourceOverlap (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (A : Finset W) (x y : Basis W) :
    Polynomial (Basis W) :=
  leftTranslate (nativeListMatrix (nativeTailPrefix order s t))
    (overlapPolynomial (physicalSelectionChart A) x y)

def sourceCollision (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (A : Finset W) (x y : Basis W) :
    Polynomial (Basis W) :=
  leftTranslate (nativeListMatrix (nativeTailPrefix order s t))
    (collisionPolynomial (physicalSelectionChart A) x y)

theorem sourceOverlap_degree (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (A : Finset W) (x y : Basis W) :
    (sourceOverlap order s t A x y).totalDegree ≤ 4 :=
  translated_overlap_degree _ _ _ _

theorem sourceCollision_degree (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (A : Finset W) (x y : Basis W) :
    (sourceCollision order s t A x y).totalDegree ≤ 4 :=
  translated_collision_degree _ _ _ _

theorem sourceOverlap_actual_prefix (order : W ≃ Fin (n+1)) {L : ℕ}
    {depth : Fin n → ℕ} (h : NativeHistory order L depth) (t : ℕ) (ht : 0 < t)
    (A : Finset W) (x y : Basis W) :
    MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
      (sourceOverlap order h.2 t A x y)=
      MvPolynomial.eval (coordinates ((nativeSampledSchedule order h).prefixMatrix t))
        (overlapPolynomial (physicalSelectionChart A) x y) := by
  rw [sourceOverlap,eval_leftTranslate,← native_sampled_positive_prefix order h t ht]

theorem sourceCollision_actual_prefix (order : W ≃ Fin (n+1)) {L : ℕ}
    {depth : Fin n → ℕ} (h : NativeHistory order L depth) (t : ℕ) (ht : 0 < t)
    (A : Finset W) (x y : Basis W) :
    MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
      (sourceCollision order h.2 t A x y)=
      MvPolynomial.eval (coordinates ((nativeSampledSchedule order h).prefixMatrix t))
        (collisionPolynomial (physicalSelectionChart A) x y) := by
  rw [sourceCollision,eval_leftTranslate,← native_sampled_positive_prefix order h t ht]

/-- Properness is relative to the full special unitary group, not ambient
GL. The point is an explicitly compiled native word from the previous leaf. -/
theorem sourceOverlap_proper (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (hW : 4 ≤ Fintype.card W)
    (A : Finset W) (hA : A ≠ Finset.univ) (p : W) (x y : Basis W)
    (hxy : ∀ w, w ≠ p → x w=y w) :
    ∃ U : Matrix.specialUnitaryGroup (Basis W) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix (Basis W) (Basis W)))
        (sourceOverlap order s t A x y) ≠ 0 := by
  obtain ⟨word,_,_,_,hw⟩ := suffix_operational_properness order s t hW A hA p x y hxy
  refine ⟨⟨nativeListMatrix word,native_word_mem_specialUnitaryGroup hW word⟩,?_⟩
  change MvPolynomial.eval (coordinates (nativeListMatrix word))
    (sourceOverlap order s t A x y) ≠ 0
  rw [sourceOverlap,eval_leftTranslate,hw]
  exact one_ne_zero

theorem sourceCollision_proper (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (hW : 4 ≤ Fintype.card W)
    (A : Finset W) (hA : A.Nonempty) (p : W) (x y : Basis W) (hxy : x p ≠ y p) :
    ∃ U : Matrix.specialUnitaryGroup (Basis W) ℂ,
      MvPolynomial.eval (coordinates (U : CMatrix (Basis W) (Basis W)))
        (sourceCollision order s t A x y) ≠ 0 := by
  obtain ⟨word,_,_,_,hw⟩ := suffix_descriptive_properness order s t hW A hA p x y hxy
  refine ⟨⟨nativeListMatrix word,native_word_mem_specialUnitaryGroup hW word⟩,?_⟩
  change MvPolynomial.eval (coordinates (nativeListMatrix word))
    (sourceCollision order s t A x y) ≠ 0
  rw [sourceCollision,eval_leftTranslate]
  exact hw

theorem operational_actual_prefix_zero {Λ R : Type*} [Fintype R] [DecidableEq R]
    (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (t : ℕ) (ht : 0 < t) (A : Finset W)
    (input : Λ → Basis W) (read : Λ → R)
    (hrec : OperationalClassicalRecovery
      (fun l => densityCut (physicalSelectionChart A)
        ((nativeSampledSchedule order h).prefixMatrix t)
        ((nativeSampledSchedule order h).prefix_isometry t) (input l)) read)
    (l k : Λ) (hne : read l ≠ read k) :
    MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
      (sourceOverlap order h.2 t A (input l) (input k))=0 := by
  rw [sourceOverlap_actual_prefix order h t ht]
  exact operational_recovery_overlap_zero _ _ _ input read hrec l k hne

theorem collision_actual_prefix_iff (order : W ≃ Fin (n+1)) {L : ℕ}
    {depth : Fin n → ℕ} (h : NativeHistory order L depth) (t : ℕ) (ht : 0 < t)
    (A : Finset W) (x y : Basis W) :
    MvPolynomial.eval (coordinates (nativeWordMatrix h.1))
      (sourceCollision order h.2 t A x y)=0 ↔
      densityCut (physicalSelectionChart A) ((nativeSampledSchedule order h).prefixMatrix t)
        ((nativeSampledSchedule order h).prefix_isometry t) x=
      densityCut (physicalSelectionChart A) ((nativeSampledSchedule order h).prefixMatrix t)
        ((nativeSampledSchedule order h).prefix_isometry t) y := by
  rw [sourceCollision_actual_prefix order h t ht]
  exact eval_collision_zero_iff_densityCut _ _ _ x y

#print axioms native_word_mem_specialUnitaryGroup
#print axioms sourceOverlap_degree
#print axioms sourceCollision_degree
#print axioms sourceOverlap_actual_prefix
#print axioms sourceCollision_actual_prefix
#print axioms sourceOverlap_proper
#print axioms sourceCollision_proper
#print axioms operational_actual_prefix_zero
#print axioms collision_actual_prefix_iff
end SixBirdsBH.Limits.NativeAlgebraicLoci
