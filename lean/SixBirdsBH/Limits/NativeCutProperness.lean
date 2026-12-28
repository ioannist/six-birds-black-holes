import SixBirdsBH.Limits.NativeCutPolynomials
import SixBirdsBH.Limits.NativeSwapWitness
import SixBirdsBH.Evaporation.PureStates
import SixBirdsBH.Recovery.NegativeRecovery

/-!
Actual density adapters and placed-CX SWAP points outside the cut-event
zero loci. The witnesses are evaluated in the real-coordinate quartics;
properness is derived rather than supplied as a source field.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.NativeCutProperness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeSwapWitness

section GeneralCut
variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Actual encode, reindex, and partial trace of a computational basis input. -/
def densityCut (e : I ≃ (A × B)) (U : CMatrix I I) (hU : IsEncoding U)
    (x : I) : Density A :=
  (((basisState x).encode U hU).reindex e).marginalRight

theorem densityCut_matrix (e : I ≃ (A × B)) (U : CMatrix I I)
    (hU : IsEncoding U) (x : I) :
    (densityCut e U hU x).matrix = rawReduced e U x := by
  ext a b
  change (∑ z, ((basisState x).encode U hU).matrix
    (e.symm (a,z)) (e.symm (b,z))) = _
  simp only [SixBirdsBH.Examples.basis_encoded_matrix, rawReduced]

theorem eval_overlap_densityCut (e : I ≃ (A × B)) (U : CMatrix I I)
    (hU : IsEncoding U) (x y : I) :
    MvPolynomial.eval (coordinates U) (overlapPolynomial e x y) =
      (Matrix.trace ((densityCut e U hU x).matrix *
        (densityCut e U hU y).matrix)).re := by
  rw [eval_overlapPolynomial, overlap_eq_trace_re, densityCut_matrix, densityCut_matrix]

theorem eval_collision_zero_iff_densityCut (e : I ≃ (A × B)) (U : CMatrix I I)
    (hU : IsEncoding U) (x y : I) :
    MvPolynomial.eval (coordinates U) (collisionPolynomial e x y) = 0 ↔
      densityCut e U hU x = densityCut e U hU y := by
  rw [eval_collision_zero_iff, ← densityCut_matrix e U hU x,
    ← densityCut_matrix e U hU y]
  exact ⟨density_ext, fun h => congrArg Density.matrix h⟩

/-- Arbitrary POVM necessity on these actual cuts. No Clifford or flatness
condition is used, and one measurement must recover the whole input family. -/
theorem operational_recovery_overlap_zero {L D : Type*} [Fintype D] [DecidableEq D]
    (e : I ≃ (A × B)) (U : CMatrix I I) (hU : IsEncoding U)
    (input : L → I) (read : L → D)
    (hrec : OperationalClassicalRecovery (fun l => densityCut e U hU (input l)) read)
    (l k : L) (hne : read l ≠ read k) :
    MvPolynomial.eval (coordinates U) (overlapPolynomial e (input l) (input k)) = 0 := by
  obtain ⟨M,hM⟩ := hrec
  have hl : outcomeProbability M (some (read l)) (densityCut e U hU (input l)) = 1 := by
    simpa using hM l (read l)
  have hk : outcomeProbability M (some (read l)) (densityCut e U hU (input k)) = 0 := by
    simpa [Ne.symm hne] using hM k (read l)
  have ho := certain_zero_povm_orthogonal M (some (read l))
    (densityCut e U hU (input l)) (densityCut e U hU (input k)) hl hk
  apply (eval_overlap_zero_iff_trace e U (input l) (input k)).mpr
  rw [← densityCut_matrix e U hU (input l), ← densityCut_matrix e U hU (input k), ho]
  simp

end GeneralCut

section PhysicalWires
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Return the existing physical placed-word cut to the raw column matrix. -/
theorem encodedCut_matrix (A : Finset W) (word : List (PlacedGate W)) (x : Basis W) :
    (encodedCut A word x).matrix =
      rawReduced (physicalSelectionChart A) (placedWordMatrix word) x := by
  exact densityCut_matrix (physicalSelectionChart A) (placedWordMatrix word)
    (placedWord_isometry word) x

theorem eval_overlap_encodedCut (A : Finset W) (word : List (PlacedGate W)) (x y : Basis W) :
    MvPolynomial.eval (coordinates (placedWordMatrix word))
      (overlapPolynomial (physicalSelectionChart A) x y) =
        (Matrix.trace ((encodedCut A word x).matrix * (encodedCut A word y).matrix)).re := by
  rw [eval_overlapPolynomial, overlap_eq_trace_re, encodedCut_matrix, encodedCut_matrix]

theorem eval_collision_zero_iff_encodedCut (A : Finset W)
    (word : List (PlacedGate W)) (x y : Basis W) :
    MvPolynomial.eval (coordinates (placedWordMatrix word))
      (collisionPolynomial (physicalSelectionChart A) x y) = 0 ↔
        encodedCut A word x = encodedCut A word y := by
  rw [eval_collision_zero_iff, ← encodedCut_matrix A word x, ← encodedCut_matrix A word y]
  exact ⟨density_ext, fun h => congrArg Density.matrix h⟩

/-- A hidden-difference SWAP evaluates the operational overlap quartic to
one: both actual accessible states are the same normalized basis projector. -/
theorem swap_overlap_eval_one (A : Finset W) (p q : W) (hq : q ∉ A)
    (x y : Basis W) (hxy : ∀ w, w ≠ p → x w = y w) :
    MvPolynomial.eval (coordinates (placedWordMatrix (swapPlacedWord p q)))
      (overlapPolynomial (physicalSelectionChart A) x y) = 1 := by
  let b : Basis (Selected A) := fun w => swappedBasis p q y w.val
  have hy : encodedCut A (swapPlacedWord p q) y = basisState b :=
    swap_encoded_cut A p q y
  have hx : encodedCut A (swapPlacedWord p q) x = basisState b :=
    (swap_hidden_same_cut A p q hq x y hxy).trans hy
  rw [eval_overlap_encodedCut]
  simp only [hx, hy, (basisState_hasPureKet b).idempotent,
    (basisState b).trace_one, Complex.one_re]

/-- Consequently this concrete overlap polynomial is not the zero polynomial. -/
theorem overlapPolynomial_ne_zero (A : Finset W) (p q : W) (hq : q ∉ A)
    (x y : Basis W) (hxy : ∀ w, w ≠ p → x w = y w) :
    overlapPolynomial (physicalSelectionChart A) x y ≠ 0 := by
  intro hzero
  have h := swap_overlap_eval_one A p q hq x y hxy
  rw [hzero] at h
  norm_num at h

/-- A visible-difference SWAP gives a nonzero value of the actual density
collision quartic, by the exact polynomial/density equality bridge. -/
theorem swap_collision_eval_ne_zero (A : Finset W) (p q : W) (hq : q ∈ A)
    (x y : Basis W) (hxy : x p ≠ y p) :
    MvPolynomial.eval (coordinates (placedWordMatrix (swapPlacedWord p q)))
      (collisionPolynomial (physicalSelectionChart A) x y) ≠ 0 := by
  intro hz
  exact swap_visible_distinct_cut A p q hq x y hxy
    ((eval_collision_zero_iff_encodedCut A (swapPlacedWord p q) x y).mp hz)

theorem collisionPolynomial_ne_zero (A : Finset W) (p q : W) (hq : q ∈ A)
    (x y : Basis W) (hxy : x p ≠ y p) :
    collisionPolynomial (physicalSelectionChart A) x y ≠ 0 := by
  intro hzero
  apply swap_collision_eval_ne_zero A p q hq x y hxy
  rw [hzero]
  simp

/-- Every proper physical cut has an actual at-most-three-CX preparation
outside the operational bad locus. No chosen polynomial witness is assumed. -/
theorem proper_cut_overlap_native_witness (A : Finset W) (hA : A ≠ Finset.univ)
    (p : W) (x y : Basis W) (hxy : ∀ w, w ≠ p → x w = y w) :
    ∃ word : List (PlacedGate W), word.length ≤ 3 ∧
      MvPolynomial.eval (coordinates (placedWordMatrix word))
        (overlapPolynomial (physicalSelectionChart A) x y) = 1 := by
  classical
  obtain ⟨q,hq⟩ : ∃ q, q ∉ A := by
    by_contra hn
    push_neg at hn
    exact hA (Finset.eq_univ_iff_forall.mpr hn)
  exact ⟨swapPlacedWord p q, swap_word_length p q, swap_overlap_eval_one A p q hq x y hxy⟩

/-- Every nonempty cut has an actual at-most-three-CX preparation outside
the descriptive collision locus of any pair with a differing input wire. -/
theorem nonempty_cut_collision_native_witness (A : Finset W) (hA : A.Nonempty)
    (p : W) (x y : Basis W) (hxy : x p ≠ y p) :
    ∃ word : List (PlacedGate W), word.length ≤ 3 ∧
      MvPolynomial.eval (coordinates (placedWordMatrix word))
        (collisionPolynomial (physicalSelectionChart A) x y) ≠ 0 := by
  obtain ⟨q,hq⟩ := hA
  exact ⟨swapPlacedWord p q, swap_word_length p q,
    swap_collision_eval_ne_zero A p q hq x y hxy⟩

theorem proper_cut_overlapPolynomial_ne_zero (A : Finset W) (hA : A ≠ Finset.univ)
    (p : W) (x y : Basis W) (hxy : ∀ w, w ≠ p → x w = y w) :
    overlapPolynomial (physicalSelectionChart A) x y ≠ 0 := by
  obtain ⟨word,_,hw⟩ := proper_cut_overlap_native_witness A hA p x y hxy
  intro hzero
  rw [hzero] at hw
  norm_num at hw

theorem nonempty_cut_collisionPolynomial_ne_zero (A : Finset W) (hA : A.Nonempty)
    (p : W) (x y : Basis W) (hxy : x p ≠ y p) :
    collisionPolynomial (physicalSelectionChart A) x y ≠ 0 := by
  obtain ⟨word,_,hw⟩ := nonempty_cut_collision_native_witness A hA p x y hxy
  intro hzero
  apply hw
  rw [hzero]
  simp

end PhysicalWires
#print axioms densityCut_matrix
#print axioms eval_overlap_densityCut
#print axioms eval_collision_zero_iff_densityCut
#print axioms operational_recovery_overlap_zero
#print axioms encodedCut_matrix
#print axioms eval_overlap_encodedCut
#print axioms eval_collision_zero_iff_encodedCut
#print axioms swap_overlap_eval_one
#print axioms overlapPolynomial_ne_zero
#print axioms swap_collision_eval_ne_zero
#print axioms collisionPolynomial_ne_zero
#print axioms proper_cut_overlap_native_witness
#print axioms nonempty_cut_collision_native_witness
#print axioms proper_cut_overlapPolynomial_ne_zero
#print axioms nonempty_cut_collisionPolynomial_ne_zero

end SixBirdsBH.Limits.NativeCutProperness
