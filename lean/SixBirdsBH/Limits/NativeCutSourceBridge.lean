import SixBirdsBH.Limits.NativeWordSource
import SixBirdsBH.Limits.NativeCutProperness

/-! Concrete properness points in the native source's group. Every witness
below is an actual H/S/T/CX word, has determinant one on the full original
carrier, and pulls back through the same retained native suffix. Witness
length is unrestricted by the sampled initial length: it certifies algebraic
properness, not positive mass at that particular word length. -/

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.NativeCutSourceBridge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeSwapWitness
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeCutProperness
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W]

def nativeSwapWord (p q : W) : List (NativeLetter W) :=
  if hpq : p=q then [] else
    [.cx ⟨(p,q),hpq⟩,.cx ⟨(q,p),Ne.symm hpq⟩,.cx ⟨(p,q),hpq⟩]

theorem native_swap_placed (p q : W) :
    (nativeSwapWord p q).map NativeLetter.toPlaced=swapPlacedWord p q := by
  by_cases hpq : p=q <;>
    simp [nativeSwapWord,swapPlacedWord,swapCliffordWord,hpq,
      NativeLetter.toPlaced,ofCliffordGate]

theorem native_swap_length (p q : W) : (nativeSwapWord p q).length≤3 := by
  by_cases hpq : p=q <;> simp [nativeSwapWord,hpq]

theorem native_swap_matrix (p q : W) :
    nativeListMatrix (nativeSwapWord p q)=placedWordMatrix (swapPlacedWord p q) := by
  unfold nativeListMatrix
  rw [native_swap_placed]

theorem native_swap_overlap_one (A : Finset W) (p q : W) (hq : q ∉ A)
    (x y : Basis W) (hxy : ∀ w, w ≠ p → x w=y w) :
    MvPolynomial.eval (coordinates (nativeListMatrix (nativeSwapWord p q)))
      (overlapPolynomial (physicalSelectionChart A) x y)=1 := by
  rw [native_swap_matrix]
  exact swap_overlap_eval_one A p q hq x y hxy

theorem native_swap_collision_ne_zero (A : Finset W) (p q : W) (hq : q ∈ A)
    (x y : Basis W) (hxy : x p ≠ y p) :
    MvPolynomial.eval (coordinates (nativeListMatrix (nativeSwapWord p q)))
      (collisionPolynomial (physicalSelectionChart A) x y) ≠ 0 := by
  rw [native_swap_matrix]
  exact swap_collision_eval_ne_zero A p q hq x y hxy

variable {n : ℕ} [Nonempty W]

/-- The same suffix is inverted in native syntax before the SWAP witness is
tested. All matrices remain on the full original wire carrier. -/
theorem suffix_swap_word (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (s : NativeSuffix order depth) (t : ℕ) (p q : W)
    (hW : 4≤Fintype.card W) :
    ∃ word : List (NativeLetter W),
      IsEncoding (nativeListMatrix word) ∧ Matrix.det (nativeListMatrix word)=1 ∧
      word.length≤3+7*(nativeTailPrefix order s t).length ∧
      nativeListMatrix (nativeTailPrefix order s t)*nativeListMatrix word=
        nativeListMatrix (nativeSwapWord p q) := by
  let word := nativeSwapWord p q ++ nativeInverseWord (nativeTailPrefix order s t)
  refine ⟨word,native_list_isometry word,native_word_determinant hW word,?_,?_⟩
  · dsimp only [word]
    rw [List.length_append]
    exact Nat.add_le_add (native_swap_length p q) (native_inverse_length _)
  · exact native_suffix_witness_return order s t (nativeSwapWord p q)

/-- Each proper access cut has a determinant-one native point outside its
operational bad locus even after conditioning on the entire actual suffix. -/
theorem suffix_operational_properness (order : W ≃ Fin (n+1))
    {depth : Fin n → ℕ} (s : NativeSuffix order depth) (t : ℕ)
    (hW : 4≤Fintype.card W) (A : Finset W) (hA : A ≠ Finset.univ)
    (p : W) (x y : Basis W) (hxy : ∀ w, w ≠ p → x w=y w) :
    ∃ word : List (NativeLetter W),
      IsEncoding (nativeListMatrix word) ∧ Matrix.det (nativeListMatrix word)=1 ∧
      word.length≤3+7*(nativeTailPrefix order s t).length ∧
      MvPolynomial.eval
        (coordinates (nativeListMatrix (nativeTailPrefix order s t)*nativeListMatrix word))
        (overlapPolynomial (physicalSelectionChart A) x y)=1 := by
  obtain ⟨q,hq⟩ : ∃ q, q ∉ A := by
    by_contra hn
    push_neg at hn
    exact hA (Finset.eq_univ_iff_forall.mpr hn)
  obtain ⟨word,hi,hd,hl,hw⟩ := suffix_swap_word order s t p q hW
  refine ⟨word,hi,hd,hl,?_⟩
  rw [hw]
  exact native_swap_overlap_one A p q hq x y hxy

/-- Every nonempty cut has a determinant-one native point outside each
cross-diary density collision locus, with the same fixed suffix retained. -/
theorem suffix_descriptive_properness (order : W ≃ Fin (n+1))
    {depth : Fin n → ℕ} (s : NativeSuffix order depth) (t : ℕ)
    (hW : 4≤Fintype.card W) (A : Finset W) (hA : A.Nonempty)
    (p : W) (x y : Basis W) (hxy : x p ≠ y p) :
    ∃ word : List (NativeLetter W),
      IsEncoding (nativeListMatrix word) ∧ Matrix.det (nativeListMatrix word)=1 ∧
      word.length≤3+7*(nativeTailPrefix order s t).length ∧
      MvPolynomial.eval
        (coordinates (nativeListMatrix (nativeTailPrefix order s t)*nativeListMatrix word))
        (collisionPolynomial (physicalSelectionChart A) x y) ≠ 0 := by
  obtain ⟨q,hq⟩ := hA
  obtain ⟨word,hi,hd,hl,hw⟩ := suffix_swap_word order s t p q hW
  refine ⟨word,hi,hd,hl,?_⟩
  rw [hw]
  exact native_swap_collision_ne_zero A p q hq x y hxy

#print axioms native_swap_placed
#print axioms native_swap_length
#print axioms native_swap_matrix
#print axioms native_swap_overlap_one
#print axioms native_swap_collision_ne_zero
#print axioms suffix_swap_word
#print axioms suffix_operational_properness
#print axioms suffix_descriptive_properness

end SixBirdsBH.Limits.NativeCutSourceBridge
