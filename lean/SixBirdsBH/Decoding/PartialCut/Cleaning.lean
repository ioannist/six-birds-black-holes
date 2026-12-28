import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
Exploration leaf. This proves the independent finite-dimensional annihilator
law needed by partial-cut cleaning. It does not assume or produce a decoder.
For the intended instance, K = ZMod 2, V = BinaryLabel physicalWires,
A = radiation-supported labels, B = complement-supported labels,
S = transported blank-Z stabilizer span. Source applicability is separate.
-/

noncomputable section
namespace SixBirdsBH.Decoding.PartialCut

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem orthogonal_sup_eq_inf (β : BilinForm K V) (A S : Submodule K V) :
    β.orthogonal (A ⊔ S) = β.orthogonal A ⊓ β.orthogonal S := by
  ext d
  constructor
  · intro h
    exact ⟨fun a ha => h a (Submodule.mem_sup_left ha),
      fun s hs => h s (Submodule.mem_sup_right hs)⟩
  · rintro ⟨hA, hS⟩ y hy
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.mp hy
    change β (a + s) d = 0
    rw [LinearMap.BilinForm.add_left, hA a ha, hS s hs, add_zero]

variable [FiniteDimensional K V]

/-- A label admits a radiation-supported representative after a correction
from S exactly when every complement-supported S-centralizer annihilates it.
The form and support-complement hypotheses are structural; neither is a
decoder-existence or source-recovery hypothesis. -/
theorem cleanable_iff_annihilates_complement (β : BilinForm K V)
    (hβ : β.Nondegenerate) (hRefl : β.IsRefl)
    (A B S : Submodule K V) (hAB : β.orthogonal A = B) (d : V) :
    d ∈ A ⊔ S ↔ ∀ b ∈ B ⊓ β.orthogonal S, β b d = 0 := by
  have hsup : β.orthogonal (A ⊔ S) = B ⊓ β.orthogonal S := by
    rw [orthogonal_sup_eq_inf, hAB]
  have hdouble := β.orthogonal_orthogonal hβ hRefl (A ⊔ S)
  calc
    d ∈ A ⊔ S ↔ d ∈ β.orthogonal (β.orthogonal (A ⊔ S)) := by rw [hdouble]
    _ ↔ d ∈ β.orthogonal (B ⊓ β.orthogonal S) := by rw [hsup]
    _ ↔ ∀ b ∈ B ⊓ β.orthogonal S, β b d = 0 := Iff.rfl

/-- Explicit additive correction form of the same law; the correction is
constructed by submodule-sum membership, not supplied as a target field. -/
theorem corrected_representative_iff (β : BilinForm K V)
    (hβ : β.Nondegenerate) (hRefl : β.IsRefl)
    (A B S : Submodule K V) (hAB : β.orthogonal A = B) (d : V) :
    (∃ a ∈ A, ∃ s ∈ S, a + s = d) ↔
      ∀ b ∈ B ⊓ β.orthogonal S, β b d = 0 := by
  rw [← Submodule.mem_sup]
  exact cleanable_iff_annihilates_complement β hβ hRefl A B S hAB d

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.cleanable_iff_annihilates_complement
#print axioms SixBirdsBH.Decoding.PartialCut.corrected_representative_iff
