import SixBirdsBH.Decoding.Counting.Core

/-! A fixed target on a fixed carrier acted on by ALL reversible relabelings.
All orbit fibers have equal cardinality by an explicit reversible change of
label. This proves the uniformity condition rather than postulating it.
Arbitrary selected subsets of labelings retain the nonuniform control. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Decoding.Counting.Permutation
open SixBirdsBH.Decoding.Counting.Core
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def target (d : X → Y) (p : Equiv.Perm X) : X → Y := fun x => d (p x)

def labelFiber (d : X → Y) (p : Equiv.Perm X) :=
  {r : Equiv.Perm X // target d r=target d p}

instance labelFiberFintype (d : X → Y) (p : Equiv.Perm X) : Fintype (labelFiber d p) := by
  classical
  unfold labelFiber
  infer_instance

/-- r ↦ r ∘ p⁻¹ ∘ q, with inverse r ↦ r ∘ q⁻¹ ∘ p. -/
def fiberEquiv (d : X → Y) (p q : Equiv.Perm X) : labelFiber d p ≃ labelFiber d q where
  toFun r := ⟨q.trans (p.symm.trans r.val),by
    funext x
    have h := congrFun r.property (p.symm (q x))
    simpa [target] using h⟩
  invFun r := ⟨p.trans (q.symm.trans r.val),by
    funext x
    have h := congrFun r.property (q.symm (p x))
    simpa [target] using h⟩
  left_inv r := by
    apply Subtype.ext
    ext x
    simp
  right_inv r := by
    apply Subtype.ext
    ext x
    simp

theorem permutation_fiber_card (d : X → Y) (p q : Equiv.Perm X) :
    SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (target d) (target d p)=
      SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (target d) (target d q) := by
  classical
  have h := Fintype.card_congr (fiberEquiv d p q)
  simpa only [labelFiber,Fintype.card_subtype,SixBirdsBH.Decoding.Counting.Core.multiplicity] using h

theorem all_permutation_uniformity (d : X → Y) :
    ∀ t ∈ targets Finset.univ (target d),
      SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (target d) t=
        SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (target d) (target d (Equiv.refl X)) := by
  intro t ht
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
  exact permutation_fiber_card d p (Equiv.refl X)

/-- General common-carrier uniform label probability equals distinct target
probability for the full permutation orbit of ANY fixed finite target. -/
theorem actual_permutation_fraction {C : Type*} [DecidableEq C]
    (d : X → Y) (codes : Finset C) (denote : C → (X → Y)) :
    ((successfulLabels Finset.univ (target d) codes denote).card : ℚ)/
      Fintype.card (Equiv.Perm X) =
    ((hits Finset.univ (target d) codes denote).card : ℚ)/
      (targets Finset.univ (target d)).card := by
  simpa only [Finset.card_univ] using uniform_multiplicity_fraction
    Finset.univ (target d) codes denote _ (all_permutation_uniformity d)
    (by simp : (Finset.univ : Finset (Equiv.Perm X)).card≠0)

/-- All finite sizes, including empty X: the earned orbit count is exactly
|Perm X| divided into equal target fibers. -/
theorem orbit_multiplicity_partition (d : X → Y) :
    (Fintype.card X).factorial=
      (targets Finset.univ (target d)).card *
        SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (target d) (target d (Equiv.refl X)) := by
  have h := (uniform_multiplicity_counts Finset.univ (target d)
    (∅ : Finset Unit) (fun _ => d) _ (all_permutation_uniformity d)).1
  simpa [Fintype.card_perm] using h

#print axioms fiberEquiv
#print axioms permutation_fiber_card
#print axioms all_permutation_uniformity
#print axioms actual_permutation_fraction
#print axioms orbit_multiplicity_partition
end SixBirdsBH.Decoding.Counting.Permutation
