import SixBirdsBH.Decoding.Counting.Permutations

/-! Filtering full reversible labelings by fiber constancy removes whole
TARGET fibers, so the inherited uniformity is proved. This does not hold for
an arbitrary subset of names, as the frozen skew-family control demonstrates.
The source/reached target equality is proved before counting. -/
noncomputable section
namespace SixBirdsBH.Decoding.Counting.Admissible
open SixBirdsBH.Decoding.Counting.Core
attribute [local instance] Classical.propDecidable
variable {L T C : Type*} [DecidableEq L] [DecidableEq T] [DecidableEq C]

/-- A validity predicate evaluated on the induced function itself. -/
def retainedLabels (labels : Finset L) (d : L → T) (Valid : T → Prop)
    [DecidablePred Valid] : Finset L := labels.filter (fun l => Valid (d l))

theorem retained_target_valid (labels : Finset L) (d : L → T) (Valid : T → Prop)
    [DecidablePred Valid] (t : T) (ht : t ∈ targets (retainedLabels labels d Valid) d) :
    Valid t := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
  exact (Finset.mem_filter.mp hl).2

theorem retained_target_old (labels : Finset L) (d : L → T) (Valid : T → Prop)
    [DecidablePred Valid] (t : T) (ht : t ∈ targets (retainedLabels labels d Valid) d) :
    t ∈ targets labels d := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨l,(Finset.mem_filter.mp hl).1,rfl⟩

theorem retained_multiplicity (labels : Finset L) (d : L → T) (Valid : T → Prop)
    [DecidablePred Valid] (t : T) (ht : Valid t) :
    SixBirdsBH.Decoding.Counting.Core.multiplicity (retainedLabels labels d Valid) d t =
      SixBirdsBH.Decoding.Counting.Core.multiplicity labels d t := by
  unfold SixBirdsBH.Decoding.Counting.Core.multiplicity
  congr 1
  ext l
  simp only [retainedLabels,Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,h.2.symm ▸ ht⟩,h.2⟩

theorem filtering_targets_preserves_uniformity (labels : Finset L) (d : L → T)
    (Valid : T → Prop) [DecidablePred Valid] (k : Nat)
    (hk : ∀ t ∈ targets labels d, SixBirdsBH.Decoding.Counting.Core.multiplicity labels d t=k) :
    ∀ t ∈ targets (retainedLabels labels d Valid) d,
      SixBirdsBH.Decoding.Counting.Core.multiplicity (retainedLabels labels d Valid) d t=k := by
  intro t ht
  rw [retained_multiplicity labels d Valid t (retained_target_valid labels d Valid t ht)]
  exact hk t (retained_target_old labels d Valid t ht)

section Source
variable {X Q Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The induced target chart loses no distinctions among fiber-constant source
functions when Q is the actual common reached carrier. -/
theorem induced_target_equality_iff (q : X → Q) (hq : Function.Surjective q)
    (t u : X → Y) (ht : FiberConstant q t) (hu : FiberConstant q u) :
    inducedTarget q hq t=inducedTarget q hq u ↔ t=u := by
  constructor
  · intro he
    funext x
    calc
      t x=inducedTarget q hq t (q x) := (induced_target_pullback q hq t ht x).symm
      _=inducedTarget q hq u (q x) := congrFun he (q x)
      _=u x := induced_target_pullback q hq u hu x
  · rintro rfl
    rfl

/-- Exact original C.3 filtering: every admitted relabeling has a target on Q.
Full permutation orbit multiplicity remains uniform AFTER admissibility.
The cardinality can be zero; probability uses a separate nonempty premise. -/
theorem actual_fiber_constant_permutation_uniformity (q : X → Q) (d : X → Y) :
    let labels := retainedLabels Finset.univ (SixBirdsBH.Decoding.Counting.Permutation.target d) (FiberConstant q)
    ∀ t ∈ targets labels (SixBirdsBH.Decoding.Counting.Permutation.target d),
      SixBirdsBH.Decoding.Counting.Core.multiplicity labels (SixBirdsBH.Decoding.Counting.Permutation.target d) t=
        SixBirdsBH.Decoding.Counting.Core.multiplicity Finset.univ (SixBirdsBH.Decoding.Counting.Permutation.target d)
          (SixBirdsBH.Decoding.Counting.Permutation.target d (Equiv.refl X)) := by
  classical
  exact filtering_targets_preserves_uniformity Finset.univ (SixBirdsBH.Decoding.Counting.Permutation.target d)
    (FiberConstant q) _ (SixBirdsBH.Decoding.Counting.Permutation.all_permutation_uniformity d)
end Source

#print axioms retained_multiplicity
#print axioms filtering_targets_preserves_uniformity
#print axioms induced_target_equality_iff
#print axioms actual_fiber_constant_permutation_uniformity
end SixBirdsBH.Decoding.Counting.Admissible
