import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function

noncomputable section
namespace SixBirdsBH.Horizon
variable {I E B Q T : Type*}

def horizonRecord (β : I → B) (ε : E → Q) : I × E → B × Q :=
  fun h => (β h.1,ε h.2)

/-- Original F33 definition: the target is insensitive to changing either
factor while its respective boundary/classification record remains fixed. -/
def HorizonBounded (β : I → B) (ε : E → Q) (t : I × E → T) : Prop :=
  ∀ i j e f,β i=β j → ε e=ε f → t (i,e)=t (j,f)

theorem horizon_bounded_iff_fiber_constant (β : I → B) (ε : E → Q) (t : I × E → T) :
    HorizonBounded β ε t ↔
      ∀ h k,horizonRecord β ε h=horizonRecord β ε k → t h=t k := by
  constructor
  · intro ht h k he
    exact ht h.1 k.1 h.2 k.2 (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro ht i j e f hi he
    exact ht (i,e) (j,f) (Prod.ext hi he)

/-- Descent including uniqueness, with the original surjectivity hypothesis.
No inhabitance of the target, or value on an unreached record, is assumed. -/
theorem horizon_sufficiency (β : I → B) (ε : E → Q) (t : I × E → T)
    (hπ : Function.Surjective (horizonRecord β ε)) :
    HorizonBounded β ε t ↔ ∃! f : B × Q → T,f ∘ horizonRecord β ε=t := by
  rw [horizon_bounded_iff_fiber_constant]
  constructor
  · intro ht
    let f : B × Q → T := fun y => t (Classical.choose (hπ y))
    have hf (h : I × E) : f (horizonRecord β ε h)=t h :=
      ht _ h (Classical.choose_spec (hπ (horizonRecord β ε h)))
    refine ⟨f,funext hf,?_⟩
    intro g hg
    funext y
    obtain ⟨h,rfl⟩ := hπ y
    exact (congrFun hg h).trans (hf h).symm
  · rintro ⟨f,hf,_⟩ h k he
    calc
      t h=f (horizonRecord β ε h) := (congrFun hf h).symm
      _=f (horizonRecord β ε k) := congrArg f he
      _=t k := congrFun hf k

/-- With a true product history domain, the reached record is a product of
the two reached ranges. This does not assert that an arbitrary constrained
subset of I×E has product-shaped joint reach. -/
def reachedHorizonRecord (β : I → B) (ε : E → Q) :
    I × E → Set.range β × Set.range ε :=
  fun h => (⟨β h.1,Set.mem_range_self h.1⟩,⟨ε h.2,Set.mem_range_self h.2⟩)

theorem reached_horizon_record_surjective (β : I → B) (ε : E → Q) :
    Function.Surjective (reachedHorizonRecord β ε) := by
  rintro ⟨⟨b,⟨i,rfl⟩⟩,⟨q,⟨e,rfl⟩⟩⟩
  exact ⟨(i,e),rfl⟩

/-- Thus the original target descends uniquely on its actual reached product
even when the originally declared B or Q contains unused values. -/
theorem horizon_sufficiency_on_reach (β : I → B) (ε : E → Q) (t : I × E → T) :
    HorizonBounded β ε t ↔
      ∃! f : Set.range β × Set.range ε → T,f ∘ reachedHorizonRecord β ε=t := by
  let β' : I → Set.range β := fun i => ⟨β i,Set.mem_range_self i⟩
  let ε' : E → Set.range ε := fun e => ⟨ε e,Set.mem_range_self e⟩
  have he : HorizonBounded β ε t ↔ HorizonBounded β' ε' t := by
    constructor
    · intro ht i j e f hi hh
      exact ht i j e f (congrArg Subtype.val hi) (congrArg Subtype.val hh)
    · intro ht i j e f hi hh
      exact ht i j e f (Subtype.ext hi) (Subtype.ext hh)
  rw [he]
  exact horizon_sufficiency β' ε' t (reached_horizon_record_surjective β ε)

theorem horizon_bounded_family {Idx : Type*} {T : Idx → Type*}
    (β : I → B) (ε : E → Q) (t : (σ : Idx) → I × E → T σ) :
    HorizonBounded β ε (fun h σ => t σ h) ↔ ∀ σ,HorizonBounded β ε (t σ) := by
  constructor
  · intro ht σ i j e f hi he
    exact congrFun (ht i j e f hi he) σ
  · intro ht i j e f hi he
    funext σ
    exact ht σ i j e f hi he

end SixBirdsBH.Horizon
