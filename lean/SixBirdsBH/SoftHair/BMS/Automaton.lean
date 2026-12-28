import MemoryMonoid.Classification
import Mathlib.Data.ZMod.Basic

/-! Finite edge translations inside the rotational BMS affine action.
The admitted monoid consists exactly of translations composed with the declared
angular half-turn; arbitrary permutations are not admitted. The full translation
subgroup, not only one cyclic element, is exhibited at minimum rank. The sphere
action adapter and the growing-window/no-wrap limit are separate consumers. -/
noncomputable section

namespace SixBirdsBH.SoftHair.BMS

open MemoryMonoid
attribute [local instance] Classical.propDecidable

abbrev Memory (I : Type) (q : ℕ) := I → ZMod q
abbrev Carrier (I : Type) (q : ℕ) := Bool × Memory I q

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

def current : Carrier I q → Bool := Prod.fst

/-- Pullback by the physical angular half-turn supplied by the sphere adapter. -/
def rotate (sigma : I ≃ I) (h : Memory I q) : Memory I q := fun i => h (sigma i)

def rotatePower (sigma : I ≃ I) (b : Bool) (h : Memory I q) : Memory I q :=
  if b then rotate sigma h else h

theorem rotate_involution (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (h : Memory I q) : rotate sigma (rotate sigma h) = h := by
  funext i
  simp [rotate, hs i]

def translation (h : Memory I q) : Transformation (Carrier I q) :=
  fun x => (x.1, h+x.2)

def angular (sigma : I ≃ I) : Transformation (Carrier I q) :=
  fun x => (x.1, rotate sigma x.2)

/-- Exact finite semidirect affine action; b records the half-turn component. -/
def affine (sigma : I ≃ I) (b : Bool) (h : Memory I q) : Transformation (Carrier I q) :=
  fun x => (x.1, h+rotatePower sigma b x.2)

theorem affine_identity (sigma : I ≃ I) :
    affine sigma false (0 : Memory I q) = Transformation.identity := by
  funext x
  simp [affine, rotatePower, Transformation.identity]

theorem translation_eq_affine (sigma : I ≃ I) (h : Memory I q) :
    translation h = affine sigma false h := rfl

theorem angular_eq_affine (sigma : I ≃ I) :
    angular (q:=q) sigma = affine sigma true 0 := by
  funext x
  simp [angular, affine, rotatePower]

/-- Chronological composition uses the actual pullback action on translations. -/
theorem affine_comp (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (c b : Bool) (k h : Memory I q) :
    Transformation.comp (affine sigma c k) (affine sigma b h) =
      affine sigma (Bool.xor c b) (k+rotatePower sigma c h) := by
  funext x
  apply Prod.ext
  · rfl
  · funext i
    cases c <;> cases b <;>
      simp [Transformation.comp, affine, rotatePower, rotate, hs i, add_assoc]

theorem affine_inverse_left (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (b : Bool) (h : Memory I q) :
    Transformation.comp (affine sigma b (-rotatePower sigma b h)) (affine sigma b h) =
      Transformation.identity := by
  funext x
  apply Prod.ext
  · rfl
  · funext i
    cases b <;> simp [Transformation.comp, Transformation.identity, affine,
      rotatePower, rotate, hs i, add_assoc]

theorem affine_inverse_right (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (b : Bool) (h : Memory I q) :
    Transformation.comp (affine sigma b h) (affine sigma b (-rotatePower sigma b h)) =
      Transformation.identity := by
  funext x
  apply Prod.ext
  · rfl
  · funext i
    cases b <;> simp [Transformation.comp, Transformation.identity, affine,
      rotatePower, rotate, hs i, add_assoc]

theorem affine_bijective (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (b : Bool) (h : Memory I q) : Function.Bijective (affine sigma b h) := by
  have hl : Function.LeftInverse (affine sigma b (-rotatePower sigma b h)) (affine sigma b h) :=
    fun x => congrFun (affine_inverse_left sigma hs b h) x
  have hr : Function.RightInverse (affine sigma b (-rotatePower sigma b h)) (affine sigma b h) :=
    fun x => congrFun (affine_inverse_right sigma hs b h) x
  exact ⟨hl.injective, hr.surjective⟩

def affineMonoid (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    TransformationMonoid (Carrier I q) where
  Mem L := ∃ b h, L = affine sigma b h
  identity_mem := ⟨false, 0, (affine_identity sigma).symm⟩
  comp_mem := by
    rintro before after ⟨b,h,rfl⟩ ⟨c,k,rfl⟩
    exact ⟨Bool.xor c b, k+rotatePower sigma c h, affine_comp sigma hs c b k h⟩

theorem admitted_inverse (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (L : Transformation (Carrier I q)) (hL : (affineMonoid sigma hs).Mem L) :
    ∃ K, (affineMonoid sigma hs).Mem K ∧
      Transformation.comp K L = Transformation.identity ∧
      Transformation.comp L K = Transformation.identity := by
  rcases hL with ⟨b,h,rfl⟩
  exact ⟨affine sigma b (-rotatePower sigma b h), ⟨b,_,rfl⟩,
    affine_inverse_left sigma hs b h, affine_inverse_right sigma hs b h⟩

/-- Every admitted affine action is current-trivial on the declared Bool
current view, while its edge-memory action can be nontrivial. -/
theorem affine_preserves_current (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    FiberPreservingMonoid (current (I:=I) (q:=q)) (affineMonoid sigma hs) := by
  rintro L ⟨b,h,rfl⟩ x
  rfl

theorem affine_rank (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (L : Transformation (Carrier I q)) (hL : (affineMonoid sigma hs).Mem L) :
    transformationRank L = Fintype.card (Carrier I q) := by
  rcases hL with ⟨b,h,rfl⟩
  unfold transformationRank
  rw [Finset.card_image_of_injective _ (affine_bijective sigma hs b h).1]
  simp

def minimumData (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    MinimumRankData (affineMonoid (q:=q) sigma hs) where
  minimum := Fintype.card (Carrier I q)
  witness := Transformation.identity
  witness_mem := (affineMonoid sigma hs).identity_mem
  witness_rank := affine_rank sigma hs _ (affineMonoid sigma hs).identity_mem
  minimum_le := by intro L hL; rw [affine_rank sigma hs L hL]

theorem translation_zero : translation (0 : Memory I q) = Transformation.identity := by
  funext x
  simp [translation, Transformation.identity]

theorem translation_comp (k h : Memory I q) :
    Transformation.comp (translation k) (translation h) = translation (k+h) := by
  funext x
  simp [Transformation.comp, translation, add_assoc]

theorem translations_commute (h k : Memory I q) :
    Transformation.comp (translation h) (translation k) =
      Transformation.comp (translation k) (translation h) := by
  rw [translation_comp, translation_comp, add_comm h k]

theorem angular_involution (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    Function.Involutive (angular (q:=q) sigma) := by
  intro x
  apply Prod.ext
  · rfl
  · exact rotate_involution sigma hs x.2

/-- The supertranslation subgroup is normal: angular conjugation pulls back
its edge function. This does not declare the full affine group abelian. -/
theorem angular_conjugates_translation (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (h : Memory I q) :
    Transformation.comp (angular sigma) (Transformation.comp (translation h) (angular sigma)) =
      translation (rotate sigma h) := by
  funext x
  apply Prod.ext
  · rfl
  · funext i
    simp [Transformation.comp, angular, translation, rotate, hs i]

theorem translation_injective : Function.Injective (translation (I:=I) (q:=q)) := by
  intro h k he
  have hx := congrArg (fun L : Transformation (Carrier I q) => (L (false,0)).2) he
  simpa [translation] using hx

/-- The full edge translation group as an explicit local group of the exact
affine monoid. Inverse parameters are read from the action at zero. -/
def translationGroup (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    LocalGroupWitness (affineMonoid (q:=q) sigma hs) where
  Carrier L := ∃ h : Memory I q, L = translation h
  unit := Transformation.identity
  unit_carrier := ⟨0, translation_zero.symm⟩
  carrier_mem := by
    rintro L ⟨h,rfl⟩
    exact ⟨false,h,translation_eq_affine sigma h⟩
  comp_carrier := by
    rintro before after ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨k+h,translation_comp k h⟩
  unit_left := by intro L _; exact Transformation.identity_comp L
  unit_right := by intro L _; exact Transformation.comp_identity L
  inverse L := translation (-(L (false,0)).2)
  inverse_carrier := by
    rintro L ⟨h,rfl⟩
    exact ⟨-h, by simp [translation]⟩
  inverse_left := by
    rintro L ⟨h,rfl⟩
    funext x
    simp [translation, Transformation.comp, Transformation.identity]
  inverse_right := by
    rintro L ⟨h,rfl⟩
    funext x
    simp [translation, Transformation.comp, Transformation.identity]

def translationEquiv (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    Memory I q ≃ {L // (translationGroup (q:=q) sigma hs).Carrier L} where
  toFun h := ⟨translation h, h, rfl⟩
  invFun L := (L.1 (false,0)).2
  left_inv h := by simp [translation]
  right_inv := by
    rintro ⟨L,⟨h,rfl⟩⟩
    apply Subtype.ext
    simp [translation]

theorem memory_card : Fintype.card (Memory I q) = q^(Fintype.card I) := by
  simp [Memory, ZMod.card]

theorem translationGroup_card (sigma : I ≃ I) (hs : Function.Involutive sigma) :
    Fintype.card {L // (translationGroup (q:=q) sigma hs).Carrier L} = q^(Fintype.card I) := by
  rw [← Fintype.card_congr (translationEquiv (q:=q) sigma hs)]
  exact memory_card

theorem translationGroup_at_minimum (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (D : MinimumRankData (affineMonoid (q:=q) sigma hs)) :
    (translationGroup sigma hs).AtMinimumRank (D:=D) := by
  have hd : D.minimum = Fintype.card (Carrier I q) :=
    D.witness_rank.symm.trans (affine_rank sigma hs D.witness D.witness_mem)
  intro L hL
  have hm := (translationGroup sigma hs).carrier_mem L hL
  exact ⟨hm, (affine_rank sigma hs L hm).trans hd.symm⟩

def singleEdge (i : I) (a : ZMod q) : Memory I q := fun k => if k=i then a else 0

theorem rotate_singleEdge (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (i : I) (a : ZMod q) : rotate sigma (singleEdge i a) = singleEdge (sigma i) a := by
  funext k
  have he : sigma k = i ↔ k = sigma i := by
    constructor
    · intro h
      have h' := congrArg sigma h
      simpa only [hs k] using h'
    · intro h
      rw [h, hs i]
  simp [rotate, singleEdge, he]

theorem translationGroup_nontrivial (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (hq : 3 ≤ q) (hi : Nonempty I) : (translationGroup (q:=q) sigma hs).Nontrivial := by
  letI : Fact (1 < q) := ⟨by omega⟩
  obtain ⟨i⟩ := hi
  refine ⟨translation (singleEdge i 1), ⟨singleEdge i 1,rfl⟩, ?_⟩
  intro he
  have hx := congrArg (fun L : Transformation (Carrier I q) => (L (false,0)).2 i) he
  simpa [translationGroup, translation, singleEdge, Transformation.identity] using hx

theorem hasKernelGroup (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (D : MinimumRankData (affineMonoid (q:=q) sigma hs))
    (hq : 3 ≤ q) (hi : Nonempty I) : HasKernelGroup D :=
  ⟨translationGroup sigma hs, translationGroup_nontrivial sigma hs hq hi,
    translationGroup_at_minimum sigma hs D⟩

/-- A moved physical edge gives noncommuting affine actions, despite the
translation subgroup itself being abelian. Used by the SAME BMS protocol. -/
theorem angular_translation_noncommute (sigma : I ≃ I) (hs : Function.Involutive sigma)
    (hq : 3 ≤ q) (i : I) (hi : sigma i ≠ i) :
    Transformation.comp (angular sigma) (translation (singleEdge i (1:ZMod q))) ≠
      Transformation.comp (translation (singleEdge i 1)) (angular sigma) := by
  letI : Fact (1 < q) := ⟨by omega⟩
  intro he
  have hx := congrArg (fun L : Transformation (Carrier I q) => (L (false,0)).2 i) he
  simpa [Transformation.comp, angular, translation, rotate, singleEdge, hi] using hx

#print axioms Memory
#print axioms Carrier
#print axioms current
#print axioms rotate
#print axioms rotatePower
#print axioms rotate_involution
#print axioms translation
#print axioms angular
#print axioms affine
#print axioms affine_identity
#print axioms translation_eq_affine
#print axioms angular_eq_affine
#print axioms affine_comp
#print axioms affine_inverse_left
#print axioms affine_inverse_right
#print axioms affine_bijective
#print axioms affineMonoid
#print axioms admitted_inverse
#print axioms affine_preserves_current
#print axioms affine_rank
#print axioms minimumData
#print axioms translation_zero
#print axioms translation_comp
#print axioms translations_commute
#print axioms angular_involution
#print axioms angular_conjugates_translation
#print axioms translation_injective
#print axioms translationGroup
#print axioms translationEquiv
#print axioms memory_card
#print axioms translationGroup_card
#print axioms translationGroup_at_minimum
#print axioms singleEdge
#print axioms rotate_singleEdge
#print axioms translationGroup_nontrivial
#print axioms hasKernelGroup
#print axioms angular_translation_noncommute

end SixBirdsBH.SoftHair.BMS
