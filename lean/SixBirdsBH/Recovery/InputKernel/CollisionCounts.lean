/- Original B.2 exact split-pair count packet. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Recovery.InputKernel.CollisionBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Exact conditioned-catalog split-pair counts from the actual source bridge.
Source construction only. No execution, instance evaluation, or compiler
acceptance is asserted. The count is for conditioned diary/formation labels;
formation is not averaged before comparing densities.
-/
noncomputable section
open scoped CharTwo
namespace SixBirdsBH.Recovery.CollisionCounts
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CollisionBridge
attribute [local instance] Classical.propDecidable
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

abbrev Catalog (D F : Type*) := (D → ZMod 2) × (F → ZMod 2)

local instance spaceFintype (E : Submodule (ZMod 2) (Catalog D F)) : Fintype E :=
  Fintype.ofFinite _

def diaryProjection (E : Submodule (ZMod 2) (Catalog D F)) : E →ₗ[ZMod 2] (D → ZMod 2) where
  toFun v := v.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def BadDelta (E : Submodule (ZMod 2) (Catalog D F)) := {v : E // v.val.1 ≠ 0}

local instance badDeltaFintype (E : Submodule (ZMod 2) (Catalog D F)) : Fintype (BadDelta E) := by
  unfold BadDelta
  infer_instance

/-- Ordered actual equal-density pairs whose conditioned diary inputs differ.
The binary catalog is related to the complete Bool catalog by coefficientEquiv. -/
def OrderedSplit (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  {p : Catalog D F × Catalog D F // p.1.1 ≠ p.2.1 ∧
    classicalAccessDensity S c J (coefficientEquiv D p.1.1) (coefficientEquiv F p.1.2) =
      classicalAccessDensity S c J (coefficientEquiv D p.2.1) (coefficientEquiv F p.2.2)}

local instance orderedSplitFintype (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Fintype (OrderedSplit S c J) := by
  unfold OrderedSplit
  infer_instance

/-- Unordered count. The fixed-point-free swap and exact factor two are proved below. -/
def splitPairCount (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : ℕ := Fintype.card (OrderedSplit S c J) / 2

private theorem coefficient_bit {W : Type*} (v : W → ZMod 2) (w : W) :
    bitValue (coefficientEquiv W v w) = v w := bitValue_finTwo _

private theorem binary_source_equal_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (l l' : Catalog D F) :
    classicalAccessDensity S c J (coefficientEquiv D l.1) (coefficientEquiv F l.2) =
      classicalAccessDensity S c J (coefficientEquiv D l'.1) (coefficientEquiv F l'.2) ↔
    l+l' ∈ collisionSpace (S.compiled c.val) (accessSet (order:=order) c J) := by
  simpa only [coefficient_bit] using original_equal_iff_collisionSpace S c J
    (coefficientEquiv D l.1) (coefficientEquiv D l'.1)
    (coefficientEquiv F l.2) (coefficientEquiv F l'.2)

private theorem diary_add_self (a : D → ZMod 2) : a+a=0 := by
  funext d
  exact CharTwo.add_self_eq_zero _

private theorem catalog_add_self (a : Catalog D F) : a+a=0 := by
  apply Prod.ext <;> funext d <;> exact CharTwo.add_self_eq_zero _

private theorem diary_sum_ne_zero (a b : D → ZMod 2) (h : a ≠ b) : a+b ≠ 0 := by
  intro he
  apply h
  have hh := congrArg (fun x => x+b) he
  simpa only [add_assoc,diary_add_self,add_zero,zero_add] using hh

/-- Every actual pair is uniquely its first conditioned input and its nonzero-
diary collision difference. Actual density equality is used, not assumed. -/
private def pairDeltaEquiv (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    OrderedSplit S c J ≃ Catalog D F ×
      BadDelta (collisionSpace (S.compiled c.val) (accessSet (order:=order) c J)) where
  toFun p := (p.val.1,⟨⟨p.val.1+p.val.2,
    (binary_source_equal_iff S c J _ _).mp p.property.2⟩,
      diary_sum_ne_zero _ _ p.property.1⟩)
  invFun p := ⟨(p.1,p.1+p.2.val.val),by
    constructor
    · intro he
      apply p.2.property
      have hh : p.1.1+0 = p.1.1+p.2.val.val.1 := by simpa only [add_zero] using he
      exact (add_left_cancel hh).symm
    · apply (binary_source_equal_iff S c J _ _).mpr
      simpa only [← add_assoc,catalog_add_self,zero_add] using p.2.val.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp only [← add_assoc,catalog_add_self,zero_add]
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Subtype.ext
      simp only [← add_assoc,catalog_add_self,zero_add]

theorem bad_delta_card (E : Submodule (ZMod 2) (Catalog D F)) :
    Fintype.card (BadDelta E) =
      2 ^ Module.finrank (ZMod 2) E -
        2 ^ (Module.finrank (ZMod 2) E -
          Module.finrank (ZMod 2) (LinearMap.range (diaryProjection E))) := by
  letI : Fintype (LinearMap.ker (diaryProjection E)) := by
    change Fintype {v : E // diaryProjection E v = 0}
    infer_instance
  have hdim := (diaryProjection E).finrank_range_add_finrank_ker
  have hk : Module.finrank (ZMod 2) (LinearMap.ker (diaryProjection E)) =
      Module.finrank (ZMod 2) E -
        Module.finrank (ZMod 2) (LinearMap.range (diaryProjection E)) := by omega
  have hc : Fintype.card (BadDelta E) = Fintype.card E -
      Fintype.card (LinearMap.ker (diaryProjection E)) := by
    exact Fintype.card_subtype_compl (fun v : E => diaryProjection E v = 0)
  rw [hc,Module.card_eq_pow_finrank (K:=ZMod 2) (V:=E),
    Module.card_eq_pow_finrank (K:=ZMod 2) (V:=LinearMap.ker (diaryProjection E)),ZMod.card,hk]

/-- Exact actual ordered-pair count, using the projected K dimension and
the rank of its diary projection, not the dimension of K itself. -/
theorem actual_ordered_pair_count (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    let E := collisionSpace (S.compiled c.val) (accessSet (order:=order) c J)
    let e := Module.finrank (ZMod 2) E
    let r := Module.finrank (ZMod 2) (LinearMap.range (diaryProjection E))
    Fintype.card (OrderedSplit S c J) =
      2 ^ (Fintype.card D + Fintype.card F) * (2^e - 2^(e-r)) := by
  dsimp only
  rw [Fintype.card_congr (pairDeltaEquiv S c J),Fintype.card_prod,bad_delta_card]
  congr 1
  simp only [Catalog,Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_add]

def swapPair (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Equiv.Perm (OrderedSplit S c J) where
  toFun p := ⟨(p.val.2,p.val.1),Ne.symm p.property.1,p.property.2.symm⟩
  invFun p := ⟨(p.val.2,p.val.1),Ne.symm p.property.1,p.property.2.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem actual_pair_endpoints_ne (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : OrderedSplit S c J) : p.val.1 ≠ p.val.2 := by
  intro he
  exact p.property.1 (congrArg Prod.fst he)

theorem swapPair_involutive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Function.Involutive (swapPair S c J) := by
  intro p
  exact Subtype.ext rfl

theorem swapPair_no_fixed_points (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (p : OrderedSplit S c J) : swapPair S c J p ≠ p := by
  intro he
  apply p.property.1
  exact (congrArg (fun q : OrderedSplit S c J => q.val.1.1) he).symm

theorem actual_ordered_pair_count_even (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : 2 ∣ Fintype.card (OrderedSplit S c J) := by
  classical
  have hp : (swapPair S c J)^2 = 1 := by
    ext p
    exact swapPair_involutive S c J p
  have hs : (swapPair S c J).support = Finset.univ := by
    ext p
    simp only [Equiv.Perm.mem_support,Finset.mem_univ,iff_true]
    exact swapPair_no_fixed_points S c J p
  simpa only [hs,Finset.card_univ] using Equiv.Perm.two_dvd_card_support hp

/-- The natural division is exact, including empty diaries/catalog degeneracies. -/
theorem actual_splitPairCount_twice (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    2 * splitPairCount S c J = Fintype.card (OrderedSplit S c J) := by
  have hdiv := actual_ordered_pair_count_even S c J
  obtain ⟨k,hk⟩ := hdiv
  unfold splitPairCount
  omega

theorem actual_splitPairCount_formula (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    let E := collisionSpace (S.compiled c.val) (accessSet (order:=order) c J)
    let e := Module.finrank (ZMod 2) E
    let r := Module.finrank (ZMod 2) (LinearMap.range (diaryProjection E))
    splitPairCount S c J =
      (2 ^ (Fintype.card D + Fintype.card F) * (2^e - 2^(e-r))) / 2 := by
  dsimp only
  unfold splitPairCount
  rw [actual_ordered_pair_count]

end SixBirdsBH.Recovery.CollisionCounts
