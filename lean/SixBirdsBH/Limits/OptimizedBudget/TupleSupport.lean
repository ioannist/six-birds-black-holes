import SixBirdsBH.Limits.OptimizedBudget.SupportConcentration

/-! Actual shared support of a finite tuple of Pauli labels. The full tuple
carrier is explicitly equivalent to words in 4^ell letters; the auxiliary
support concentration is inherited by this exact coordinate equivalence.
No independent physical row images or Gram-tuple source law are assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.TupleSupport
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical

abbrev RowTuple (W : Type*) [Fintype W] (ell : ℕ) := Fin ell → BinaryLabel W
abbrev Letter (ell : ℕ) := Fin ell → (ZMod 2 × ZMod 2)
variable {W : Type*} [Fintype W] [DecidableEq W]

def coordinates (ell : ℕ) : RowTuple W ell ≃ (W → Letter ell) where
  toFun rows w i := ((rows i).1 w,(rows i).2 w)
  invFun f i := (fun w=>(f w i).1,fun w=>(f w i).2)
  left_inv rows := by funext i; rfl
  right_inv f := by funext w i; exact Prod.eta (f w i)

def unionSupport (ell : ℕ) (I : Finset W) (rows : RowTuple W ell) : Finset W :=
  I.filter (fun w=>coordinates ell rows w≠0)

def ball (ell : ℕ) (I : Finset W) (b : ℕ) : Finset (RowTuple W ell) :=
  Finset.univ.filter (fun rows=>(unionSupport ell I rows).card≤b)

theorem letter_card (ell : ℕ) : Fintype.card (Letter ell)=4^ell := by
  simp only [Letter,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card]

theorem row_tuple_card (ell : ℕ) : Fintype.card (RowTuple W ell)=(4^Fintype.card W)^ell := by
  simp only [RowTuple,Fintype.card_fun,Fintype.card_fin,binary_label_card]

theorem unionSupport_subset (ell : ℕ) (I : Finset W) (rows : RowTuple W ell) :
    unionSupport ell I rows⊆I := Finset.filter_subset _ _

theorem mem_unionSupport (ell : ℕ) (I : Finset W) (rows : RowTuple W ell) (w : W) :
    w∈unionSupport ell I rows ↔ w∈I ∧ ∃i,(rows i).1 w≠0 ∨ (rows i).2 w≠0 := by
  have hz : coordinates ell rows w=0 ↔ ∀i,(rows i).1 w=0 ∧ (rows i).2 w=0 := by
    constructor
    · intro h i
      have hh := congrFun h i
      change ((rows i).1 w,(rows i).2 w)=(0,0) at hh
      exact Prod.mk.inj hh
    · intro h
      funext i
      exact Prod.ext (h i).1 (h i).2
  simp only [unionSupport,Finset.mem_filter,ne_eq,hz,not_forall,not_and_or]

theorem supportCount_eq_card (ell : ℕ) (I : Finset W) (rows : RowTuple W ell) :
    SupportConcentration.supportCount (0 : Letter ell) I (coordinates ell rows)=
      ((unionSupport ell I rows).card : ℝ) := by
  unfold SupportConcentration.supportCount eventCount unionSupport
  dsimp only
  calc
    _=∑w : I,if coordinates ell rows w.val≠0 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : coordinates ell rows w.val=0 <;> simp [h]
    _=∑w∈I,if coordinates ell rows w≠0 then (1 : ℝ) else 0 :=
      Finset.sum_coe_sort I (fun w : W=>if coordinates ell rows w≠0 then (1 : ℝ) else 0)
    _=_ := by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : coordinates ell rows w=0 <;> simp [h]

private theorem uniform_event_equiv {T U : Type*} [Fintype T] [Fintype U]
    [Nonempty T] [Nonempty U] (e : T ≃ U) (P : U → Prop) :
    eventMass (FiniteLaw.uniform T) (fun t=>P (e t))=
      eventMass (FiniteLaw.uniform U) P := by
  unfold eventMass
  change (∑t : T,if P (e t) then (Fintype.card T : ℝ)⁻¹ else 0)=
    ∑u : U,if P u then (Fintype.card U : ℝ)⁻¹ else 0
  rw [Fintype.card_congr e]
  exact e.sum_comp (fun u=>if P u then (Fintype.card U : ℝ)⁻¹ else 0)

/-- Exact auxiliary full-tuple tail, with Q=4^ell and no physical
independence assertion. The Gram-carrier conditioning is a separate return. -/
theorem full_support_tail (ell : ℕ) (I : Finset W) (epsilon : ℝ) (he : 0<epsilon) :
    eventMass (FiniteLaw.uniform (RowTuple W ell)) (fun rows=>
      epsilon≤|((unionSupport ell I rows).card : ℝ)-
        (I.card : ℝ)*((4 : ℝ)^ell-1)/(4 : ℝ)^ell|)≤
      ((I.card : ℝ)*((4 : ℝ)^ell-1)/((4 : ℝ)^ell)^2)/epsilon^2 := by
  have h := SupportConcentration.support_tail (0 : Letter ell) I epsilon he
  rw [←uniform_event_equiv (coordinates (W:=W) ell)] at h
  simpa only [supportCount_eq_card,letter_card,Nat.cast_pow,Nat.cast_ofNat] using h

end SixBirdsBH.Limits.OptimizedBudget.TupleSupport
