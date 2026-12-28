import SixBirdsBH.Access.Cech.Support.Core

/-! Positivity supplies an actual allowed global OUTCOME. Its rational Dirac
cochain, not a real conditional probability vector, enters the Q-valued
relative complex. No converse quantum gluing assertion is made. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechSupport

def sectionDirac (a b r : Bool) : Vertices := (point a,(point b,pairPoint a r))
def anchorAt (a r : Bool) : Vertices := (point a,(point r,pairPoint a r))

theorem dirac_supported_compatible (a b r : Bool) (hab : a≠b) (hbr : b≠r) :
    deltaF (sectionDirac a b r)=0 := by
  have hb : b=(!a) := by cases a <;> cases b <;> simp_all
  have hr : r=(!b) := by cases b <;> cases r <;> simp_all
  subst b
  subst r
  cases a <;> ext s <;> cases s <;>
    norm_num [sectionDirac,deltaF,flip,arA,arR,point,pairPoint,Fintype.sum_bool]

theorem dirac_anchor_return (a b r : Bool) (hbr : b≠r) :
    retain0 (sectionDirac a b r)=anchorAt a r := by
  have hr : r=(!b) := by cases b <;> cases r <;> simp_all
  subst r
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext s;cases b <;> cases s <;> norm_num [retain0,sectionDirac,anchorAt,flip,point]
    · rfl

/-- A positive anchor event has a positive global outcome. Zero local pair
probabilities plus nonnegativity force that outcome into BOTH actual supports. -/
theorem positive_global_outcome (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (a r : Bool) (hm : 0<∑b,μ a b r) :
    ∃b,0<μ a b r ∧ a≠b ∧ b≠r := by
  obtain ⟨b,_,hb⟩ := (Finset.sum_pos_iff_of_nonneg (fun b _ => hn a b r)).mp hm
  refine ⟨b,hb,?_,?_⟩
  · intro he
    subst b
    have hle : μ a a r≤∑s,μ a a s :=
      Finset.single_le_sum (fun s _ => hn a a s) (Finset.mem_univ r)
    rw [hAB] at hle
    linarith
  · intro he
    subst r
    have hle : μ a b b≤∑s,μ s b b :=
      Finset.single_le_sum (fun s _ => hn s b b) (Finset.mem_univ a)
    rw [hBR] at hle
    linarith

theorem positive_global_law_rational_lift (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (a r : Bool) (hm : 0<∑b,μ a b r) :
    ∃v : Vertices,retain0 v=anchorAt a r ∧ deltaF v=0 := by
  obtain ⟨b,hb,hab,hbr⟩ := positive_global_outcome μ hn hAB hBR a r hm
  exact ⟨sectionDirac a b r,dirac_anchor_return a b r hbr,dirac_supported_compatible a b r hab hbr⟩

/-- The connecting-class return is explicit: subtract a compatible Dirac
lift from the chosen physical anchor lift, obtaining a relative coboundary. -/
theorem compatible_lift_class_zero (v : Vertices)
    (hr : retain0 v=anchorReading) (hc : deltaF v=0) : actualClass=0 := by
  let g : G0 := ⟨anchorLift-v,by
    change retain0 (anchorLift-v)=0
    rw [map_sub,actual_anchor_lift,hr,sub_self]⟩
  have hg : deltaG g=actualCocycle := by
    apply Subtype.ext
    change deltaF (anchorLift-v)=actualDatum
    rw [map_sub,actual_lift_differential,hc,sub_zero]
  change (Submodule.Quotient.mk actualCocycle : H1)=0
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range deltaG)).mpr
  exact ⟨g,hg⟩

/-- This is the precise source implication needed from the actual quantum
Born law. It is not an iff between H1 vanishing and PSD quantum extension. -/
theorem positive_global_law_forces_zero_class (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (hm : 0<∑b,μ false b true) : actualClass=0 := by
  obtain ⟨v,hr,hc⟩ := positive_global_law_rational_lift μ hn hAB hBR false true hm
  exact compatible_lift_class_zero v hr hc

theorem no_positive_global_law (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (hm : 0<∑b,μ false b true) : False :=
  actual_relative_class_nonzero (positive_global_law_forces_zero_class μ hn hAB hBR hm)

/-- Zero relative class at another actual positive anchor does not assert a
positive quantum extension; it has an explicit compatible support-section lift. -/
theorem equal_anchor_support_control :
    retain0 (sectionDirac false true false)=anchorAt false false ∧
    deltaF (sectionDirac false true false)=0 :=
  ⟨dirac_anchor_return _ _ _ (by decide),dirac_supported_compatible _ _ _ (by decide) (by decide)⟩

end SixBirdsBH.Access.CechSupport
