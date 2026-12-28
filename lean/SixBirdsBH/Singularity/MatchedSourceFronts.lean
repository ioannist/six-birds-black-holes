import SixBirdsBH.Singularity.MatchedSourceReplay

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
variable {a b c y : ℝ} {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
variable {φ φ' : ℝ → ℝ}
def weakRow (a b : ℝ) (Y Z φ φ' : ℝ → ℝ) :=
  (∫ x in a..b, Z x * φ x) = -(∫ x in a..b, Y x * φ' x)

theorem integrate (hab : a ≤ b) (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (ht : ContinuousOn φ' (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivAt v (v₁ x) x)
    (hc : ContinuousOn v₁ (Icc a b)) (ha : v a = 0) (hb : v b = 0) :
    weakRow a b v v₁ φ φ' := by
  have hp : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hl : IntervalIntegrable (fun x => v₁ x*φ x) MeasureTheory.volume a b := (hc.mul hp).intervalIntegrable_of_Icc hab (μ:=MeasureTheory.volume)
  have hr : IntervalIntegrable (fun x => v x*φ' x) MeasureTheory.volume a b := (hv.mul ht).intervalIntegrable_of_Icc hab (μ:=MeasureTheory.volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hv.mul hp)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).mul (hφ x (Ioo_subset_Icc_self hx)))
    (hl.add hr)
  rw [intervalIntegral.integral_add hl hr] at h
  simp only [Pi.mul_apply,ha,hb,zero_mul,sub_self] at h
  exact eq_neg_of_add_eq_zero_left h

/-- u is the actual scaled inverse-clock coordinate. v includes the
smooth multipliers and may itself contain u. Thus this applies both to
the literal row f and to ζ f with the true orientation. Test values
need not vanish at any knot or even at the two exterior fronts. -/
theorem affine (hab : a ≤ b) (ha : u a = -1 ∨ u a = 1) (hb : u b = -1 ∨ u b = 1)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u₁ x) x)
    (hu' : ∀ x ∈ Icc a b, HasDerivAt u₁ (u₂ x) x) (cu : ContinuousOn u₂ (Icc a b))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v₁ x) x)
    (hv' : ∀ x ∈ Icc a b, HasDerivAt v₁ (v₂ x) x) (cv : ContinuousOn v₂ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (ht : ContinuousOn φ' (Icc a b)) :
    weakRow a b (wave v u) (one v v₁ u u₁) φ φ' ∧
    weakRow a b (one v v₁ u u₁) (two v v₁ v₂ u u₁ u₂) φ φ' := by
  have h1 (x : ℝ) (hx : x ∈ Icc a b) := point (hv x hx) (hu x hx)
  have h2 (x : ℝ) (hx : x ∈ Icc a b) := momentum (hv x hx) (hu x hx) (hv' x hx) (hu' x hx)
  have c1 : ContinuousOn (one v v₁ u u₁) (Icc a b) :=
    fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (two v v₁ v₂ u u₁ u₂) (Icc a b) := by
    have ux : ContinuousOn u (Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have uy : ContinuousOn u₁ (Icc a b) := fun x hx => (hu' x hx).continuousAt.continuousWithinAt
    have vx : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
    have vy : ContinuousOn v₁ (Icc a b) := fun x hx => (hv' x hx).continuousAt.continuousWithinAt
    unfold two cubic slope curve knots posPower
    fun_prop
  have el := ends (u₁:=u₁) (u₂:=u₂) (v:=v) (v₁:=v₁) (v₂:=v₂) ha
  have er := ends (u₁:=u₁) (u₂:=u₂) (v:=v) (v₁:=v₁) (v₂:=v₂) hb
  exact ⟨integrate hab hφ ht h1 c1 el.1 er.1,integrate hab hφ ht h2 c2 el.2.1 er.2.1⟩
end Replay

#print axioms Replay.integrate
#print axioms Replay.affine
end SixBirdsBH.Singularity.MatchedSource
