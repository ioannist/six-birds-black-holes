import SixBirdsBH.Closure.Smoothness.FermiBump

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

theorem increasing {u : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∃ d ≥ 0, HasDerivAt u d t) : MonotoneOn u (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_,_,hd⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,_,hd⟩ := h t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d,h₀,hd⟩ := h t (interior_subset ht)
    rwa [hd.deriv]

theorem compare {u : ℝ → ℝ} {x m M : ℝ} (hx : 0 ≤ x) (h₀ : u 0 = 0)
    (h : ∀ t ∈ Icc 0 x, ∃ d ∈ Icc m M, HasDerivAt u d t) :
    m*x ≤ u x ∧ u x ≤ M*x := by
  have ha : MonotoneOn (fun t => u t - m*t) (Icc 0 x) := by
    apply increasing
    intro t ht
    obtain ⟨d,hd,h'⟩ := h t ht
    exact ⟨d-m,sub_nonneg.mpr hd.1,by simpa using h'.sub ((hasDerivAt_id' t).const_mul m)⟩
  have hb : MonotoneOn (fun t => M*t-u t) (Icc 0 x) := by
    apply increasing
    intro t ht
    obtain ⟨d,hd,h'⟩ := h t ht
    exact ⟨M-d,sub_nonneg.mpr hd.2,by simpa using ((hasDerivAt_id' t).const_mul M).sub h'⟩
  have h₁ := ha ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  have h₂ := hb ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp only [h₀,mul_zero,sub_zero] at h₁ h₂
  exact ⟨sub_nonneg.mp h₁,sub_nonneg.mp h₂⟩

namespace Profile
variable (p : Profile) {δ y η : ℝ}

theorem slopes (hδ : 0 < δ) (he : η ∈ Ioo (0:ℝ) 1)
    (hp : ∀ z ∈ Icc (0:ℝ) η, 1/2 ≤ p.φ z) (hy : y ∈ Icc (0:ℝ) δ) :
    η*y/2 ≤ p.slope δ y ∧ p.slope δ y ≤ y := by
  have ht := mul_nonneg he.1.le hy.1
  have hu := mul_le_of_le_one_left hy.1 he.2.le
  have hm : MonotoneOn (p.slope δ) (Icc 0 y) :=
    increasing fun x _ => ⟨_,(p.range (x/δ)).1,p.curve δ x⟩
  have hr := compare (u:=p.slope δ) (m:=1/2) (M:=1) ht (by simp [slope]) (by
    intro z hz
    exact ⟨_,⟨hp _ ⟨div_nonneg hz.1 hδ.le,(div_le_iff₀ hδ).mpr
      (hz.2.trans (mul_le_mul_of_nonneg_left hy.2 he.1.le))⟩,(p.range _).2⟩,p.curve δ z⟩)
  have hc := compare (u:=p.slope δ) hy.1 (by simp [slope])
    (fun z _ => ⟨_,p.range (z/δ),p.curve δ z⟩)
  constructor
  · linarith only [hr.1,hm ⟨ht,hu⟩ ⟨hy.1,le_rfl⟩ hu]
  · simpa using hc.2

theorem values (δ : ℝ) (hy : 0 ≤ y) : p.f δ y ∈ Icc 0 (y^2) := by
  have hh := compare (u:=p.f δ) (m:=0) (M:=y) hy (by simp [f]) (by
    intro z hz
    have hc := compare (u:=p.slope δ) hz.1 (by simp [slope])
      (fun r _ => ⟨_,p.range (r/δ),p.curve δ r⟩)
    exact ⟨_,⟨by linarith [hc.1],by linarith [hc.2,hz.2]⟩,p.first δ z⟩)
  simpa only [zero_mul,← sq,mem_Icc] using hh
end Profile

#print axioms increasing
#print axioms compare
#print axioms Profile.slopes
#print axioms Profile.values
end SixBirdsBH.Closure.Smoothness.UnifiedFourD.Fermi
