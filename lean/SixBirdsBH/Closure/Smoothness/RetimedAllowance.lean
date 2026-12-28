import SixBirdsBH.Closure.Smoothness.RetimedChange

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

namespace Profile
variable {R : ℝ} (p : Profile R)

/-- For fixed R compactness gives the actual change of (1953),
including the terms from the derivative of C. No uniformity in
the later choice of scale or in the switch value is lost. -/
theorem allowance (hr : 0 < R) {c : ℝ} (hc : 0 < c)
    (margin : ∀ r ∈ Icc R (2*R), c ≤ p.original (r,0)) :
    ∃ D ∈ Ioc (0:ℝ) (1/4), ∀ r ∈ Icc R (2*R), ∀ t ∈ Icc (0:ℝ) 1,
      ∀ d ∈ Icc (0:ℝ) D, c/2 ≤ p.actual d (r,t) := by
  have he : p.original = p.actual 0 := by
    funext x
    rw [affine_law,zero_mul,add_zero]
  have hcp : IsCompact (slab R) := isCompact_Icc.prod isCompact_Icc
  have hbd := hcp.bddAbove_image ((p.cont hr 1).sub (p.cont hr 0)).abs
  obtain ⟨K,hK⟩ := hbd
  let L := 1+|K|
  let D := min (1/4:ℝ) (c/(2*L))
  have hl : 0 < L := by unfold L; positivity
  have hd : 0 < D := lt_min (by norm_num) (by positivity)
  have he' : D*(2*L) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨D,⟨hd,min_le_left _ _⟩,?_⟩
  intro r hx t ht d hh
  have ha : |p.actual 1 (r,t) - p.actual 0 (r,t)| ≤ K :=
    hK ⟨(r,t),⟨hx,ht⟩,rfl⟩
  rw [← he] at ha
  have hs : -L ≤ p.actual 1 (r,t) - p.original (r,t) := by
    unfold L
    linarith [(abs_le.mp ha).1,le_abs_self K]
  have h₀ : c ≤ p.original (r,t) := margin r hx
  rw [affine_law]
  linarith [mul_le_mul_of_nonneg_left hs hh.1,mul_le_mul_of_nonneg_right hh.2 hl.le]

theorem physical_jets (r : ℝ) (h : r ∈ Icc R (2*R)) (t d : ℝ) :
    let m₁ := fun x => mass (p.m x) (ζ R x) t d
    let m₂ := fun x => radial (p.m x) (p.n x) (ζ R x) (deriv (ζ R) x) t d
    HasDerivAt m₁ (m₂ r) r ∧ HasDerivAt m₂
      (twice (p.m r) (p.n r) (p.l r) (ζ R r) (deriv (ζ R) r) (deriv (deriv (ζ R)) r) t d) r := by
  have hw : ContDiff ℝ 1 (deriv (ζ R)) := (zsmooth R).deriv'
  exact jets (p.dm r h) (p.dn r h) ((zsmooth R).differentiable (by norm_num) r).hasDerivAt
    (hw.differentiable (by simp) r).hasDerivAt t d

end Profile

end Shield

#print axioms Shield.Profile.allowance
#print axioms Shield.Profile.physical_jets
end SixBirdsBH.Closure.Smoothness.NarrowStation
