import SixBirdsBH.Singularity.FormationProfile

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
structure Core where
  f : ℝ → ℝ
  L : ℝ
  large : 16 ≤ L
  front : ∀ x ∈ Icc (0:ℝ) 1, f x = 2*x^3-x^5
  center : ∀ x ∈ Icc (1:ℝ) 4, f x = x
  rear : ∀ x ∈ Icc 4 L, f x = 8-16/x
  jets : ∀ x ≥ L, ∃ d ∈ Icc (0:ℝ) (16/x^2), HasDerivAt f d x
  flat : ∀ x ≥ 2*L, HasDerivAt f 0 x

namespace Core
variable (a : Core) {x : ℝ}

theorem end_mass : a.f a.L = 8-16/a.L := a.rear _ ⟨by linarith [a.large],le_rfl⟩

theorem limits (h : a.L ≤ x) : a.f a.L ≤ a.f x ∧ a.f x ≤ 8-16/x := by
  let g (t : ℝ) := 8-16/t-a.f t
  have H (t : ℝ) (ht : t ∈ Icc a.L x) :
      ∃ d, 0 ≤ d ∧ HasDerivAt a.f d t ∧ HasDerivAt g (16/t^2-d) t ∧ d ≤ 16/t^2 := by
    obtain ⟨d,hd,he⟩ := a.jets _ ht.1
    have hp : 0 < t := by linarith [a.large,ht.1]
    refine ⟨d,hd.1,he,?_,hd.2⟩
    have hu := (((hasDerivAt_const t (16:ℝ)).div (hasDerivAt_id' t) hp.ne').const_sub 8).sub he
    exact hu.congr_deriv (by ring)
  have hc : MonotoneOn a.f (Icc a.L x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (H t ht).choose_spec.2.1.continuousAt.continuousWithinAt
    · exact fun t ht => (H t (interior_subset ht)).choose_spec.2.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hd,he,_⟩ := H t (interior_subset ht)
      rwa [he.deriv]
  have hg : MonotoneOn g (Icc a.L x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (H t ht).choose_spec.2.2.1.continuousAt.continuousWithinAt
    · exact fun t ht => (H t (interior_subset ht)).choose_spec.2.2.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,_,_,hd,he⟩ := H t (interior_subset ht)
      rw [hd.deriv]
      exact sub_nonneg.mpr he
  have hh := hg (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold g at hh
  rw [a.end_mass] at hh
  exact ⟨hc (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h,by linarith⟩

theorem constant (h : 2*a.L ≤ x) : a.f x = a.f (2*a.L) := by
  have hh (t : ℝ) (ht : t ∈ Icc (2*a.L) x) := a.flat _ ht.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=a.f) (f':=fun _ => 0) (a:=2*a.L) (b:=x)
    (by rwa [uIcc_of_le h]) (intervalIntegrable_const)
  simpa [sub_eq_zero] using he.symm

theorem bounds (hx : 0 ≤ x) :
    0 ≤ a.f x ∧ a.f x ≤ x ∧ a.f x ≤ a.f (2*a.L) ∧ a.f x ≤ 8 := by
  have hL : 0 < a.L := by linarith [a.large]
  have hr : 4 ≤ a.f a.L := by
    rw [a.end_mass]
    have h : 16/a.L ≤ 4 := (div_le_iff₀ hL).mpr (by linarith [a.large])
    linarith
  have hi := (a.limits (x:=2*a.L) (by linarith)).1
  rcases le_total x 1 with h|h
  · rw [a.front _ ⟨hx,h⟩]
    have h₀ : 0 ≤ 2*x^3-x^5 := by
      have hh := mul_nonneg (pow_nonneg hx 3) (show 0 ≤ 2-x^2 by nlinarith)
      linarith
    have h₁ : 2*x^3-x^5 ≤ x := by linarith [mul_nonneg hx (sq_nonneg (1-x^2))]
    exact ⟨h₀,h₁,by linarith,by linarith⟩
  rcases le_total x 4 with h₄|h₄
  · rw [a.center _ ⟨h,h₄⟩]
    exact ⟨hx,le_rfl,by linarith,by linarith⟩
  have hp : 0 < x := by linarith
  have ht := div_le_div_of_nonneg_left (show 0 ≤ (16:ℝ) by norm_num)
    (show (0:ℝ)<4 by norm_num) h₄
  have hw : 8-16/x ≤ x := by
    field_simp
    linarith [sq_nonneg (x-4)]
  rcases le_total x a.L with hl|hl
  · rw [a.rear _ ⟨h₄,hl⟩]
    have hu := div_le_div_of_nonneg_left (show 0 ≤ (16:ℝ) by norm_num) hp hl
    exact ⟨by linarith,hw,by linarith [a.end_mass],by linarith [show 0 < 16/x by positivity]⟩
  obtain ⟨h₀,h₁⟩ := a.limits hl
  refine ⟨by linarith,h₁.trans hw,?_,by linarith [show 0 < 16/x by positivity]⟩
  rcases le_total x (2*a.L) with hh|hh
  · have hm : MonotoneOn a.f (Ici a.L) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun t ht => (a.jets t ht).choose_spec.2.continuousAt.continuousWithinAt
      · exact fun t ht => (a.jets t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨d,hd,he⟩ := a.jets t (interior_subset ht)
        rw [he.deriv]
        exact hd.1
    exact hm hl (by show a.L ≤ 2*a.L; linarith) hh
  · exact (a.constant hh).le

end Core
end Plant

#print axioms Plant.Core.end_mass
#print axioms Plant.Core.limits
#print axioms Plant.Core.constant
#print axioms Plant.Core.bounds
end SixBirdsBH.Singularity.Formation
