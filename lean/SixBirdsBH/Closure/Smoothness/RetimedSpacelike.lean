import SixBirdsBH.Closure.Smoothness.RetimedResponse
import SixBirdsBH.Closure.Smoothness.RetimedRegulatedHistory
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open Filter
open scoped Topology

theorem interval {χ : ℝ → ℝ} {ν t δ : ℝ}
    (h : HasDerivAt χ ν t) (hn : ν ≠ 0) (hd : 0 < δ) :
    ∃ s, t-δ < s ∧ s < t ∧ χ t - χ s ≠ 0 := by
  have ha := (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  have he := ha.eventually (isOpen_ne.mem_nhds hn)
  have hl : ∀ᶠ s in 𝓝[<] t, t-δ < s :=
    (eventually_gt_nhds (show t-δ < t by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,ht,hb⟩ := (hl.and (eventually_mem_nhdsWithin.and he)).exists
  refine ⟨s,hs,ht,?_⟩
  intro hi
  apply hb
  simp [slope_def_field,sub_eq_zero.mp hi]

include skew in
theorem response {Y X z y : E} (hm : B X Y = 1) (hy : B Y y = 0)
    (hx : B z X = 0) (hc : B z y ≠ 0)
    {χ : ℝ → ℝ} {ν t δ : ℝ}
    (h : HasDerivAt χ ν t) (hn : ν ≠ 0) (hd : 0 < δ)
    {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (W : E → 𝒜) (hCCR : ∀ f g, W f * W g =
      Complex.exp (-Complex.I * ((B f g / 2 : ℝ) : ℂ)) • W (f + g))
    (h0 : W 0 = 1) (ω : 𝒜 →ₗ[ℂ] ℂ)
    (hreg : ∀ v : E, Tendsto (fun u : ℝ => ω (W (u • v))) (𝓝[>] 0) (𝓝 (1:ℂ))) :
    ∃ s b r : ℝ, t-δ < s ∧ s < t ∧ χ t - χ s ≠ 0 ∧ b ≠ 0 ∧ 0 < r ∧
      let g := r • (y - ((χ t - χ s)*B z y) • X)
      let f := b • Y
      ω (W f * W g * W (-f)) ≠ ω (W g) ∧
        ‖Complex.exp (-Complex.I * (B f g : ℂ)) - 1‖ = 2 := by
  obtain ⟨s,hs,ht,ha⟩ := interval h hn hd
  obtain ⟨b,r,hb,hr,hf,hω,hπ,hk⟩ := probes B hy hx hc ha
    (by rw [skew Y X,hm]) (fun v => ω (W v)) hreg
  refine ⟨s,b,r,hs,ht,ha,hb,hr,?_⟩
  have hneg (f : E) : B f (-f) = 0 := by rw [map_neg]; linarith [skew f f]
  have hw := (Retimed.retimed_partial_pulse_spacelike_weyl_response
    (fun p q => B p q) (fun u v => skew v u) hneg W hCCR h0 ω _ _ _ hf hω hk).2.2.2.1
  exact ⟨hw.1,hw.2.1.trans (by rw [hπ,Real.sin_pi_div_two,abs_one,mul_one])⟩

#print axioms interval
#print axioms response
end SixBirdsBH.Closure.Smoothness.NarrowStation
