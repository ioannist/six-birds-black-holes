import SixBirdsBH.Singularity.RetirementSelection
import SixBirdsBH.Singularity.RetirementSaturation

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

variable {α R r : ℝ} {x V : ℝ → ℝ}

/-- The inverse chart V is evaluated at the real advanced coordinate.
Use one uniform margin four, so taking the infimum still gives > 3. -/
theorem radius (ha : 0 < α) (hb : α < 1)
    (hx : Tendsto (fun r => x r / r) atTop (𝓝 1))
    (hv : Tendsto (fun s => V s - s) atTop (𝓝 0)) (u v w L : ℝ) :
    ∀ᶠ R : ℝ in atTop, L < R ∧ 0 < R ∧ v+1 < w+2*R^α ∧
      ∀ r ≥ R, 4 ≤ (V (u+2*x r) - w)/r^α := by
  have ht := hx.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hd := hv.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))
  obtain ⟨K,hK⟩ := eventually_atTop.1 hd
  have hl := (tendsto_rpow_atTop ha).eventually (eventually_gt_atTop (v-w+1))
  have h₀ := (tendsto_rpow_neg_atTop (show 0 < 1-α by linarith)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨H,hH⟩ := eventually_atTop.1 (ht.and h₀)
  filter_upwards [eventually_gt_atTop L,eventually_gt_atTop 0,hl,
    eventually_ge_atTop H,eventually_ge_atTop (K-u),eventually_ge_atTop (2*(w+1-u))]
    with R hL hR h h₁ h₂ h₃
  have hm := Real.rpow_pos_of_pos hR α
  refine ⟨hL,hR,by linarith,?_⟩
  intro r hr
  have hr' := hR.trans_le hr
  obtain ⟨hp,hq⟩ := hH r (h₁.trans hr)
  change 1/2 < x r / r at hp
  have he := (lt_div_iff₀ hr').mp hp
  have hk := hK (u+2*x r) (by linarith)
  change -1 < V (u+2*x r) - (u+2*x r) at hk
  change r ^ (-(1-α)) < 1/8 at hq
  rw [neg_sub,Real.rpow_sub_one hr'.ne'] at hq
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr' α)).mpr
    (by linarith [(div_lt_iff₀ hr').mp hq])

end Shield

#print axioms Shield.radius
end SixBirdsBH.Closure.Smoothness.NarrowStation
