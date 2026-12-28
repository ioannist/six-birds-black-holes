import SixBirdsBH.Singularity.FormationCenteredPulse

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def Good (f : FrontData) (c : ℝ) := 0 < c ∧ c ≤ 1 ∧ 8*c ≤ f.s.tailLoss

theorem available (f : FrontData) : ∀ᶠ c in 𝓝[>] (0:ℝ), Good f c := by
  have hh := f.s.beyond
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < f.s.tailLoss/8 by positivity))]
    with c h₀ h₁ h₂
  exact ⟨h₀,h₁.le,by linarith⟩

theorem size {f : FrontData} {μ w c ζ : ℝ} (hc : Good f c) (h : f.legal w μ)
    (hz : ζ ∈ Ioc (0:ℝ) 1) : Width (c*(ζ*μ)) :=
  ⟨mul_pos hc.1 (mul_pos hz.1 h.1),
    (mul_le_of_le_one_left (mul_pos hz.1 h.1).le hc.2.1).trans
      ((mul_le_of_le_one_left h.1.le hz.2).trans h.2.1)⟩

namespace Held
variable {f : FrontData} {μ w a t r d : ℝ} (e : Held f μ)
def base (r : ℝ) := 2*(e.y (f.S+8)-e.ζ*μ*f.s.due r)
theorem init (r : ℝ) : Real.exp (e.base r) = (e.B (f.S+8,r))^2 := by
  rw [base,two_mul,Real.exp_add,sq]; rfl

theorem charge (hh : f.legal w μ) (hr : r ∈ window) :
    e.base r ∈ Icc (-2*f.reserve*(e.ζ*μ)) (-f.s.tailLoss*(e.ζ*μ)) := by
  have ht := abs_le.mp (e.distant (f.S+8) ⟨by linarith,by linarith⟩)
  have he := f.s.charge (x:=r) ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hp := mul_pos e.small.1 hh.1
  unfold base FrontData.reserve
  exact ⟨by linarith only [ht.1,mul_le_mul_of_nonneg_left he.2 hp.le],
    by linarith only [ht.2,mul_le_mul_of_nonneg_left he.1 hp.le]⟩
end Held

end Source
end Plant

#print axioms Plant.Source.available
#print axioms Plant.Source.size
#print axioms Plant.Source.Held.init
#print axioms Plant.Source.Held.charge
end SixBirdsBH.Singularity.Formation
