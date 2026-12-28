import SixBirdsBH.Singularity.FormationHeldRates
import SixBirdsBH.Singularity.FormationHeldChart

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)

def family (a : ℝ) (h : f.legal w μ) {U V : ℝ}
    (hu : Stable (fun r => μ*f.s.mass r) U) (hv : Stable two V) : Family (e.plant a) := by
  refine ⟨16,U,V,by norm_num,hu.1,hv.1,fun v _ => ⟨e.interval v,f.H.limits v⟩,
    fun _ ht _ hx _ hy => e.lipschitz h ht (e.tube hx) (e.tube hy),?_,?_⟩
  · intro x hx y hy
    exact hu.2 x (e.tube hx) y (e.tube hy)
  · intro x hx y hy
    exact hv.2 x (e.tube hx) y (e.tube hy)
end Held

namespace FrontData
variable (f : FrontData)

/-- The only remaining choices are genuine profiles. The
five records needed by member are all constructed. -/
theorem weak_member {w μ : ℝ} (hw : f.width w) (h : f.legal w μ) :
    ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ e : Held f μ, (e.plant a).Arrived c K := by
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  have hf := mul_pos h.1 (f.s.nonzero (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨c,K,hc,ho,hr⟩ := member (L:=3*f.s.L) (l:=low)
    (total:=(average f.s.L f.s.large).total) (J:=rate 16 U V 1)
    zero_lt_one (mul_pos h.1 f.s.stock_pos) hf
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with a ha hp
  intro e
  obtain ⟨j⟩ := e.chart (a:=a) hp
  exact ha (e.plant a) (e.ground a hw h) (blend rfl) (e.family a h hu hv)
    (e.pad a h) j rfl rfl rfl rfl rfl rfl le_rfl rfl

theorem member : ∀ᶠ μ in 𝓝[>] (0:ℝ),
    ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ e : Held f μ, (e.plant a).Arrived c K := by
  obtain ⟨w,hw⟩ := f.width_ok
  filter_upwards [f.weak hw] with μ h
  exact f.weak_member hw h

end FrontData

end Source
end Plant

#print axioms Plant.Source.Held.family
#print axioms Plant.Source.FrontData.weak_member
#print axioms Plant.Source.FrontData.member
end SixBirdsBH.Singularity.Formation
