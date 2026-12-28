import SixBirdsBH.Singularity.FormationGround
import SixBirdsBH.Singularity.FormationReturn

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Ground
variable {p : Plant} (g : Ground p)
def controls (ha : 0 < p.a) (h : 5*p.a ≤ g.floor) : Stock p := by
  have hw := g.core.large
  have hl : 0 ≤ 3*g.core.L := by linarith
  have H := (g.smooth.prices hl).2.2.2
  have h₀ : p.a*p.total/2 ≤ g.floor := by
    rw [g.total]
    unfold Core.Smoothing.total
    linarith only [mul_le_mul_of_nonneg_left H ha.le,h]
  have hs := le_min_iff.mp g.small
  refine ⟨2,3,by norm_num,g.low,g.lapse,g.high,?_,?_,?_,?_,?_,g.cut,g.beyond,?_,
    hs.1,?_,h₀.trans g.share⟩
  · rw [g.end_radius]; linarith
  · intro y hy
    rw [g.identity,g.total]
    obtain ⟨h₁,h₂,h₃,_⟩ := g.smooth.prices hy
    exact ⟨h₁,h₂,h₃⟩
  · intro y hy
    rw [g.identity,g.smooth.linear hy]
  · rw [g.end_radius,g.identity,g.total]
    exact fun _ h => g.smooth.constant h
  · rw [g.end_radius,g.total]
    exact g.smooth.reserve
  · intro r hr
    have hh := (le_div_iff₀ (show 0 < 4*g.D by linarith [g.widen])).mp
      (le_min_iff.mp hs.2).1
    linarith only [(g.diffuse _ hr).2.2,mul_le_mul_of_nonneg_right hh (pow_nonneg hr.1 3)]
  · intro r hr
    rcases (g.cut _ hr).1.eq_or_lt with hz | hz
    · rw [← hz,mul_zero]
      exact (g.diffuse _ hr).1
    · exact ((mul_le_mul_of_nonneg_right h₀ hz.le).trans
        (mul_le_of_le_one_right g.ep.le (g.cut _ hr).2)).trans (g.transfer r hr hz)
end Ground

theorem member {L l b total stock J floor : ℝ} (hb : 0 < b) (hs : 0 < stock)
    (hf : 0 < floor) :
    ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∀ (p : Plant) (g : Ground p) (_ : Blend p) (f : Family p) (_ : Pad p) (_ : Chart p),
      p.L = L → p.l = l → (p.b:ℝ) = b → p.total = total → p.stock = stock →
      (f.J:ℝ) = J → floor ≤ g.floor → p.a = ρ → p.Arrived c K := by
  obtain ⟨c,K,hc,ho,h⟩ := formation (L:=L) (l:=l) (total:=total)
    (J:=J) (show (2:ℝ) < 3 by norm_num) hb hs
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < floor/5 by positivity))]
    with ρ hρ ha he
  intro p g q f a j e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  have hv : 0 < p.a := e₈.symm ▸ (show 0 < ρ from ha)
  have hw : 5*p.a ≤ g.floor := by linarith [show ρ < floor/5 from he]
  exact hρ p (g.controls hv hw) q f (g.front q f) a j rfl rfl e₁ e₂ e₃ e₄ e₅ e₆ e₈
end Plant

#print axioms Plant.Ground.controls
#print axioms Plant.member
end SixBirdsBH.Singularity.Formation
