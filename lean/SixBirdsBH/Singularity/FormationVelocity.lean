import SixBirdsBH.Singularity.FormationPass
import SixBirdsBH.Singularity.FormationFront

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Setting
variable {p : Plant} {c K t r d : ℝ} (s : Setting p c K)
include s
variable {v u : ℝ → ℝ}

theorem changed (hd : d ∈ p.trials c K) (ht : t ∈ p.calendar) (hr : r ∈ p.tube)
    (hy : Real.sqrt p.a ≤ r) :
    dist (p.G d t r) (p.G 1 t r) ≤ velocityGap p.b p.total p.a := by
  have ha := s.ap
  have hp := Real.sqrt_pos.mpr ha
  have hv := hp.trans_le hy
  have hc : p.core d r = p.removed d := by
    rw [core,s.constant _ ((le_div_iff₀ ha).mpr (s.radius.trans hy)),removed]
  obtain ⟨hl,hh⟩ := s.lapse t ht r hr
  have hx := (s.low.trans_le hl).le
  obtain ⟨hy₁,hy₂⟩ := s.mixBound _ ht _ hr
  have hn := s.core_bound hd hr.1
  rw [hc] at hn
  have h₀ := mul_nonneg hn.1 hy₁
  have h₁ := mul_le_of_le_one_right hn.1 hy₂
  rw [Real.dist_eq,p.speed_change,hc,abs_div,abs_mul,abs_neg,abs_of_nonneg hx,
    abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_pos hv,velocityGap,div_le_iff₀ hv]
  calc
    _ ≤ (p.b:ℝ)*(p.a*p.total/2) := mul_le_mul hh (by linarith only [hn.2.2,h₀])
      (sub_nonneg.mpr h₁) p.b.coe_nonneg
    _ = (p.b:ℝ)*p.total*Real.sqrt p.a/2*Real.sqrt p.a := by
      rw [show (p.b:ℝ)*p.total*Real.sqrt p.a/2*Real.sqrt p.a =
        p.b*p.total*(Real.sqrt p.a)^2/2 by ring,Real.sq_sqrt ha.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy
      (div_nonneg (mul_nonneg (mul_nonneg p.b.coe_nonneg s.total) hp.le) (by norm_num))

theorem entrance (h : p.Track 1 v) (ht : t ∈ p.calendar) (he : u t = Real.sqrt p.a)
    (hx : t-p.first ≤ travel p.L p.l p.a K) :
    dist (u t) (v t) ≤ distIn p.b p.L p.l p.a K := by
  have H := (convex_Icc p.first p.last).image_sub_le_mul_sub_of_deriv_le
    h.2.1.continuous.continuousOn h.2.1.differentiableOn
    (C:=(p.b:ℝ)/2) (fun z hz => by
      have hz' : z ∈ p.calendar := interior_subset hz
      rw [h.ode hz']
      exact (s.range_G (Or.inr rfl) hz' (h.atTube hz')).2)
    _ (left_mem_Icc.mpr (ht.1.trans ht.2)) _ ht ht.1
  rw [h.1,sub_zero] at H
  have hv := H.trans (mul_le_mul_of_nonneg_left hx (half_pos (s.low.trans_le ((s.lapse _ ht _ (h.atTube ht)).1.trans
    (s.lapse _ ht _ (h.atTube ht)).2))).le)
  rw [Real.dist_eq,he,distIn]
  have hw := (h.atTube ht).1
  exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg p.a],by linarith⟩

end Setting
end Plant

#print axioms Plant.Setting.changed
#print axioms Plant.Setting.entrance
end SixBirdsBH.Singularity.Formation
