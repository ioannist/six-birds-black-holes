import SixBirdsBH.Singularity.FormationSlow

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def travel (L l a K : ℝ) := 4*L/(l*K)+4*Real.sqrt a/l
def distIn (b L l a K : ℝ) := Real.sqrt a + b * travel L l a K/2
def velocityGap (b total a : ℝ) := b*total*Real.sqrt a/2
def error (b L l total J a K : ℝ) := (distIn b L l a K + 12*velocityGap b total a) * Real.exp (J*12)

namespace Setting
variable {p : Plant} {c K t r d : ℝ} (s : Setting p c K)
variable {u : ℝ → ℝ}
include s

theorem reach (h : p.Track (K*p.a) u) (htime : travel p.L p.l p.a K ≤ 12) :
    ∃ t ∈ Icc p.first p.mark, u t = Real.sqrt p.a ∧
       t - p.first ≤ travel p.L p.l p.a K := by
  have ha := s.ap
  have hl := s.low
  have hk := s.pos
  have hL : 0 < p.L := by linarith [s.past]
  have hi := Icc_subset_Icc_right (a:=p.first) p.clocks.2.1.le
  let V := p.l*(K*p.a)/4
  have hv : 0 < V := by unfold V; positivity
  have hb : p.first + p.L*p.a/V + (Real.sqrt p.a-p.L*p.a)/(p.l/4) ≤
      p.first + travel p.L p.l p.a K := by
    have h1 : p.L*p.a/V = 4*p.L/(p.l*K) := by unfold V; field_simp
    rw [h1,travel]
    have h2 := div_le_div_of_nonneg_right (sub_le_self (Real.sqrt p.a)
      (by positivity : 0 ≤ p.L*p.a)) (by positivity : 0 ≤ p.l/4)
    rw [show Real.sqrt p.a/(p.l/4)=4*Real.sqrt p.a/p.l by field_simp] at h2
    linarith
  have h₁ (t : ℝ) (ht : t ∈ Icc p.first p.mark) (hr : u t < p.L*p.a) :
      V ≤ deriv u t := by
    have hy := h.atTube (hi ht)
    have hC := s.inner_C s.right (hi ht) hy hr.le
    have hp := mul_le_mul (s.lapse _ (hi ht) _ hy).1 hC
      (by positivity) (hl.trans_le (s.lapse _ (hi ht) _ hy).1).le
    rw [h.ode (hi ht),G]
    unfold V
    linarith
  have h₂ (t : ℝ) (ht : t ∈ Icc p.first p.mark) (hr : u t ∈ Ico (p.L*p.a) (Real.sqrt p.a)) :
      p.l/4 ≤ deriv u t := by
    have hy := h.atTube (hi ht)
    have hC := s.middle_C s.right (hi ht) hy hr.1 (hr.2.le.trans s.split)
    have hp := mul_le_mul (s.lapse _ (hi ht) _ hy).1 hC
      (by norm_num) (hl.trans_le (s.lapse _ (hi ht) _ hy).1).le
    rw [h.ode (hi ht),G]
    linarith
  obtain ⟨t,ht,he,hu⟩ := forming_fast_trial_reaches_comparison hv
    (by positivity : 0 < p.l/4) ⟨by positivity,s.radius⟩ h.2.1 (h.2.2.1.mono hi)
    h.1 (by linarith [p.clocks.2.2.1]) h₁ h₂
  exact ⟨t,ht,he,by linarith⟩

end Setting
end Plant

#print axioms Plant.Setting.reach
end SixBirdsBH.Singularity.Formation
