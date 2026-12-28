import SixBirdsBH.Singularity.FormationZones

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

theorem left : c*p.a ∈ p.trials c K := Or.inl (left_mem_Icc.mpr s.ordered.le)
theorem right : K*p.a ∈ p.trials c K := Or.inl (right_mem_Icc.mpr s.ordered.le)

theorem delay (ht : t ∈ p.calendar) (hr : r ∈ p.tube)
    (hx : r ∈ Icc (s.d₁*p.a) (s.d₂*p.a)) :
    p.G (c*p.a) t r ≤ p.b*(c*p.a)/2 := by
  have ha := s.ap
  have h1 : 0 < s.d₁ := by linarith [s.width.1]
  have hp := (mul_pos h1 ha).trans_le hx.1
  have hP := s.exactBand (r/p.a) ⟨(le_div_iff₀ ha).mpr hx.1,(div_le_iff₀ ha).mpr hx.2⟩
  have hcore : 2*p.core (c*p.a) r = (1-c*p.a)*r := by
    rw [core,hP]; field_simp
  have hC : p.C (c*p.a) (t,r) ≤ c*p.a := by
    apply sub_le_comm.mp
    apply (le_div_iff₀ hp).mpr
    change (1-c*p.a)*r ≤ 2*p.M (c*p.a) t r
    unfold M
    linarith only [hcore,s.other _ s.left _ ht _ hr]
  exact div_le_div_of_nonneg_right (mul_le_mul (s.lapse _ ht _ hr).2 hC
    (s.positive_C s.left ht hr).1.le p.b.coe_nonneg) (by norm_num)

theorem early (h : p.Track (c*p.a) u) : u p.mark < 1 := by
  have ha := s.ap
  have hc := s.cp
  have hi := Icc_subset_Icc_right (a:=p.first) p.clocks.2.1.le
  refine lt_trans (forming_slow_trial_before_annulus_exit
    (inner:=s.d₁*p.a) (speed:=p.b*(c*p.a)/2)
    p.clocks.1.le (by positivity) h.2.1.continuous.continuousOn
    h.2.1 (h.2.2.1.mono hi) ?_ ?_ ?_) s.close
  · rw [h.1]
    exact mul_nonneg (by linarith [s.width.1]) ha.le
  · rw [p.clocks.2.2.1]
    linarith only [mul_lt_mul_of_pos_right s.slow ha]
  · intro t ht hr
    rw [h.ode (hi ht)]
    exact s.delay (hi ht) (h.atTube (hi ht)) hr

end Setting
end Plant

#print axioms Plant.Setting.left
#print axioms Plant.Setting.right
#print axioms Plant.Setting.delay
#print axioms Plant.Setting.early
end SixBirdsBH.Singularity.Formation
