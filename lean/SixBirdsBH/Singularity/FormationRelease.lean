import SixBirdsBH.Singularity.FormationActualMember

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
variable {p : Plant} {d t r : ℝ}

/-- The whole compact forming collar has a positive auxiliary speed,
even when the held pulse is still changing. -/
theorem collar (s : Stock p) (b : Blend p) (f : Family p) (g : Front p)
    (ha : 0 < p.a) (hd : d ∈ Icc (0:ℝ) 1) (ht : t ∈ p.calendar) (hr : r ∈ window) :
    1/50 < p.C d (t,r) ∧ 0 < p.G d t r := by
  have hx := s.window_in hr
  have hp : 0 < r := by linarith [hr.1]
  have hc : p.core d r ≤ p.removed d :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.profile _ (div_nonneg hp.le ha.le)).2.2
        (mul_nonneg (sub_nonneg.mpr hd.2) ha.le)) (by norm_num)
  have he : 1/50 < p.C d (t,r) := by
    apply lt_sub_comm.mpr
    apply (div_lt_iff₀ hp).mpr
    change 2*p.M d t r < (1-1/50)*r
    unfold M
    linarith only [hc,(s.paid ha hd hx).2.1,s.tiny,hr.1,
      (s.charges b f g ha hd ht hx).2.2.2,(b.limits hp.le).2.2.1]
  exact ⟨he,half_pos (mul_pos (s.low.trans_le (s.lapse _ ht _ hx).1) (by linarith))⟩

/-- On every open interval after the actual switch-off, the physical
area radius agrees with the auxiliary one. -/
theorem release {F : ℝ → ℝ} (h : ∀ᶠ v in 𝓝 t, F v = 1)
    (hr : r ∈ window) (hp : 0 < p.G d t r) :
    jordanIngoingAreaRate F t r < 0 ∧
    0 < jordanOutgoingAreaRate F t r (p.B (t,r)) (p.C d (t,r)) := by
  have hu := h.self_of_nhds
  have ht : 0 < F t := hu.symm ▸ zero_lt_one
  have h₀ : 0 < r := by linarith [hr.1]
  have hd : HasDerivAt F 0 t := (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h
  refine ⟨(jordan_ingoing_plateau_rate (r:=r) ht).2,?_⟩
  rw [jordan_outgoing_plateau_rate h₀ ht hd,zero_div,sub_zero]
  have hb : 0 < p.B (t,r)*p.C d (t,r) := by unfold G at hp; linarith
  exact mul_pos (half_pos (div_pos h₀ (Real.sqrt_pos.mpr ht))) (div_pos hb h₀)

end Source
end Plant

#print axioms Plant.Source.collar
#print axioms Plant.Source.release
end SixBirdsBH.Singularity.Formation
