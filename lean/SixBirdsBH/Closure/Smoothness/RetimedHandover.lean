import SixBirdsBH.Singularity.RetirementDifferentiate
import SixBirdsBH.Closure.Smoothness.RetimedSmallLoss

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

theorem slope {x : ℝ} (h : 0 < x) : 0 ≤ deriv sat x := by
  rcases lt_or_ge x 1 with h'|h'
  · exact (strict ⟨h,h'⟩).le
  have he : HasDerivWithinAt sat 0 (Ici x) x :=
    (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt.congr
      (fun _ hw => right (h'.trans hw)) (right h')
  have hf := (sat_deriv x).hasDerivWithinAt (s:=Ici x)
  rw [← hf.derivWithin (uniqueDiffWithinAt_Ici _), he.derivWithin (uniqueDiffWithinAt_Ici _)]

variable (p : Clock)

def minimum (u : ℝ) :=
  p.price u * sat (p.q u) + p.lam u * (-p.dq u) * deriv sat (p.q u)

theorem minimum_pos (hf : p.Fits) (u : ℝ) : 0 < minimum p u := by
  have hp := p.q_pos u
  have hh : 0 < sat (p.q u) := by
    refine lt_of_lt_of_le hp ?_
    unfold sat
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (p.q_le _))
      (Real.smoothTransition.nonneg _))
  have hl : 0 < p.lam u := by linarith [p.safe hf u]
  rcases p.no_gap u with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith : 0 < p.price u) hh)
      (mul_nonneg (mul_nonneg hl.le (neg_nonneg.mpr (p.falling _))) (slope hp))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (p.price_range _).1 hh.le)
    (mul_pos (mul_pos hl (neg_pos.mpr h.2)) (strict ⟨hp,h.1⟩))

theorem minimum_cont : Continuous (minimum p) := by
  have hc : Continuous p.q := continuous_iff_continuousAt.mpr fun x =>
    (p.q_rate x).continuousAt
  have hl : Continuous p.lam := continuous_iff_continuousAt.mpr fun x =>
    (p.lam_rate x).continuousAt
  have hs : Continuous p.s := (continuous_id'.sub continuous_const).div_const _
  have hb : Continuous p.base := continuous_iff_continuousAt.mpr fun x =>
    (p.base_rate x).continuousAt
  have hd : Continuous p.dq :=
    (((continuous_const.mul (smoothTransition.continuous.comp hs)).mul hc).div
      (continuous_const.mul hb) (fun u => (mul_pos p.scale (p.pos u)).ne')).neg
  exact (p.price_cont.mul (Readout.sat_cont.comp hc)).add
    ((hl.mul hd.neg).mul (sat_jet.comp hc))

theorem no_zero (hf : p.Fits) {a b : ℝ} (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Icc a b, c ≤ minimum p u := by
  obtain ⟨u,_,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (minimum_cont p).continuousOn
  exact ⟨_,minimum_pos p hf u,fun _ hu => h hu⟩

end Shield

#print axioms Shield.slope
#print axioms Shield.minimum_pos
#print axioms Shield.minimum_cont
#print axioms Shield.no_zero
end SixBirdsBH.Closure.Smoothness.NarrowStation
