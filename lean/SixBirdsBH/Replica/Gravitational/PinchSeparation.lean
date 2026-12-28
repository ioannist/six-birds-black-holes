import SixBirdsBH.Replica.Gravitational.PinchInsertion
import SixBirdsBH.Replica.Gravitational.FrozenThreshold
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
variable {l : ℝ} (h : 0 < l)

open Polynomial BohrBeyEquilibrium
variable {u v f g p y : ℝ[X]} {n m : ℕ}

theorem approx (g : SingleTest l) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], ‖g - probe l p‖ < ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap _ _ g ε he
  exact ⟨p,by rw [norm_sub_rev];exact hp⟩

include h in
theorem separate (g : SingleTest l)
    (hz : ∀ p : ℝ[X], (∫ x, g x * probe l p x ∂law l) = 0) : g = 0 := by
  haveI := bohr_raw_q_probability_measure_isProb h
  have hi (f : SingleTest l) : Integrable f (law l) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a := ∫ x, g x * g x ∂law l
  have ha : a ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    have hpos : 0 < ‖g‖ + 1 := by positivity
    obtain ⟨p,hp⟩ := approx g (div_pos he hpos)
    rw [zero_add]
    refine le_trans (b := ‖g‖ * ‖g - probe l p‖) ?_ ?_
    · unfold a
      rw [←sub_zero (∫ x, g x * g x ∂law l),←hz p,
        ←integral_sub (show Integrable (fun x => g x*g x) (law l) from hi (g*g))
          (show Integrable (fun x => g x*probe l p x) (law l) from hi (g*probe l p))]
      refine (le_abs_self _).trans ?_
      rw [←Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ‖g‖ * ‖g - probe l p‖)
        (.of_forall fun x => ?_)).trans (by simp)
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm _) ((g-probe l p).norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
    · nlinarith [(lt_div_iff₀ hpos).mp hp,norm_nonneg (g - probe l p)]
  let F (t : ℝ) := g (point h t)
  have hc : Continuous F := g.continuous.comp continuous_projIcc
  have hx : EqOn F (fun _ => 0) (Ioo (-bohrRawRadius l) (bohrRawRadius l)) := by
    intro x hxin
    by_contra hn
    have H := density_pos_test h (hc.mul hc) (fun _ => mul_self_nonneg _)
      (abs_lt.mpr hxin) (mul_self_pos.mpr hn)
    change 0 < ∫ t, (g*g) (point h t) ∂(qLaw h : Measure ℝ) at H
    rw [mass_identity] at H
    exact ha.not_gt H
  have hc' := hx.closure hc continuous_const
  rw [closure_Ioo (by linarith [SoftClock.radius_pos h] : -bohrRawRadius l ≠ bohrRawRadius l)] at hc'
  ext x
  simpa only [F,point,projIcc_val,ContinuousMap.zero_apply] using hc' x.2

#print axioms approx
#print axioms separate
end SixBirdsBH.Replica.Gravitational.Pinch
