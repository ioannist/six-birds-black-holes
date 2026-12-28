import SixBirdsBH.Closure.Smoothness.RetimedHandover

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

open SixBirdsBH.Singularity MeasureTheory
open Wide
variable {p : Frozen} {b a r : ℝ} (tube : Tube p b)
include tube

theorem paid (ha : 0 ≤ a) (hak : a < p.k) (r : ℝ) :
    IntegrableOn p.density (Ioc b r) ∧
    IntegrableOn (fun x => W b a x * p.density x) (Ioc b r) := by
  have hw := fractional_retirement_weighted_stock tube.pos ha hak Readout.cut_cont
    (fun x => (cut_range x).2) p.measurable tube.tail
  have hi := fractional_retirement_weighted_stock tube.pos (le_rfl : (0:ℝ) ≤ 0) p.small.1
    Readout.cut_cont (fun x => (cut_range x).2) p.measurable tube.tail
  simp only [retirementRadialWeight,zero_mul,Real.exp_zero,one_mul] at hi
  exact ⟨hi.mono_set Ioc_subset_Ioi_self,hw.mono_set Ioc_subset_Ioi_self⟩

theorem tail (w : Clock) (hw : w.Fits) (ha : 0 ≤ a) (hak : a < p.k) (r u : ℝ) :
    ∃ J : ℝ, HasDerivAt (fun v => Readout.enclosed p b a w v r) (-J) u ∧
      p.mass b*minimum w u ≤ J := by
  let μ : Measure ℝ := volume.restrict (Ioc b r)
  let A := W b a
  let T := run A p.density μ (w.q u)
  let T' := vary A p.density μ (w.q u)
  obtain ⟨K,hK⟩ := max_slope
  obtain ⟨hi,hj⟩ := paid tube ha hak r
  have h := (differentiate hK (W_pos b a) (W_cont tube.pos a).measurable p.measurable
    hi hj (w.q_pos u)).1
  have ht : 0 ≤ T := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=r))] with x hx
    exact mul_nonneg (limits (mul_pos (w.q_pos u) (W_pos _ _ x)).le).1
      (tube.rate _ hx.1.le).1.le
  have ht' : 0 ≤ T' := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=r))] with x hx
    exact mul_nonneg (mul_nonneg (slope (mul_pos (w.q_pos u) (W_pos _ _ x))) (W_pos _ _ x).le)
      (tube.rate _ hx.1.le).1.le
  have h₁ := (sat_deriv (w.q u)).comp u (w.q_rate u)
  have he := (w.lam_rate u).mul ((h₁.mul_const (p.mass b)).add (h.comp u (w.q_rate u)))
  refine ⟨p.mass b*minimum w u + (w.price u*T+w.lam u*(-w.dq u)*T'),?_,?_⟩
  · apply he.congr_deriv
    change -w.price u * (sat (w.q u)*p.mass b + T) +
      w.lam u * (deriv sat (w.q u)*w.dq u*p.mass b+T'*w.dq u) = _
    unfold minimum
    ring
  · exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (w.price_range _).1 ht)
      (mul_nonneg (mul_nonneg (by linarith [w.safe hw u] : 0 ≤ w.lam u)
        (neg_nonneg.mpr (w.falling u))) ht'))

end Shield

#print axioms Shield.paid
#print axioms Shield.tail
end SixBirdsBH.Closure.Smoothness.NarrowStation
