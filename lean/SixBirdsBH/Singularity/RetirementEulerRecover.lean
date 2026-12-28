import SixBirdsBH.Singularity.RetirementJetSecond

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

variable {k a b c d : ℝ} {f g : ℝ → ℝ}

/-- Remove a known radial power on a whole tail. This recovers both
    derivative and continuity at the actual evaluation argument. -/
theorem remove_weight {n : ℝ} (h : CJet k f a b)
    (he : ∀ᶠ r in atTop, f r = r^n*g r)
    (hu : Tendsto (fun r : ℝ => r^k*f r) atTop (𝓝 c)) :
    (∀ᶠ r in atTop, DifferentiableAt ℝ g r ∧ ContinuousAt (deriv g) r) ∧
    Tendsto (fun r : ℝ => r^(1+k+n)*deriv g r) atTop (𝓝 (b-n*c)) := by
  let d := fun r : ℝ => deriv f r*r^(-n) + f r*(-n*r^(-n-1))
  have eq : (fun r : ℝ => f r*r^(-n)) =ᶠ[atTop] g := by
    filter_upwards [he,eventually_gt_atTop (0:ℝ)] with x hy hx
    rw [hy,Real.rpow_neg hx.le,mul_comm (x^n),mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hx _).ne',mul_one]
  have hd : ∀ᶠ r in atTop, HasDerivAt g (d r) r := by
    filter_upwards [on_tail eq,h.smooth,eventually_gt_atTop (0:ℝ)] with r hg hf hr
    exact (hf.hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (p:=-n) (Or.inl hr.ne'))).congr_of_eventuallyEq
        (EventuallyEq.symm hg)
  have hc : ∀ᶠ r in atTop, ContinuousAt (deriv g) r := by
    refine keep_cont (f:=d) (hd.mono fun _ hr => hr.deriv.symm) ?_
    filter_upwards [h.cont,h.smooth,eventually_gt_atTop (0:ℝ)] with r h₁ h₂ hr
    exact (h₁.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))).add
      (h₂.continuousAt.mul (continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inl hr.ne'))))
  refine ⟨hd.and hc |>.mono (fun _ q => ⟨q.1.differentiableAt,q.2⟩),
    (h.rate.sub (hu.const_mul n)).congr' ?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with r hh hr
  have ha : r^(1+k+n)*r^(-n) = r^(1+k) := by
    rw [← Real.rpow_add hr,add_neg_cancel_right]
  have hb : r^(1+k+n)*r^(-n-1) = r^k := by
    rw [← Real.rpow_add hr,show 1+k+n+(-n-1)=k by ring]
  simp only [Pi.sub_apply,hh.deriv,d]
  linear_combination -deriv f r * ha + n*f r * hb

#print axioms remove_weight
end SixBirdsBH.Singularity.Retirement
