import SixBirdsBH.Singularity.RetirementBlend

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Clock
variable (p : Clock)
open Real
variable {u : ℝ}

def bill := 4*p.ε/p.U + 64*p.c*(p.u₂-p.early)
def Fits := -p.U/8 ≤ p.rel ∧ p.bill < 1/4

theorem ordered (h : p.Fits) : p.early ≤ p.u₀ ∧ p.u₀ < p.u₁ ∧ p.u₁ < p.u₂ := by
  unfold early u₀ u₁ u₂
  exact ⟨by linarith [p.start,h.1],by linarith,by linarith⟩

theorem law (hu : p.u₂ ≤ u) : p.lam u = p.star := by
  have hc := p.price_cont
  have he : EqOn p.price (fun _ => 0) (uIcc p.u₂ u) := by
    rw [uIcc_of_le hu]
    exact fun _ hx => p.taper hx.1
  unfold star lam
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable p.early p.u₂) (hc.intervalIntegrable p.u₂ u),
    intervalIntegral.integral_congr he]
  simp
theorem limit : Tendsto p.lam atTop (𝓝 p.star) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop p.u₂).mono fun _ h => (p.law h).symm)

theorem monotone : Antitone p.lam :=
  antitone_of_deriv_nonpos
    (fun u => (p.lam_rate u).differentiableAt)
    (fun u => by rw [(p.lam_rate u).deriv]; exact neg_nonpos.mpr (p.price_range _).1)

theorem reserve (h : p.Fits) : 3/4 < p.star := by
  obtain ⟨h₀,h₁,h₂⟩ := p.ordered h
  have ht := intervalIntegral.integral_mono_on (μ:=volume) (h₀.trans (h₁.trans h₂).le)
    (p.price_cont.intervalIntegrable _ _)
    (intervalIntegrable_const (c:=64*p.c)) (fun x _ => (p.price_range x).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  have hb := h.2
  unfold bill at hb
  unfold star lam
  linarith

theorem safe (h : p.Fits) (u : ℝ) : 3/4 < p.lam u := by
  rcases le_total u p.u₂ with h₁|h₁
  · exact (p.reserve h).trans_le (p.monotone h₁)
  rw [p.law h₁]
  exact p.reserve h

theorem level (h : p.Fits) (hu : p.u₀ ≤ u) : p.lam u ≤ 1 := by
  have hh := intervalIntegral.integral_nonneg_of_forall (μ:=volume)
    ((p.ordered h).1.trans hu) (fun x => (p.price_range x).1)
  exact sub_le_self _ (add_nonneg (div_nonneg (by linarith [p.loss]) p.start.le) hh)
theorem no_gap (u : ℝ) : -p.price u < 0 ∨ (p.q u < 1 ∧ p.dq u < 0) := by
  rcases le_or_gt u p.u₁ with h|h
  · left
    rw [p.live h]
    exact neg_lt_zero.mpr (p.g_pos _)
  exact Or.inr ⟨p.active h,p.decreases h⟩

end Clock

#print axioms Clock.ordered
#print axioms Clock.law
#print axioms Clock.limit
#print axioms Clock.monotone
#print axioms Clock.reserve
#print axioms Clock.safe
#print axioms Clock.level
#print axioms Clock.no_gap
end SixBirdsBH.Singularity.Retirement
