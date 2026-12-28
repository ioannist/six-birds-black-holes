import SixBirdsBH.Closure.Smoothness.RetimedCollar

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

variable {D : ℝ} (p : Clock)

theorem loss_bound (h : p.Fits) (u : ℝ) :
    0 < 1-p.lam u ∧ 1-p.lam u ≤ p.bill := by
  have hh : p.early ≤ p.u₂ := (p.ordered h).1.trans
    ((p.ordered h).2.1.le.trans (p.ordered h).2.2.le)
  have he : 1-p.star ≤ p.bill := by
    have hc := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hh
      (p.price_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c:=64*p.c)) (fun x _ => (p.price_range x).2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hc
    unfold Clock.star Clock.lam Clock.bill
    linarith
  constructor
  · rcases le_total u p.early with hu|hu
    · rw [p.exact_past h hu,sub_sub_cancel]
      have h' : u < 0 := by unfold Clock.early at hu; linarith [p.start]
      exact div_pos p.loss (by linarith)
    have h' := p.monotone hu
    rw [p.exact_past h le_rfl] at h'
    have h₀ : p.early < 0 := by unfold Clock.early; linarith [p.start]
    linarith [div_pos p.loss (neg_pos.mpr h₀)]
  · rcases le_total u p.u₂ with hu|hu
    · exact le_trans (sub_le_sub_left (p.monotone hu) _) he
    rwa [p.law hu]

/-- At fixed early scale and fixed latest guard all sufficiently small
positive amplitudes work, whatever further upper bounds are imposed. -/
theorem pick {U rel L σ : ℝ} (hu : 0 < U) (hl : 0 < L) (hs : 0 < σ)
    (hu' : -8*rel ≤ U) (ht : rel+3 ≤ U) (hd : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ h : 0 < ε,
      let w : Clock := ⟨rel,ε,U,L,σ,h,hu,hl,hs⟩
      w.Fits ∧ (∀ u, 1-w.lam u ∈ Ioc (0:ℝ) D) ∧
        ∀ u ≤ w.u₁, 0 < w.price u ∧ HasDerivAt (fun x => 1-w.lam x) (w.price u) u := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < U/336 by positivity)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < U*D/84 by positivity)).filter_mono nhdsWithin_le_nhds]
    with ε he h₁ h₂
  let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
  have hf := w.fits hu' ht (show 336*ε < U by linarith)
  have ha := w.choose hd ht ((div_lt_iff₀ hd).mpr (show 84*ε < U*D by linarith))
  refine ⟨he,hf,fun u => ⟨(loss_bound w hf u).1,(loss_bound w hf u).2.trans ha.le⟩,?_⟩
  intro u h
  exact ⟨by rw [w.live h]; exact w.g_pos _,by simpa using (w.lam_rate u).const_sub 1⟩

end Shield

#print axioms Shield.loss_bound
#print axioms Shield.pick
end SixBirdsBH.Closure.Smoothness.NarrowStation
