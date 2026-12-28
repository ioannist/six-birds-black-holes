import SixBirdsBH.Singularity.RetirementMetric

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

def budget (p : Frozen) (b a K : ℝ) := lCost p b a K+4*mCost p b a K

include hs in
theorem budget_nn (p : Frozen) (b a : ℝ) : 0 ≤ budget p b a K := by
  obtain ⟨hl,hm⟩ := cost_nn hs p b a
  exact add_nonneg hl (mul_nonneg (by norm_num) hm)

include h hw hp ha hk hs
theorem euler_cost (hr : 0 ≤ r) (u : ℝ) :
    |deriv (logN p b a w r) u| + |deriv (logC p b a w r) u|/2 ≤
      budget p b a K*(-(w.dq u + -w.price u)) := by
  obtain ⟨hl,hlb⟩ := h.lapse_rate hp ha hk hs w hr u
  obtain ⟨hc,hcb⟩ := h.logC_rate hw ha hk hs hr u
  have he := hl.hasDerivAt.add (hc.hasDerivAt.div_const 2)
  erw [h.logN_split hw a hr,he.deriv]
  have ht := abs_add_le (deriv (logB p b a w r) u) (deriv (logC p b a w r) u/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (show -w.dq u ≤ -(w.dq u + -w.price u)
    by linarith [(w.price_range u).1]) (budget_nn hs p b a))
  unfold budget
  linarith only [ht,hlb,hcb]

/-- The only track inputs are the causal tangent and the two
physical equations of (2255), in the regular chart at the axis. -/
theorem energy {s t : ℝ} (hst : s ≤ t)
    {U R e z E : ℝ → ℝ}
    (hr : ∀ x ∈ Icc s t, 0 ≤ R x)
    (he : ∀ x ∈ Icc s t, 0 < e x)
    (hz : ∀ x ∈ Icc s t, z x ∈ Icc (-1:ℝ) 1)
    (hen : ∀ x ∈ Icc s t, E x = N p b a w (R x) (U x)*e x)
    (heul : ∀ x ∈ Icc s t, HasDerivAt E
      ((e x)^2*((1-switch b (R x)*z x)*deriv (logN p b a w (R x)) (U x) +
        (1/2)*z x*(z x-switch b (R x))*deriv (logC p b a w (R x)) (U x))) x)
    (hclock : ∀ x ∈ Icc s t, HasDerivAt U
      (e x*(1-switch b (R x)*z x)/N p b a w (R x) (U x)) x) :
    U s ≤ U t ∧ E t ≤ E s * exp (budget p b a K*(w.q (U s)+w.lam (U s))) := by
  have main := late_geodesic_all_visits_energy_bound
    (N:=fun x => N p b a w (R x) (U x)) (zeta:=fun x => switch b (R x))
    (logNRate:=fun x => deriv (logN p b a w (R x)) (U x))
    (logCRate:=fun x => deriv (logC p b a w (R x)) (U x))
    (dlam:=fun v => -w.price v) (K:=budget p b a K) hst
    (fun x hx => (floor_positive _ _).trans_le (h.lapse_bounds hw a (hr x hx) _).1)
    he hz (fun _ _ => range _ _) hen heul hclock w.q_rate w.lam_rate
    (fun x hx => h.euler_cost hw hp ha hk hs (hr x hx) _)
  have h₀ : s ∈ Icc s t := ⟨le_rfl,hst⟩
  have hE : 0 < E s := by
    rw [hen s h₀]
    exact mul_pos ((floor_positive _ _).trans_le (h.lapse_bounds hw a (hr _ h₀) _).1) (he _ h₀)
  exact ⟨main.1,main.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_self _
      (add_nonneg (w.q_pos _).le (by linarith [w.safe hw (U t)]))) (budget_nn hs p b a))) hE.le)⟩
end Wide

#print axioms Wide.budget_nn
#print axioms Wide.euler_cost
#print axioms Wide.energy
end SixBirdsBH.Singularity.Retirement
