import SixBirdsBH.Closure.Smoothness.JumpClip

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

/-- Bosonic entropy in nats. -/
def boson (x : ℝ) := negMulLog x-negMulLog (1+x)

theorem bose_zero : boson 0 = 0 := by simp [boson]

theorem bose_cont : Continuous boson := by unfold boson; fun_prop

theorem ready (m : ℕ) {α : Type*} {l : Filter α} {δ : α → ℝ}
    (h : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => (m:ℝ)*boson (δ i)) l (𝓝 0) := by
  simpa only [bose_zero,mul_zero] using ((bose_cont.tendsto 0).comp h).const_mul (m:ℝ)

theorem bose_bound (hx : 0 ≤ x) : boson x ≤ 1 + log (1+x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,bose_zero]
  have hi := log_le_sub_one_of_pos (show 0 < (1+x)/x by positivity)
  rw [log_div (by positivity) h.ne'] at hi
  have he := mul_le_mul_of_nonneg_right hi h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at he
  unfold boson negMulLog
  linarith

/-- Only the final field-write loss is multiplied by log(2+E). -/
theorem gibbs (ht : t ∈ Icc (0:ℝ) 1) (hk : 1 ≤ x) (he : 0 ≤ e) :
    t*x*boson (e/(x*t)) ≤ x*(t+t*log (2+e)+negMulLog t) := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  have hx : 0 < x := by linarith
  have ha : 1+e/(x*t) ≤ (2+e)/t := by
    apply (le_div_iff₀ h).mpr
    rw [add_mul,one_mul,← div_div,div_mul_cancel₀ _ h.ne']
    have hb : e/x ≤ e := div_le_self he hk
    linarith [ht.2]
  have hb := log_le_log (by positivity) ha
  rw [log_div (by positivity) h.ne'] at hb
  have hc := (bose_bound (show 0 ≤ e/(x*t) by positivity)).trans (add_le_add le_rfl hb)
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ t*x)).trans_eq ?_
  unfold negMulLog
  ring

#print axioms bose_zero
#print axioms bose_cont
#print axioms ready
#print axioms bose_bound
#print axioms gibbs
end SixBirdsBH.Closure.Smoothness.GuardedJump
