import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

/-- Weighted second Rényi entropy in nats. The zero block contributes zero. -/
def second (p P : ℝ) := -2*negMulLog p - p*log P

/-- Only for continuity. The physical entropy uses the true purity P. -/
def safe (v : ℝ × ℝ) := max (|v.1|/4) (sqrt |v.2|)
def stem (v : ℝ × ℝ) := v.1 * log (safe v)
def clip (v : ℝ × ℝ) := -2*negMulLog v.1 - 2*stem v

theorem safe_cont : Continuous safe := by unfold safe; fun_prop

theorem stem_cont : Continuous stem := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : safe v = 0
  · have hb (w : ℝ × ℝ) : ‖stem w‖ ≤ 4*|negMulLog (safe w)| := by
      have hh : |w.1| ≤ 4*|safe w| := by
        have h : |w.1|/4 ≤ safe w := le_max_left _ _
        linarith [le_abs_self (safe w)]
      simpa only [stem,Real.norm_eq_abs,abs_mul,Real.negMulLog,abs_neg,mul_assoc]
        using mul_le_mul_of_nonneg_right hh (abs_nonneg (log (safe w)))
    have hh := ((continuous_negMulLog.comp safe_cont).abs.tendsto v).const_mul 4
    have hz : stem v = 0 := by simp [stem,hv]
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero,hz]
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hb
    simpa [hv] using hh
  · exact continuous_fst.continuousAt.mul (safe_cont.continuousAt.log hv)

theorem clip_cont : Continuous clip := by
  unfold clip
  exact (continuous_const.mul (continuous_negMulLog.comp continuous_fst)).sub
    (continuous_const.mul stem_cont)

theorem undo (hp : 0 ≤ p) (hz : p^2/16 ≤ z) : clip (p,z) = second p z := by
  have hn : 0 ≤ z := le_trans (by positivity) hz
  have hb : p/4 ≤ sqrt z := by nlinarith [sq_sqrt hn,sqrt_nonneg z]
  have hs : safe (p,z) = sqrt z := by simp [safe,abs_of_nonneg hp,abs_of_nonneg hn,max_eq_right hb]
  rw [clip,stem,hs,Real.log_sqrt hn,second]
  dsimp
  ring

theorem modulus (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ a →
        |negMulLog x-negMulLog y| ≤ e) ∧
      ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      ∀ z ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, |p-q| ≤ a → |z-w| ≤ a →
        |clip (p,z)-clip (q,w)| ≤ e := by
  let I := Icc (0:ℝ) 1
  have h : IsCompact I := isCompact_Icc
  obtain ⟨a,ha,fa⟩ := Metric.uniformContinuousOn_iff_le.mp
    (h.uniformContinuousOn_of_continuous continuous_negMulLog.continuousOn) e he
  obtain ⟨b,hb,fb⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((h.prod h).uniformContinuousOn_of_continuous clip_cont.continuousOn) e he
  refine ⟨min a b,lt_min ha hb,?_,?_⟩
  · intro x hx y hy hd
    simpa only [Real.dist_eq] using fa x hx y hy
      (by rw [Real.dist_eq];exact hd.trans (min_le_left _ _))
  · intro p hp q hq z hz w hw hd hj
    rw [← Real.dist_eq]
    exact fb _ ⟨hp,hz⟩ _ ⟨hq,hw⟩ (by
      simp only [Prod.dist_eq,Real.dist_eq]
      exact max_le (hd.trans (min_le_right _ _)) (hj.trans (min_le_right _ _)))

#print axioms safe_cont
#print axioms stem_cont
#print axioms clip_cont
#print axioms undo
#print axioms modulus
end SixBirdsBH.Closure.Smoothness.GuardedJump
