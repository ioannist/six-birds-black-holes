import SixBirdsBH.Singularity.MatchedSourceNorm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Shoulder
abbrev Array4 := Fin 4 → Fin 4 → ℝ
def entries (A : Form) : Array4 := fun i j => A i j

def anomaly (R : Form) : Form :=
  let s := (eta * R).trace
  let B := R*eta*R
  (-B) + (2*s/3) • R + ((eta*B).trace/2-s^2/4) • eta

def localRic (R : Form) : Form := R - coupling • rev eta eta (anomaly R)
def polynomial (X : Array4) : Array4 := entries (localRic (Matrix.of X))

theorem differentiable : ContDiff ℝ 1 polynomial := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [polynomial,entries,localRic,anomaly,rev,Matrix.trace,
    Matrix.diag_apply, Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul, Matrix.mul_apply,Matrix.of_apply]
  fun_prop

theorem finite_gain (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ X Y : Form, ‖entries X‖ ≤ C → ‖entries Y‖ ≤ C →
      ∀ a : ℝ, 0 ≤ a → ‖entries X - entries Y‖ ≤ a/L →
        Cost (localRic X - localRic Y) a := by
  obtain ⟨k,hk⟩ := differentiable.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : Array4) C) (isCompact_closedBall _ _)
  let L : ℝ := 4*(k+1:ℝ)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L,hl,fun X Y hx hy a ha he => Cost.small ha ?_⟩
  have hn := hk.dist_le_mul (x:=entries X) (y:=entries Y)
    (by simpa using hx) (by simpa using hy)
  rw [dist_eq_norm,dist_eq_norm] at hn
  have hb : ‖polynomial (entries X) - polynomial (entries Y)‖ ≤ a/4 := by
    have hh := (le_div_iff₀ hl).mp he
    unfold L at hh
    nlinarith only [hh,hn,norm_nonneg (entries X - entries Y)]
  intro i j
  have h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a/4)).mp hb i
  have h' := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ a/4)).mp h j
  rw [Real.norm_eq_abs] at h'
  exact h'
end Shoulder

#print axioms Shoulder.differentiable
#print axioms Shoulder.finite_gain
end SixBirdsBH.Singularity.MatchedSource
