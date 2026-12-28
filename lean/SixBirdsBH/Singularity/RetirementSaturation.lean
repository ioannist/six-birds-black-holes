import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open Real
variable {x y s t u U ε σ L : ℝ}

/-- Use the very step in the JREC.3 taper, in increasing orientation. -/
def cut (x : ℝ) : ℝ := smoothTransition (x-2)
def sat (x : ℝ) : ℝ := x+(1-x)*smoothTransition (2*x-1)

theorem cut_smooth {n : ℕ∞} : ContDiff ℝ n cut :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cut_range (x : ℝ) : cut x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem low (hx : x ≤ 2) : cut x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
theorem high (hx : 3 ≤ x) : cut x = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ x-2)

theorem left (hx : x ≤ 1/2) : sat x = x := by
  simp [sat,smoothTransition.zero_of_nonpos (by linarith : 2*x-1 ≤ 0)]
theorem right (hx : 1 ≤ x) : sat x = 1 := by
  rw [sat,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*x-1)]
  ring

theorem limits (hx : 0 ≤ x) : sat x ∈ Icc (0:ℝ) 1 := by
  rcases le_total 1 x with h|h
  · rw [right h]; exact ⟨zero_le_one,le_rfl⟩
  have hh := sub_nonneg.mpr h
  exact ⟨add_nonneg hx (mul_nonneg hh (smoothTransition.nonneg _)),
    by unfold sat; linarith [mul_le_of_le_one_right hh (smoothTransition.le_one (2*x-1))]⟩

theorem sat_smooth {n : ℕ∞} : ContDiff ℝ n sat :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem sat_deriv : ∀ x, HasDerivAt sat (deriv sat x) x :=
  fun x => ((sat_smooth (n:=1)).differentiable (by simp) x).hasDerivAt

theorem sat_jet : Continuous (deriv sat) :=
  (sat_smooth (n:=1)).continuous_deriv le_rfl

theorem strict (hx : x ∈ Ioo (0:ℝ) 1) : 0 < deriv sat x := by
  have hs := ((smoothTransition.contDiff (n:=1)).differentiable (by simp) (2*x-1)).hasDerivAt
  have ht : HasDerivAt (fun z : ℝ => 2*z-1) (2*1) x :=
    ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have hc := (hasDerivAt_id' x).add (((hasDerivAt_id' x).const_sub 1).mul (hs.comp x ht))
  rw [(show HasDerivAt sat _ x from hc).deriv]
  have hm : 0 ≤ deriv smoothTransition (2*x-1) := smoothTransition.monotone.deriv_nonneg
  have hlt := smoothTransition.lt_one_of_lt_one (show 2*x-1 < 1 by linarith [hx.2])
  dsimp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) hm]

#print axioms cut_smooth
#print axioms cut_range
#print axioms low
#print axioms high
#print axioms left
#print axioms right
#print axioms limits
#print axioms sat_smooth
#print axioms sat_deriv
#print axioms sat_jet
#print axioms strict
end SixBirdsBH.Singularity.Retirement
