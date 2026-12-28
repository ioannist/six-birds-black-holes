import SixBirdsBH.Closure.Smoothness.RetimedActualWindow

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
open MeasureTheory Real
open scoped ContDiff
variable {δ x : ℝ}

def p₁ (x : ℝ) := ∫ u in (-1:ℝ)..x, φ u

theorem primitive_cont : Continuous p₁ :=
  intervalIntegral.continuous_primitive (fun _ _ => smooth.1.continuous.intervalIntegrable _ _) _

theorem primitive_event : HasDerivAt p₁ 1 0 := by
  have hc := smooth.1.continuous
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (-1:ℝ) 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [collar.2.1 _ (by norm_num)] at h
  exact h

theorem primitive_bound (x : ℝ) : |p₁ x| ≤ 2 := by
  have local_bound (u : ℝ) (hu : |u| ≤ 1) : |p₁ u| ≤ 2 := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=φ) (a:=-1) (b:=u) (C:=1) (fun t _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (window t).1]
        exact (window t).2.1)
    rw [Real.norm_eq_abs,one_mul] at he
    exact he.trans ((abs_sub _ _).trans (by norm_num; linarith))
  have vanish (a b : ℝ) (hv : ∀ t ∈ uIcc a b, 3/4 ≤ |t|) :
      (∫ t in a..b, φ t) = 0 := by
    rw [intervalIntegral.integral_congr (f:=φ) (g:=fun _ => 0)
      (fun t ht => collar.1 t (hv t ht))]
    simp
  by_cases h : |x| ≤ 1
  · exact local_bound _ h
  rcases lt_abs.mp (lt_of_not_ge h) with h|h
  · have hc := smooth.1.continuous
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (-1:ℝ) 1) (hc.intervalIntegrable 1 x)
    rw [vanish 1 x (by
      intro t ht
      rw [uIcc_of_le h.le] at ht
      linarith [ht.1,le_abs_self t]),add_zero] at he
    unfold p₁
    rw [← he]
    exact local_bound 1 (by norm_num)
  · unfold p₁
    rw [vanish (-1) x (by
      intro t ht
      rw [uIcc_of_ge (by linarith : x ≤ -1)] at ht
      linarith [ht.2,neg_le_abs t])]
    norm_num
end Plateau

#print axioms Plateau.primitive_cont
#print axioms Plateau.primitive_event
#print axioms Plateau.primitive_bound
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
