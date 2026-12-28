import SixBirdsBH.Closure.Smoothness.RetimedScalePower

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

/-- The extra angular weight is available only on the far side of the
    actual collar. In particular a nonzero step does not suffice. -/
theorem geometric (hw : 0 < W) (hd : 0 ≤ D) :
    rate γ W (W+D) ≤ angles γ W D := by
  unfold rate angles
  by_cases h : γ = 1
  · rw [if_pos h,if_pos h,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (mul_nonneg hw.le hd),
      mul_nonneg hw.le (Real.sqrt_nonneg (W * D))]
  · rw [if_neg h,if_neg h]

theorem relative (hw : 0 < W) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hu : a ≤ C) (ht : Tᵀ = T)
    (hk : |T 0 0| ≤ a*W) (hn : |T 1 1| ≤ a*(W+D))
    (hp : |Sphere.joint T| ≤ a*rate γ W (W+D))
    (ho : ∀ i j, |alAnisotropy T i j| ≤ a*rate γ W (W+D))
    (hx : sides T 0/W + sides T 1/(W+D) ≤ a^2*W) :
    Relative W (W+D) (angles γ W D) C T := by
  have hh : a*rate γ W (W+D) ≤ C*angles γ W D :=
    (mul_le_mul_of_nonneg_left (geometric hw hd) ha).trans
      (mul_le_mul_of_nonneg_right hu (mixed hw hd).1.le)
  exact ⟨ha.trans hu,ht,hk.trans (by gcongr),hn.trans (by gcongr),
    hp.trans hh,fun i j => (ho i j).trans hh,hx.trans (by gcongr)⟩

theorem floor_pair (hr : 0 < r) (hc : 0 < c)
    (hw : c * r ^ (-3-k) ≤ W) (hd : c * r ^ (-2:ℝ) ≤ D) :
    c * r ^ (-(5+k)/2) ≤ Real.sqrt (W*D) := by
  have hw' : 0 < W := lt_of_lt_of_le (by positivity) hw
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  refine le_trans ?_ (mul_le_mul hw hd (by positivity) hw'.le)
  rw [mul_pow,← Real.rpow_two (r ^ (-(5+k)/2)),← Real.rpow_mul hr.le,
    show (-(5+k)/2)*2 = -3-k+(-2) by ring,Real.rpow_add hr]
  exact le_of_eq (by ring)

/-- Use the very same lower constant on both powers. This gives
    a single valid, if conservative, coefficient for (3202). -/
theorem absolute (hr : 0 < r) (hc : 0 < c)
    (hw : c * r ^ (-3-k) ≤ W) (hd : c * r ^ (-2:ℝ) ≤ D)
    (ha : 0 ≤ a) (hu : a/c ≤ C)
    (hk : |T 0 0| ≤ a*r ^ (-3-k)) (hn : |T 1 1| ≤ a*r ^ (-2:ℝ))
    (hp : |Sphere.joint T| ≤ a*(r ^ (-3-k) + r ^ (-(5+k)/2))) :
    Base W D C T 1 := by
  have hu' := (div_le_iff₀ hc).mp hu
  have hc' := (div_nonneg ha hc.le).trans hu
  apply Base.paid
  · exact hk.trans ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans
      (by rw [mul_assoc]; gcongr))
  · have hw' : 0 < W := lt_of_lt_of_le (by positivity) hw
    exact hn.trans ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_left hw'.le)) hc'))
  · have hh := add_le_add hw (floor_pair hr hc hw hd)
    rw [← mul_add] at hh
    rw [angles,if_pos rfl]
    exact hp.trans ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hc'))

theorem far (hr : 0 < r) (hα : 0 < a) {j J : ℝ} (hj : 0 < j) (hj' : j ≤ J)
    (hw : a * r ^ (-3-k) ≤ W) :
    0 < min a j ∧ min a j * r ^ (-3-k) ≤ W ∧
    min a j * r ^ (-2:ℝ) ≤ J/r^2 := by
  refine ⟨lt_min hα hj,(mul_le_mul_of_nonneg_right (min_le_left a j)
    (by positivity)).trans hw,?_⟩
  rw [Real.rpow_neg hr.le,Real.rpow_two,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((min_le_right a j).trans hj') (sq_nonneg _)

end Scale
end Source

#print axioms Source.Scale.geometric
#print axioms Source.Scale.relative
#print axioms Source.Scale.floor_pair
#print axioms Source.Scale.absolute
#print axioms Source.Scale.far
end SixBirdsBH.Closure.Smoothness.NarrowStation
