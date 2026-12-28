import SixBirdsBH.Closure.Smoothness.RetimedReserve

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

def L (ℓ M : ℝ) := 1 + |Real.log (M / ℓ)|

theorem absorb (p : ℝ) (hz : 0 < z) (hl : 0 < ℓ) :
    Tendsto (fun m => L ℓ m ^ p / m ^ z) atTop (𝓝 0) := by
  let d := Real.exp 1 / ℓ
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun m => d*m) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  have hh := ((isLittleO_log_rpow_rpow_atTop p hz).tendsto_div_nhds_zero.comp ht).const_mul
    (d^z)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop ℓ] with m hm
  have hp := hl.trans_le hm
  have he : Real.log (d*m) = L ℓ m := by
    rw [show d*m = Real.exp 1*(m/ℓ) by unfold d; ring,
      Real.log_mul (by positivity) (by positivity),Real.log_exp,L,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hl).mpr hm))]
  change d^z * (Real.log (d*m) ^ p / (d*m)^z) = _
  rw [he,Real.mul_rpow hd.le hp.le]
  have hdz : 0 < d^z := by positivity
  field_simp

theorem factor (hm : 0 < M) (hh : 0 < H) (h : 0 ≤ a)
    (ha : a ≤ H * M ^ (1/3:ℝ)) :
    a ^ (9/2:ℝ) / M^2 ≤ H ^ (9/2:ℝ) / M ^ (1/2:ℝ) := by
  have ht := Real.rpow_le_rpow h ha (by norm_num : (0:ℝ) ≤ 9/2)
  rw [Real.mul_rpow hh.le (by positivity),← Real.rpow_mul hm.le] at ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M^(1/2:ℝ))).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hm,show (1/3:ℝ)*(9/2)+1/2 = 2 by norm_num,
    Real.rpow_two]

/-- Normalized loss of the changed smooth return. The base term
    includes the unchanged finite clock logarithms. -/
def switched (ℓ p : ℝ) (h : ℝ → ℝ) (m : ℝ) :=
  h m ^ (9/2:ℝ) / m^2 * L ℓ m ^ p

theorem vanishing (p : ℝ) (hl : 0 < ℓ) (hh : 0 < H) (h : ℝ → ℝ)
    (ha : ∀ᶠ m in atTop, 0 ≤ h m ∧ h m ≤ H*m^(1/3:ℝ)) :
    Tendsto (switched ℓ p h) atTop (𝓝 0) := by
  have ht := (absorb p (by norm_num : (0:ℝ) < 1/2) hl).const_mul (H^(9/2:ℝ))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [ha] with m hm
    have := hm.1
    unfold switched L
    positivity
  · filter_upwards [ha,eventually_gt_atTop 0] with m hm hp
    have hx : 0 ≤ L ℓ m ^ p := by unfold L; positivity
    exact (mul_le_mul_of_nonneg_right (factor hp hh hm.1 hm.2) hx).trans_eq (by ring)
end Scale
end Source

#print axioms Source.Scale.absorb
#print axioms Source.Scale.factor
#print axioms Source.Scale.vanishing
end SixBirdsBH.Closure.Smoothness.NarrowStation
