import SixBirdsBH.Replica.Gravitational.WallArcIdentity

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable (hf : ContDiff ℝ 4 f)

theorem flat_bound (ha : 0 < a) (hab : a ≤ b) (hg : ContDiff ℝ 1 g)
    (hz : EqOn g (fun _ => 0) (band a))
    (hk : 0 ≤ K) (hp : Lip b K (deriv g)) {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ a) :
    |g x| ≤ K * |x-y|^2 := by
  have he : deriv g y = 0 := by
    simpa using match_deriv ha hg contDiff_const hz (abs_le.mp hy)
  have hc : |chord g y x| ≤ K * |x-y| := by
    have hu := mean_lip (p := fun _ => 1) continuous_const (fun _ _ => by simp)
      (hg.continuous_deriv le_rfl) hk hp y (hy.trans hab) x hx y (hy.trans hab)
    simp only [mean,one_mul] at hu
    change |chord g y x - chord g y y| ≤ _ at hu
    rw [chord_diag,he,sub_zero] at hu
    exact hu
  have hv : g y = 0 := hz (abs_le.mp hy)
  have heq : g x = (x-y)*chord g y x := by rw [chord_symm hg,chord_mul hg,hv,sub_zero]
  rw [heq,abs_mul]
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq (by ring)

include hl hf

theorem scalar_reg : ContDiff ℝ 2 (xi hl (potential lam) (lift lam f)) := by
  have h : ContDiff ℝ (2+1) (lift lam f) := by simpa using lift_reg hl hf
  have hp : ContDiff ℝ (2+1) (potential lam) := (regular hl).of_le (by norm_num)
  have hv := averaged_smooth (n := 2) (on_q hl) (p := fun _ => 1) continuous_const
    (by simpa using h.deriv' : ContDiff ℝ (2:ℕ) (deriv (lift lam f)))
  have ht : ContDiff ℝ 2 (marginal hl (lift lam f)) := by
    simpa [mean,marginal,chord] using hv
  exact (hp.deriv'.mul (h.of_le (by norm_num))).sub (contDiff_const.mul ht)

theorem defect_reg : ContDiff ℝ 2 (defect hl f) :=
  (scalar_reg hl hf).sub ((hf.of_le (by norm_num)).sub contDiff_const)

#print axioms flat_bound
#print axioms scalar_reg
#print axioms defect_reg
end SixBirdsBH.Replica.Gravitational.WallInverse
