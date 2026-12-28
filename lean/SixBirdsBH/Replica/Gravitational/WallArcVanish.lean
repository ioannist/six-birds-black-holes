import SixBirdsBH.Replica.Gravitational.WallArcResidual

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

abbrev band (a : ℝ) := Icc (-a) a

theorem interior_dense (ha : 0 < a) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : EqOn f g (Ioo (-a) a)) : EqOn f g (band a) := by
  simpa only [closure_Ioo (by linarith : -a ≠ a)] using he.closure hf hg

include hl

theorem in_wall {x : ℝ} (hx : |x| ≤ bohrRawRadius lam) : 0 < W (wall lam) x := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (hx.trans_lt (band_inside hl))
  unfold W
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < wall lam + x by linarith)]

include bey in
theorem vanishes : EqOn (residual lam) (fun _ => 0) (band (bohrRawRadius lam)) := by
  let v (x : ℝ) := W (wall lam) x * residual lam x
  have hr := residual_smooth hl
  have hv : ContDiff ℝ 3 v := ContDiff.mul (by unfold W;fun_prop) hr
  have hi : Field (-wall lam) (wall lam) v :=
    ⟨hv.of_le (by norm_num),by linarith [wall_pos hl],by simp [v,W],by simp [v,W]⟩
  let g (x : ℝ) := v x * residual lam x * bohrRawQDensity lam x
  have he : (∫ x, g x) = 0 := by
    have hu := residual_mean hl (v := v) hi.regular
    rw [zero_base hl bey hi hv,prob,density_expectation] at hu
    exact hu
  have hc : Continuous g := (hv.continuous.mul hr.continuous).mul (density_cont hl)
  have hcpt : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -bohrRawRadius lam) (b := bohrRawRadius lam)) ?_
    intro x hx
    by_contra hn
    exact hx (by simp [g,(bohr_raw_q_density_support hl).2
      (le_of_not_ge (fun h => hn (abs_le.mp h)))])
  have hg (x : ℝ) : g x =
      W (wall lam) x * (residual lam x)^2 * bohrRawQDensity lam x := by
    unfold g v;ring
  have hn : 0 ≤ g := by
    intro x
    change 0 ≤ g x
    rw [hg]
    rcases lt_or_ge |x| (bohrRawRadius lam) with hx|hx
    · exact mul_nonneg (mul_nonneg (in_wall hl hx.le).le (sq_nonneg _))
        ((bohr_raw_q_density_support hl).1.mpr hx).le
    · rw [(bohr_raw_q_density_support hl).2 hx,mul_zero]
  refine interior_dense (radius_pos hl) hr.continuous continuous_const ?_
  intro x hx
  have ht := abs_lt.mpr hx
  by_contra hne
  have hp : g x ≠ 0 := by
    rw [hg]
    exact (mul_pos (mul_pos (in_wall hl ht.le) (sq_pos_of_ne_zero hne))
      ((bohr_raw_q_density_support hl).1.mpr ht)).ne'
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcpt hn hp).ne' he

#print axioms interior_dense
#print axioms in_wall
#print axioms vanishes
end SixBirdsBH.Replica.Gravitational.WallInverse
