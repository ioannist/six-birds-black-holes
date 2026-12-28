import SixBirdsBH.Replica.Gravitational.WallArcVanish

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

def gap (lam x : ℝ) := smoothTransition (x^2 - (bohrRawRadius lam)^2)
def safe (lam x : ℝ) := (W (wall lam) x * bohrRawQProfile lam x)^2 + gap lam x
def lift (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  W (wall lam) x ^2 * bohrRawQProfile lam x * arcs lam f x / safe lam x

theorem gap_band {x : ℝ} (hx : |x| ≤ bohrRawRadius lam) : gap lam x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr (sq_le_sq.mpr (hx.trans (le_abs_self _))))

include hl

theorem safe_pos (x : ℝ) : 0 < safe lam x := by
  unfold safe
  rcases le_or_gt |x| (bohrRawRadius lam) with hx|hx
  · rw [gap_band hx,add_zero]
    exact pow_pos (mul_pos (in_wall hl hx) (bohr_raw_q_profile_positive hl hx)) _
  · have hs : (bohrRawRadius lam)^2 < x^2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (radius_pos hl)];exact hx)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (smoothTransition.pos_of_pos (sub_pos.mpr hs))

theorem lift_band {x : ℝ} (hx : |x| ≤ bohrRawRadius lam) :
    lift lam f x * coeff lam x = W (bohrRawRadius lam) x * arcs lam f x := by
  have hh := bohr_raw_q_profile_positive hl hx
  have hw := in_wall hl hx
  unfold lift safe coeff H
  rw [gap_band hx,add_zero]
  field_simp
  <;> ring

include hf

theorem arc_reg : ContDiff ℝ 3 (arcs lam f) := by
  simpa using A_smooth (n := 3) (f := f) (by simpa using hf) (bohrRawRadius lam)

theorem lift_reg : ContDiff ℝ 3 (lift lam f) := by
  have hq : ContDiff ℝ 3 (bohrRawQProfile lam) :=
    (bohr_raw_q_profile_smooth hl).of_le (by norm_num)
  have hw : ContDiff ℝ 3 (W (wall lam)) := by unfold W;fun_prop
  have ht : ContDiff ℝ 3 (gap lam) :=
    (show ContDiff ℝ 3 smoothTransition from smoothTransition.contDiff (n := 3)).comp
      (show ContDiff ℝ 3 (fun x : ℝ => x^2-(bohrRawRadius lam)^2) by fun_prop)
  exact ((((hw.pow 2).mul hq).mul (arc_reg hl hf))).div
    (((hw.mul hq).pow 2).add ht) (fun x => (safe_pos hl x).ne')

theorem lifted : Field (-wall lam) (wall lam) (lift lam f) :=
  ⟨(lift_reg hl hf).of_le (by norm_num),by linarith [wall_pos hl],
    by simp [lift,W],by simp [lift,W]⟩

#print axioms gap
#print axioms safe
#print axioms lift
#print axioms gap_band
#print axioms safe_pos
#print axioms lift_band
#print axioms arc_reg
#print axioms lift_reg
#print axioms lifted
end SixBirdsBH.Replica.Gravitational.WallInverse
