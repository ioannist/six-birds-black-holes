import SixBirdsBH.Replica.Gravitational.WallWidthCenter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

include hl hm hf hx hy

theorem middle_density (h : x ≤ y) (hz : z ∈ Icc (centreLeft x y) (centreRight x y)) :
    2 * lowerScale lam m * √(y-x) ≤ bohrRawQDensity lam z := by
  have ha := radius_pos hl
  have ht := middle_floor ha hx hy h hz
  have he : |z| ≤ bohrRawRadius lam := by
    obtain ⟨hl,hr⟩ := hz
    unfold centreLeft at hl
    unfold centreRight at hr
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hy).2]⟩
  have hh := div_le_div_of_nonneg_right (mul_le_mul (hf _ he) (sqrt_le_sqrt ht)
    (sqrt_nonneg _) (hm.le.trans (hf _ he))) (by positivity : 0 ≤ 2*π)
  rw [Real.sqrt_mul (by positivity)] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold lowerScale; ring

theorem quantile_mass (h : x ≤ y) :
    lowerScale lam m * ((y-x)*√(y-x)) ≤ cumulative lam y - cumulative lam x := by
  let l := centreLeft x y
  let r := centreRight x y
  have hlx : x ≤ l := by unfold l centreLeft; linarith
  have hry : r ≤ y := by unfold r centreRight; linarith
  have hlr : l ≤ r := by unfold l r centreLeft centreRight; linarith
  have hi := (density_cont hl).intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_mono_on hlr
    (intervalIntegrable_const (c := 2 * lowerScale lam m * √(y-x)))
    (hi l r) (fun _ hz => middle_density hl hm hf hx hy h hz)
  rw [intervalIntegral.integral_const,smul_eq_mul,←intervalIntegral.integral_interval_sub_left
    (hi (-bohrRawRadius lam) r) (hi _ l)] at he
  change _ ≤ cumulative lam r - cumulative lam l at he
  have hu := (cumulative_geometry hl).2.1.monotoneOn
  have hl' : l ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ⟨(abs_le.mp hx).1.trans hlx,hlr.trans (hry.trans (abs_le.mp hy).2)⟩
  have hr' : r ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    ⟨hl'.1.trans hlr,hry.trans (abs_le.mp hy).2⟩
  refine le_trans (le_of_eq ?_) (he.trans
    (sub_le_sub (hu hr' (abs_le.mp hy) hry) (hu (abs_le.mp hx) hl' hlx)))
  unfold l r centreLeft centreRight;ring

#print axioms middle_density
#print axioms quantile_mass
end SixBirdsBH.Replica.Gravitational.WallInverse
