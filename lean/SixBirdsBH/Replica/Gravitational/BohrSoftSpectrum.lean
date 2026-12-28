import SixBirdsBH.Replica.Gravitational.BohrSoftPerturbation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exact finite soft energy map, with a quantitative positive slope
on the admitted latent energy band. -/
noncomputable section
open Set

namespace SixBirdsBH.Replica.Gravitational

def softBohrPositivePart (d x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + d ^ 2)) / 2

def softBohrEnergyTransform (d C x : ℝ) : ℝ :=
  softBohrPositivePart d x - softBohrPositivePart d (x - C)

def softBohrEnergy {D : ℕ} (q Φ : ℝ) (z : Fin D → ℝ) (i : Fin D) : ℝ :=
  softBohrEnergyTransform ((1 / (4 * Φ)) * plusBohrEpsilon D) (1 / (Φ * (-Real.log q) ^ 2))
    (selectedBohrEnergy q Φ z i)

def softBohrSlopeProfile (d x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + d ^ 2)

private theorem soft_bohr_sqrt_derivative {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (fun x => Real.sqrt (x ^ 2 + d ^ 2))
      (x / Real.sqrt (x ^ 2 + d ^ 2)) x := by
  have h := (((hasDerivAt_id x).pow 2).add_const (d ^ 2)).sqrt
    (show x ^ 2 + d ^ 2 ≠ 0 by positivity)
  convert h using 1
  simp [id]
  ring

private theorem soft_bohr_profile_derivative {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (softBohrSlopeProfile d) (d ^ 2 / (Real.sqrt (x ^ 2 + d ^ 2)) ^ 3) x := by
  have hs : 0 < Real.sqrt (x ^ 2 + d ^ 2) := by positivity
  unfold softBohrSlopeProfile
  have h := (hasDerivAt_id x).div (soft_bohr_sqrt_derivative hd x) hs.ne'
  convert h using 1
  simp only [id_eq, one_mul]
  field_simp [hs.ne']
  nlinarith only [Real.sq_sqrt (show 0 ≤ x ^ 2 + d ^ 2 by positivity)]

private theorem soft_bohr_positive_part_derivative {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (softBohrPositivePart d) ((1 + softBohrSlopeProfile d x) / 2) x :=
  ((hasDerivAt_id x).add (soft_bohr_sqrt_derivative hd x)).div_const 2

theorem soft_bohr_energy_derivative {d : ℝ} (hd : 0 < d) (C x : ℝ) :
    HasDerivAt (softBohrEnergyTransform d C)
      ((softBohrSlopeProfile d x - softBohrSlopeProfile d (x - C)) / 2) x := by
  unfold softBohrEnergyTransform
  have h1 := soft_bohr_positive_part_derivative hd x
  have h2 := (soft_bohr_positive_part_derivative hd (x - C)).comp x ((hasDerivAt_id x).sub_const C)
  convert h1.sub h2 using 1
  ring

theorem soft_bohr_energy_strict_mono {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    StrictMono (softBohrEnergyTransform d C) := by
  have hp : StrictMono (softBohrSlopeProfile d) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(soft_bohr_profile_derivative hd x).deriv]
    positivity
  apply strictMono_of_deriv_pos
  intro x
  rw [(soft_bohr_energy_derivative hd C x).deriv]
  exact div_pos (sub_pos.mpr (hp (sub_lt_self x hC))) (by norm_num)

theorem soft_bohr_energy_local_slope {d C R dmax x : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hdmax : d ≤ dmax) (hx₁ : -R ≤ x - C) (hx₂ : x ≤ R) :
    C * d ^ 2 / (2 * (Real.sqrt (R ^ 2 + dmax ^ 2)) ^ 3) ≤
      deriv (softBohrEnergyTransform d C) x := by
  let k := d ^ 2 / (Real.sqrt (R ^ 2 + dmax ^ 2)) ^ 3
  have hbound (r : ℝ) (hr : r ∈ Icc (x - C) x) :
      k ≤ deriv (softBohrSlopeProfile d) r := by
    rw [(soft_bohr_profile_derivative hd r).deriv]
    have hAbs : |r| ≤ R := abs_le.mpr ⟨hx₁.trans hr.1, hr.2.trans hx₂⟩
    have hSq : r ^ 2 ≤ R ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg r) hAbs 2
      simpa only [sq_abs] using h
    have hd' := pow_le_pow_left₀ hd.le hdmax 2
    have hroot := Real.sqrt_le_sqrt (add_le_add hSq hd')
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 3)
  have hf : ContinuousOn (softBohrSlopeProfile d) (Icc (x - C) x) := fun r _ =>
    (soft_bohr_profile_derivative hd r).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (softBohrSlopeProfile d) (interior (Icc (x - C) x)) :=
    fun r _ => (soft_bohr_profile_derivative hd r).differentiableAt.differentiableWithinAt
  have h := (convex_Icc (x - C) x).mul_sub_le_image_sub_of_le_deriv hf hdiff
    (fun r hr => hbound r (interior_subset hr))
    (x - C) ⟨le_rfl, (sub_lt_self x hC).le⟩ x ⟨(sub_lt_self x hC).le, le_rfl⟩ (sub_lt_self x hC).le
  rw [(soft_bohr_energy_derivative hd C x).deriv]
  have hre : C * d ^ 2 / (2 * (Real.sqrt (R ^ 2 + dmax ^ 2)) ^ 3) = k * (x - (x - C)) / 2 := by
    dsimp [k]
    ring
  rw [hre]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem soft_bohr_energy_gap {d C R dmax x y : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hdmax : d ≤ dmax) (hxy : x ≤ y) (hx : -R ≤ x - C) (hy : y ≤ R) :
    (C * d ^ 2 / (2 * (Real.sqrt (R ^ 2 + dmax ^ 2)) ^ 3)) * (y - x) ≤
      softBohrEnergyTransform d C y - softBohrEnergyTransform d C x := by
  have hf : ContinuousOn (softBohrEnergyTransform d C) (Icc x y) := fun r _ =>
    (soft_bohr_energy_derivative hd C r).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (softBohrEnergyTransform d C) (interior (Icc x y)) :=
    fun r _ => (soft_bohr_energy_derivative hd C r).differentiableAt.differentiableWithinAt
  apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hf hdiff _ x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  intro r hr
  have h : r ∈ Icc x y := interior_subset hr
  exact soft_bohr_energy_local_slope hd hC hdmax (by linarith [h.1]) (h.2.trans hy)

theorem soft_bohr_energy_range {d C : ℝ} (hd : 0 < d) (hC : 0 < C) (x : ℝ) :
    softBohrEnergyTransform d C x ∈ Ioo 0 C := by
  have habs (y : ℝ) : |softBohrSlopeProfile d y| < 1 := by
    have hs : 0 < Real.sqrt (y ^ 2 + d ^ 2) := by positivity
    unfold softBohrSlopeProfile
    rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith only [sq_pos_of_pos hd])
  have hpos : StrictMono (softBohrPositivePart d) := by
    apply strictMono_of_deriv_pos
    intro r
    rw [(soft_bohr_positive_part_derivative hd r).deriv]
    linarith [(abs_lt.mp (habs r)).1]
  have hsub : StrictMono (fun r => r - softBohrPositivePart d r) := by
    apply strictMono_of_deriv_pos
    intro r
    change 0 < deriv (id - softBohrPositivePart d) r
    rw [((hasDerivAt_id r).sub (soft_bohr_positive_part_derivative hd r)).deriv]
    linarith [(abs_lt.mp (habs r)).2]
  have h := sub_lt_self x hC
  exact ⟨sub_pos.mpr (hpos h), by unfold softBohrEnergyTransform; linarith [hsub h]⟩

#print axioms soft_bohr_energy_derivative
#print axioms soft_bohr_energy_strict_mono
#print axioms soft_bohr_energy_local_slope
#print axioms soft_bohr_energy_gap
#print axioms soft_bohr_energy_range

end SixBirdsBH.Replica.Gravitational
