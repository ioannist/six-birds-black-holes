import SixBirdsBH.Replica.Gravitational.WallOrbitWeight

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


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


def cylinderPrice (b : ℝ) :=
  ((1-canonicalHeatQ b)*(1-(canonicalHeatQ b)^2))⁻¹

def cylinderLog (b : ℝ) :=
  ∑' n : ℕ, -log (1 - (canonicalHeatQ b)^(n+2))

/-- Keep the logarithmic estimate inside the single cylinder proof of
BohrAnnularAmplitude, before its exponential relaxation. -/
theorem cylinder_log {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) :
    0 ≤ cylinderLog b ∧ cylinderLog b ≤ cylinderPrice b₀ * exp (-2*b) ∧
      exp (cylinderLog b) = bohrEmptyScalarPartition b ∧
      Summable (fun n : ℕ => -log (1 - (canonicalHeatQ b)^(n+2))) := by
  let q := canonicalHeatQ b
  let q₀ := canonicalHeatQ b₀
  let C := cylinderPrice b₀
  have hq : 0 < q := exp_pos _
  have hq₀ : 0 < q₀ := exp_pos _
  have hqle : q ≤ q₀ := exp_le_exp.mpr (neg_le_neg hb)
  have hq₀₁ : q₀ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₀)
  have hq₁ : q < 1 := hqle.trans_lt hq₀₁
  have hden₁ : 0 < 1-q₀ := sub_pos.2 hq₀₁
  have hden₂ : 0 < 1-q₀^2 := sub_pos.2 (pow_lt_one₀ hq₀.le hq₀₁ (by decide))
  have hC : 0 < C := inv_pos.2 (mul_pos hden₁ hden₂)
  have hp (n : ℕ) : q^(n+2) ≤ q₀^2 := by
    rw [pow_add]
    exact (mul_le_of_le_one_left (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq₁.le)).trans
      (pow_le_pow_left₀ hq.le hqle _)
  have hpos (n : ℕ) : 0 < 1-q^(n+2) := by linarith [hp n]
  let f (n : ℕ) := -log (1-q^(n+2))
  have h₀ (n : ℕ) : 0 ≤ f n :=
    neg_nonneg.mpr (log_nonpos (hpos n).le (sub_le_self _ (pow_nonneg hq.le _)))
  have hle (n : ℕ) : f n ≤ q^n * (q^2/(1-q₀^2)) := by
    have hlog := one_sub_inv_le_log_of_pos (hpos n)
    calc
      f n ≤ (1-q^(n+2))⁻¹ - 1 := by dsimp [f]; linarith
      _ = q^(n+2) / (1-q^(n+2)) := by field_simp [(hpos n).ne']; ring
      _ ≤ q^(n+2) / (1-q₀^2) :=
        div_le_div_of_nonneg_left (pow_nonneg hq.le _) hden₂ (sub_le_sub_left (hp n) _)
      _ = _ := by rw [pow_add]; ring
  have hgeo : Summable (fun n : ℕ => q^n * (q^2/(1-q₀^2))) :=
    (summable_geometric_of_lt_one hq.le hq₁).mul_right _
  have hs : Summable f := hgeo.of_nonneg_of_le h₀ hle
  let S := ∑' n, f n
  have hS₀ : 0 ≤ S := tsum_nonneg h₀
  have hS : S ≤ C*q^2 := by
    have hn := hs.tsum_le_tsum hle hgeo
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq.le hq₁] at hn
    refine hn.trans ?_
    calc
      _ ≤ (1-q₀)⁻¹ * (q^2/(1-q₀^2)) := mul_le_mul_of_nonneg_right
        (inv_anti₀ hden₁ (sub_le_sub_left hqle _)) (by positivity)
      _ = C*q^2 := by
        unfold C cylinderPrice
        change _ = ((1-q₀)*(1-q₀^2))⁻¹*q^2
        rw [mul_inv]
        ring
  have hZ : bohrEmptyScalarPartition b = exp S := by
    have hlog : Summable (fun n : ℕ => log (1-q^(n+2))) := by simpa [f] using hs.neg
    change (∏' n : ℕ, (1-q^(n+2)))⁻¹ = exp S
    rw [← Real.rexp_tsum_eq_tprod hpos hlog, ← exp_neg]
    congr 1
    exact (tsum_neg (f := fun n : ℕ => log (1-q^(n+2)))).symm
  have hWeight : q^2 = exp (-2*b) := by
    unfold q canonicalHeatQ
    rw [← exp_nat_mul]
    simp
  exact ⟨hS₀,hWeight ▸ hS,hZ.symm,hs⟩

theorem cylinder_meas : Measurable cylinderLog := by
  refine countable_measurable_sum (fun n b => -log (1 - (canonicalHeatQ b)^(n+2))) ?_
  intro n
  unfold canonicalHeatQ
  fun_prop

include hB in
theorem cylinder_positive : 0 < cylinderPrice B := by
  have hp : 0 < canonicalHeatQ B := exp_pos _
  have hu : canonicalHeatQ B < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hB)
  exact inv_pos.mpr (mul_pos (sub_pos.mpr hu) (sub_pos.mpr
    (pow_lt_one₀ hp.le hu (by decide : (2:ℕ) ≠ 0))))

#print axioms cylinderPrice
#print axioms cylinderLog
#print axioms cylinder_log
#print axioms cylinder_meas
#print axioms cylinder_positive
end SixBirdsBH.Replica.Gravitational.WallInverse
