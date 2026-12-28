import SixBirdsBH.Replica.CanonicalHeatSource
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The exact EMPTY scalar determinant gives the annular Chebyshev
amplitude on the original hard geometric cutoff. -/
noncomputable section
open Real

namespace SixBirdsBH.Replica.Gravitational

/-- The scalar determinant starts at frequency two. -/
def bohrEmptyScalarPartition (b : ℝ) : ℝ :=
  (∏' n : ℕ, (1-(canonicalHeatQ b)^(n+2)))⁻¹

def bohrAnnularModeAmplitude (lam b₀ : ℝ) (m : ℕ) : ℝ :=
  if b₀ ≤ lam*(m+1 : ℝ) then √(bohrEmptyScalarPartition (lam*(m+1 : ℝ))) - 1 else -1

private def emptyLogPrice (b₀ : ℝ) : ℝ :=
  ((1-canonicalHeatQ b₀)*(1-(canonicalHeatQ b₀)^2))⁻¹

set_option maxHeartbeats 1500000 in
/-- The exact untruncated determinant is finite and its excess over one
is bounded by a fixed multiple of the first allowed Boltzmann weight. -/
theorem bohr_empty_scalar_partition_bound {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) :
    1 ≤ bohrEmptyScalarPartition b ∧
      bohrEmptyScalarPartition b - 1 ≤ emptyLogPrice b₀ * exp (emptyLogPrice b₀) * exp (-2*b) := by
  let q := canonicalHeatQ b
  let q₀ := canonicalHeatQ b₀
  let C := emptyLogPrice b₀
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
        unfold C emptyLogPrice
        change _ = ((1-q₀)*(1-q₀^2))⁻¹*q^2
        rw [mul_inv]
        ring
  have hZ : bohrEmptyScalarPartition b = exp S := by
    have hlog : Summable (fun n : ℕ => log (1-q^(n+2))) := by simpa [f] using hs.neg
    change (∏' n : ℕ, (1-q^(n+2)))⁻¹ = exp S
    rw [← Real.rexp_tsum_eq_tprod hpos hlog, ← exp_neg]
    congr 1
    exact (tsum_neg (f := fun n : ℕ => log (1-q^(n+2)))).symm
  have hSC : S ≤ C := hS.trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hq.le hq₁.le))
  have hExp : exp S - 1 ≤ exp S * S := by
    have hlog := one_sub_inv_le_log_of_pos (exp_pos S)
    rw [log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (exp_pos S).le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ (exp_pos S).ne'] at hmul
  have hWeight : q^2 = exp (-2*b) := by
    unfold q canonicalHeatQ
    rw [← exp_nat_mul]
    simp
  refine ⟨by rw [hZ]; exact one_le_exp hS₀, ?_⟩
  rw [hZ, ← hWeight]
  calc
    _ ≤ exp S*S := hExp
    _ ≤ exp C*(C*q^2) := mul_le_mul (exp_le_exp.mpr hSC) hS hS₀ (exp_pos _).le
    _ = _ := by ring

theorem bohr_annular_mode_exponential_envelope {lam b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m, |bohrAnnularModeAmplitude lam b₀ m| ≤ C * exp (-2*lam*(m+1 : ℝ)) := by
  let C := emptyLogPrice b₀ * exp (emptyLogPrice b₀)
  refine ⟨max C (exp (2*b₀)), (exp_pos _).trans_le (le_max_right _ _), ?_⟩
  intro m
  let b := lam*(m+1 : ℝ)
  have hs : -2*lam*(m+1 : ℝ) = -2*b := by unfold b; ring
  change |if b₀ ≤ b then √(bohrEmptyScalarPartition b)-1 else -1| ≤ _
  rw [hs]
  split
  · rename_i hb
    obtain ⟨hZ, hprice⟩ := bohr_empty_scalar_partition_bound hb₀ hb
    have hsqrt : 1 ≤ √(bohrEmptyScalarPartition b) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hZ
    have hsq : √(bohrEmptyScalarPartition b) ≤ bohrEmptyScalarPartition b := by
      calc
        _ ≤ √(bohrEmptyScalarPartition b) * √(bohrEmptyScalarPartition b) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt
        _ = _ := Real.mul_self_sqrt (zero_le_one.trans hZ)
    exact (abs_of_nonneg (sub_nonneg.2 hsqrt) ▸
      (sub_le_sub_right hsq 1).trans hprice).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · rename_i hb
    rw [abs_neg, abs_one]
    calc
      _ ≤ exp (2*b₀ + -2*b) := one_le_exp (by linarith [lt_of_not_ge hb])
      _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- The exact determinant prices both envelopes needed by the clipped
series. Each spatial factor may grow polynomially times exp(λm/2). -/
theorem bohr_annular_spatial_price_summable {lam b₀ : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀)
    (L B : ℕ → ℝ) (p k : ℕ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hL : ∀ m, 0 ≤ L m ∧ L m ≤ C₁ * (m+1 : ℝ)^p * exp (lam/2*(m+1 : ℝ)))
    (hB : ∀ m, 0 ≤ B m ∧ B m ≤ C₂ * (m+1 : ℝ)^k * exp (lam/2*(m+1 : ℝ))) :
    Summable (fun m => |bohrAnnularModeAmplitude lam b₀ m| * (m+1 : ℝ)^2 * L m * B m) := by
  obtain ⟨C, hC, hAmp⟩ := bohr_annular_mode_exponential_envelope (lam := lam) hb₀
  let K := C*C₁*C₂
  let bound (m : ℕ) := K * (m+1 : ℝ)^(2+p+k) * exp (-lam*(m+1 : ℝ))
  have hs : Summable bound := by
    have hseries := Real.summable_pow_mul_exp_neg_nat_mul (2+p+k) h
    have hshift := (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ)^(2+p+k)*exp (-lam*m)) 1).2 hseries
    simpa only [bound, Nat.cast_add, Nat.cast_one, mul_assoc] using hshift.mul_left K
  refine hs.of_nonneg_of_le (fun m => by have := (hL m).1; have := (hB m).1; positivity)
    fun m => ?_
  let n : ℝ := m+1
  have hn : 0 ≤ n := by unfold n; positivity
  have hA := mul_le_mul_of_nonneg_right (hAmp m) (sq_nonneg n)
  have hAL := mul_le_mul hA (hL m).2 (hL m).1
    (mul_nonneg (mul_nonneg hC.le (exp_pos _).le) (sq_nonneg n))
  have hALB := mul_le_mul hAL (hB m).2 (hB m).1
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le (exp_pos _).le) (sq_nonneg n))
      (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hn _)) (exp_pos _).le))
  refine hALB.trans_eq ?_
  change C * exp (-2*lam*n) * n^2 * (C₁*n^p*exp (lam/2*n)) *
    (C₂*n^k*exp (lam/2*n)) = _
  calc
    _ = K*(n^2*n^p*n^k)*(exp (-2*lam*n)*exp (lam/2*n)*exp (lam/2*n)) := by unfold K; ring
    _ = _ := by rw [← pow_add, ← pow_add, ← exp_add, ← exp_add]; congr 2; ring

#print axioms bohr_empty_scalar_partition_bound
#print axioms bohr_annular_mode_exponential_envelope
#print axioms bohr_annular_spatial_price_summable

end SixBirdsBH.Replica.Gravitational
