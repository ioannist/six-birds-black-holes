import SixBirdsBH.Replica.Gravitational.WallWidthPhysical
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium

abbrev SymPair (j : ℕ) := {p : Fin (j + 1) × Fin (j + 1) // p.1.val ≤ p.2.val}

def chebT (m : ℕ) (t : ℝ) : ℝ := (T ℝ (m : ℤ)).eval t

def symFeature (lam : ℝ) {j : ℕ} (α : SymPair j) (x y : ℝ) : ℝ :=
  let a := bohrRawRadius lam
  (chebT α.1.1.val (x / a) * chebT α.1.2.val (y / a) +
   chebT α.1.2.val (x / a) * chebT α.1.1.val (y / a)) / 2

def symPoly (lam : ℝ) {j : ℕ} (s : SymPair j → ℝ) (x y : ℝ) : ℝ :=
  ∑ α : SymPair j, s α * symFeature lam α x y

def dualCos (N m : ℕ) (θ : ℝ) : ℝ :=
  cos ((m : ℝ) * θ) - cos (((m + 2 * N : ℕ) : ℝ) * θ)

def nativeGram {lam : ℝ} (hl : 0 < lam) (j : ℕ) (α β : SymPair j) : ℝ :=
  ∫ x, ∫ y, bohrMehlerKernel lam x y * symFeature lam α x y * symFeature lam β x y
    ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

theorem chebT_cos (m : ℕ) (θ : ℝ) : chebT m (cos θ) = cos ((m : ℝ) * θ) := by
  unfold chebT
  rw [T_real_cos]
  push_cast
  rfl

theorem chebT_abs_le_one (m : ℕ) {t : ℝ} (ht : |t| ≤ 1) : |chebT m t| ≤ 1 := by
  unfold chebT
  exact abs_eval_T_real_le_one (m : ℤ) ht

theorem chebT_cont (m : ℕ) : Continuous (chebT m) :=
  (T ℝ (m : ℤ)).continuous

theorem symFeature_cont (lam : ℝ) {j : ℕ} (α : SymPair j) :
    Continuous (Function.uncurry (symFeature lam α)) := by
  have heq : Function.uncurry (symFeature lam α) =
      fun p : ℝ × ℝ =>
        (chebT α.1.1.val (p.1 / bohrRawRadius lam) * chebT α.1.2.val (p.2 / bohrRawRadius lam) +
         chebT α.1.2.val (p.1 / bohrRawRadius lam) * chebT α.1.1.val (p.2 / bohrRawRadius lam)) / 2 := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  have h1 := chebT_cont α.1.1.val
  have h2 := chebT_cont α.1.2.val
  fun_prop

theorem symPoly_cont (lam : ℝ) {j : ℕ} (s : SymPair j → ℝ) :
    Continuous (Function.uncurry (symPoly lam s)) := by
  have heq : Function.uncurry (symPoly lam s) =
      fun p : ℝ × ℝ => ∑ α : SymPair j, s α * symFeature lam α p.1 p.2 := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact continuous_finset_sum _ fun α _ =>
    continuous_const.mul (symFeature_cont lam α)

theorem symFeature_cos {lam : ℝ} (hl : 0 < lam) {j : ℕ} (α : SymPair j) (θ φ : ℝ) :
    symFeature lam α (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ) =
      (cos ((α.1.1.val : ℝ) * θ) * cos ((α.1.2.val : ℝ) * φ) +
       cos ((α.1.2.val : ℝ) * θ) * cos ((α.1.1.val : ℝ) * φ)) / 2 := by
  have ha : bohrRawRadius lam ≠ 0 := (radius_pos hl).ne'
  simp only [symFeature, mul_div_cancel_left₀ _ ha, chebT_cos]

theorem symFeature_abs_le_one {lam : ℝ} (hl : 0 < lam) {j : ℕ} (α : SymPair j)
    {x y : ℝ} (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam) :
    |symFeature lam α x y| ≤ 1 := by
  have ha := radius_pos hl
  have hx' : |x / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_one ha).mpr hx
  have hy' : |y / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_one ha).mpr hy
  dsimp only [symFeature]
  have h1 := chebT_abs_le_one α.1.1.val hx'
  have h2 := chebT_abs_le_one α.1.2.val hy'
  have h3 := chebT_abs_le_one α.1.2.val hx'
  have h4 := chebT_abs_le_one α.1.1.val hy'
  have hp1 : |chebT α.1.1.val (x / bohrRawRadius lam) * chebT α.1.2.val (y / bohrRawRadius lam)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) h2
  have hp2 : |chebT α.1.2.val (x / bohrRawRadius lam) * chebT α.1.1.val (y / bohrRawRadius lam)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h3 (abs_nonneg _) h4
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr ((abs_add_le _ _).trans (by linarith))

theorem card_symPair_le (j : ℕ) : (Fintype.card (SymPair j) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
  have hcard : Fintype.card (SymPair j) ≤ (j + 1) ^ 2 := by
    calc Fintype.card (SymPair j)
        ≤ Fintype.card (Fin (j + 1) × Fin (j + 1)) := Fintype.card_subtype_le _
      _ = (j + 1) ^ 2 := by simp [sq]
  exact_mod_cast hcard

theorem abs_sin_nat_mul_le (N : ℕ) (θ : ℝ) : |sin ((N : ℝ) * θ)| ≤ (N : ℝ) * |sin θ| := by
  induction N with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, sin_add]
    have h1 : |sin ((n : ℝ) * θ) * cos θ| ≤ (n : ℝ) * |sin θ| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans ih
    have h2 : |cos ((n : ℝ) * θ) * sin θ| ≤ |sin θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    calc |sin ((n : ℝ) * θ) * cos θ + cos ((n : ℝ) * θ) * sin θ|
        ≤ |sin ((n : ℝ) * θ) * cos θ| + |cos ((n : ℝ) * θ) * sin θ| := abs_add_le _ _
      _ ≤ (n : ℝ) * |sin θ| + |sin θ| := add_le_add h1 h2
      _ = ((n : ℝ) + 1) * |sin θ| := by ring

theorem dualCos_eq_mul_sin (N m : ℕ) (θ : ℝ) :
    dualCos N m θ = 2 * sin (((m + N : ℕ) : ℝ) * θ) * sin ((N : ℝ) * θ) := by
  unfold dualCos
  have h1 : cos ((m : ℝ) * θ) - cos (((m + 2 * N : ℕ) : ℝ) * θ) =
      -2 * sin (((m : ℝ) * θ + ((m + 2 * N : ℕ) : ℝ) * θ) / 2) *
        sin (((m : ℝ) * θ - ((m + 2 * N : ℕ) : ℝ) * θ) / 2) :=
    cos_sub_cos ((m : ℝ) * θ) (((m + 2 * N : ℕ) : ℝ) * θ)
  rw [h1]
  have ha : ((m : ℝ) * θ + ((m + 2 * N : ℕ) : ℝ) * θ) / 2 = ((m + N : ℕ) : ℝ) * θ := by
    push_cast; ring
  have hb : ((m : ℝ) * θ - ((m + 2 * N : ℕ) : ℝ) * θ) / 2 = -((N : ℝ) * θ) := by
    push_cast; ring
  rw [ha, hb, sin_neg]
  ring

theorem abs_dualCos_le (N m : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) π) :
    |dualCos N m θ| ≤ 2 * (N : ℝ) * sin θ := by
  rw [dualCos_eq_mul_sin]
  have hsn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |sin (((m + N : ℕ) : ℝ) * θ)| * |sin ((N : ℝ) * θ)|
      ≤ 2 * 1 * ((N : ℝ) * |sin θ|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by norm_num))
          (abs_sin_nat_mul_le N θ) (abs_nonneg _) (by norm_num)
    _ = 2 * (N : ℝ) * sin θ := by rw [abs_of_nonneg hsn]; ring

theorem integral_cos_int_mul_pi (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun t => sin ((k : ℝ) * t) / (k : ℝ)) (cos ((k : ℝ) * θ)) θ := fun θ _ => by
    have h1 := (hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
    have h2 := h1.div_const (k : ℝ)
    convert h2 using 1
    simp [mul_div_cancel_right₀ _ hk']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.sin_int_mul_pi]

theorem cos_orthog (p q : ℕ) :
    π⁻¹ * ∫ θ in (0 : ℝ)..π, cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ) =
      if p = q then (if p = 0 then 1 else 1 / 2) else 0 := by
  have hdecomp : ∀ θ : ℝ, cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ) =
      (cos ((((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * θ) +
       cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ)) / 2 := fun θ => by
    have h := cos_sub_cos ((p : ℝ) * θ) ((q : ℝ) * θ)
    have h2 : cos (((p : ℝ) * θ) + ((q : ℝ) * θ)) =
        cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ) - sin ((p : ℝ) * θ) * sin ((q : ℝ) * θ) :=
      cos_add _ _
    have h3 : cos (((p : ℝ) * θ) - ((q : ℝ) * θ)) =
        cos ((p : ℝ) * θ) * cos ((q : ℝ) * θ) + sin ((p : ℝ) * θ) * sin ((q : ℝ) * θ) :=
      cos_sub _ _
    have ha : (p : ℝ) * θ + (q : ℝ) * θ = (((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have hb : (p : ℝ) * θ - (q : ℝ) * θ = (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    rw [← ha, ← hb, h2, h3]
    ring
  simp_rw [hdecomp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  by_cases hpq : p = q
  · subst hpq
    have hsub : (p : ℤ) - (p : ℤ) = 0 := sub_self _
    rw [hsub]
    by_cases hp0 : p = 0
    · subst hp0
      simp only [Int.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one, ↓reduceIte]
      norm_num
    · have hadd : (p : ℤ) + (p : ℤ) ≠ 0 := by omega
      rw [integral_cos_int_mul_pi _ hadd]
      simp [hp0]
      field_simp [pi_ne_zero]
  · have hsub : (p : ℤ) - (q : ℤ) ≠ 0 := by omega
    have hadd : (p : ℤ) + (q : ℤ) ≠ 0 := by omega
    rw [integral_cos_int_mul_pi _ hadd, integral_cos_int_mul_pi _ hsub]
    simp [hpq]

theorem dualCos_orthog {j m r : ℕ} (hm : m ≤ j) (hr : r ≤ j) :
    π⁻¹ * ∫ θ in (0 : ℝ)..π, cos ((r : ℝ) * θ) * dualCos (j + 1) m θ =
      if r = m then (if m = 0 then 1 else 1 / 2) else 0 := by
  have hsub : ∀ θ, cos ((r : ℝ) * θ) * dualCos (j + 1) m θ =
      cos ((r : ℝ) * θ) * cos ((m : ℝ) * θ) -
      cos ((r : ℝ) * θ) * cos (((m + 2 * (j + 1) : ℕ) : ℝ) * θ) := fun θ => by
    unfold dualCos; ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    mul_sub, cos_orthog r m, cos_orthog r (m + 2 * (j + 1))]
  have hne : r ≠ m + 2 * (j + 1) := by omega
  simp [hne]
  by_cases hrm : r = m
  · subst hrm; simp
  · simp [hrm]

theorem dual_extract {lam : ℝ} (hl : 0 < lam) {j : ℕ} (s : SymPair j → ℝ) (α : SymPair j) :
    let w : ℕ → ℝ := fun k => if k = 0 then 1 else 1 / 2
    let c : ℝ := if α.1.1 = α.1.2 then w α.1.1.val * w α.1.2.val
                 else w α.1.1.val * w α.1.2.val / 2
    π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
      symPoly lam s (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ) *
        dualCos (j + 1) α.1.1.val θ * dualCos (j + 1) α.1.2.val φ) =
      c * s α := by
  intro w c
  let N := j + 1
  have hterm (β : SymPair j) :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
          dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) =
        s β * (
          ((if β.1.1.val = α.1.1.val then w α.1.1.val else 0) *
           (if β.1.2.val = α.1.2.val then w α.1.2.val else 0) +
           (if β.1.2.val = α.1.1.val then w α.1.1.val else 0) *
           (if β.1.1.val = α.1.2.val then w α.1.2.val else 0)) / 2) := by
    have hrew (θ φ : ℝ) :
        (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
          dualCos N α.1.1.val θ * dualCos N α.1.2.val φ =
        (s β / 2) * (cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (cos ((β.1.2.val : ℝ) * φ) * dualCos N α.1.2.val φ) +
        (s β / 2) * (cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (cos ((β.1.1.val : ℝ) * φ) * dualCos N α.1.2.val φ) := by
      rw [symFeature_cos hl β θ φ]; ring
    simp_rw [hrew]
    have hinner (θ : ℝ) :
        π⁻¹ * ∫ φ in (0 : ℝ)..π,
          ((s β / 2) * (cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
            (cos ((β.1.2.val : ℝ) * φ) * dualCos N α.1.2.val φ) +
          (s β / 2) * (cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
            (cos ((β.1.1.val : ℝ) * φ) * dualCos N α.1.2.val φ)) =
        (s β / 2) * (cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (if β.1.2.val = α.1.2.val then w α.1.2.val else 0) +
        (s β / 2) * (cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (if β.1.1.val = α.1.2.val then w α.1.2.val else 0) := by
      have hc1 : IntervalIntegrable (fun φ => (s β / 2) * (cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (cos ((β.1.2.val : ℝ) * φ) * dualCos N α.1.2.val φ)) volume 0 π :=
        Continuous.intervalIntegrable (by unfold dualCos; fun_prop) _ _
      have hc2 : IntervalIntegrable (fun φ => (s β / 2) * (cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
          (cos ((β.1.1.val : ℝ) * φ) * dualCos N α.1.2.val φ)) volume 0 π :=
        Continuous.intervalIntegrable (by unfold dualCos; fun_prop) _ _
      rw [intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1 := dualCos_orthog (j := j) (Nat.lt_succ_iff.mp α.1.2.isLt)
        (Nat.lt_succ_iff.mp β.1.2.isLt)
      have h2 := dualCos_orthog (j := j) (Nat.lt_succ_iff.mp α.1.2.isLt)
        (Nat.lt_succ_iff.mp β.1.1.isLt)
      simp only [N, w] at h1 h2 ⊢
      have hm1 : π⁻¹ * ((s β / 2 * (cos ((β.1.1.val : ℝ) * θ) * dualCos (j + 1) α.1.1.val θ) *
            ∫ (φ : ℝ) in (0 : ℝ)..π, cos ((β.1.2.val : ℝ) * φ) * dualCos (j + 1) α.1.2.val φ) +
          (s β / 2 * (cos ((β.1.2.val : ℝ) * θ) * dualCos (j + 1) α.1.1.val θ) *
            ∫ (φ : ℝ) in (0 : ℝ)..π, cos ((β.1.1.val : ℝ) * φ) * dualCos (j + 1) α.1.2.val φ)) =
          s β / 2 * (cos ((β.1.1.val : ℝ) * θ) * dualCos (j + 1) α.1.1.val θ) *
            (π⁻¹ * ∫ (φ : ℝ) in (0 : ℝ)..π, cos ((β.1.2.val : ℝ) * φ) * dualCos (j + 1) α.1.2.val φ) +
          s β / 2 * (cos ((β.1.2.val : ℝ) * θ) * dualCos (j + 1) α.1.1.val θ) *
            (π⁻¹ * ∫ (φ : ℝ) in (0 : ℝ)..π, cos ((β.1.1.val : ℝ) * φ) * dualCos (j + 1) α.1.2.val φ) := by
        ring
      rw [hm1, h1, h2]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by unfold dualCos; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold dualCos; fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      mul_add]
    have h3 := dualCos_orthog (j := j) (Nat.lt_succ_iff.mp α.1.1.isLt)
      (Nat.lt_succ_iff.mp β.1.1.isLt)
    have h4 := dualCos_orthog (j := j) (Nat.lt_succ_iff.mp α.1.1.isLt)
      (Nat.lt_succ_iff.mp β.1.2.isLt)
    have h3' : π⁻¹ * (s β / 2 * (∫ θ in (0 : ℝ)..π, cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
        (if β.1.2.val = α.1.2.val then w α.1.2.val else 0)) =
        (s β / 2) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, cos ((β.1.1.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
        (if β.1.2.val = α.1.2.val then w α.1.2.val else 0) := by ring
    have h4' : π⁻¹ * (s β / 2 * (∫ θ in (0 : ℝ)..π, cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
        (if β.1.1.val = α.1.2.val then w α.1.2.val else 0)) =
        (s β / 2) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, cos ((β.1.2.val : ℝ) * θ) * dualCos N α.1.1.val θ) *
        (if β.1.1.val = α.1.2.val then w α.1.2.val else 0) := by ring
    rw [h3', h4']
    simp only [N, w] at h3 h4 ⊢
    rw [h3, h4]
    ring
  have hsum :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        symPoly lam s (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ) *
          dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) =
      ∑ β : SymPair j, π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
          dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) := by
    have h1 (θ φ : ℝ) :
        symPoly lam s (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ) *
          dualCos N α.1.1.val θ * dualCos N α.1.2.val φ =
        ∑ β : SymPair j,
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ := by
      unfold symPoly
      rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [h1]
    have h2 (θ : ℝ) :
        π⁻¹ * ∫ φ in (0 : ℝ)..π, (∑ β : SymPair j,
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) =
        ∑ β : SymPair j, π⁻¹ * ∫ φ in (0 : ℝ)..π,
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ := by
      have hterm_int (β : SymPair j) : IntervalIntegrable (fun φ =>
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) volume 0 π := by
        refine Continuous.intervalIntegrable ?_ _ _
        have hp : Continuous (fun φ => symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) :=
          (symFeature_cont lam β).comp (continuous_const.prodMk (continuous_const.mul continuous_cos))
        have hc2 : Continuous (fun φ => dualCos N α.1.2.val φ) := by
          unfold dualCos
          exact (continuous_cos.comp (continuous_const.mul continuous_id)).sub
            (continuous_cos.comp (continuous_const.mul continuous_id))
        exact (((continuous_const.mul hp).mul continuous_const).mul hc2)
      rw [intervalIntegral.integral_finset_sum fun β _ => hterm_int β, Finset.mul_sum]
    simp_rw [h2]
    have hc_fn (β : SymPair j) :
        Continuous (fun θ => ∫ φ in (0 : ℝ)..π,
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      have hf := symFeature_cont lam β
      have hp : Continuous (fun p : ℝ × ℝ =>
          symFeature lam β (bohrRawRadius lam * cos p.1) (bohrRawRadius lam * cos p.2)) :=
        hf.comp (Continuous.prodMk
          (continuous_const.mul (continuous_cos.comp continuous_fst))
          (continuous_const.mul (continuous_cos.comp continuous_snd)))
      have hc1 : Continuous (fun p : ℝ × ℝ => dualCos N α.1.1.val p.1) := by
        unfold dualCos
        exact (continuous_cos.comp (continuous_const.mul continuous_fst)).sub
          (continuous_cos.comp (continuous_const.mul continuous_fst))
      have hc2 : Continuous (fun p : ℝ × ℝ => dualCos N α.1.2.val p.2) := by
        unfold dualCos
        exact (continuous_cos.comp (continuous_const.mul continuous_snd)).sub
          (continuous_cos.comp (continuous_const.mul continuous_snd))
      exact ((continuous_const.mul hp).mul hc1).mul hc2
    have houter_int (β : SymPair j) :
        IntervalIntegrable (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π,
          (s β * symFeature lam β (bohrRawRadius lam * cos θ) (bohrRawRadius lam * cos φ)) *
            dualCos N α.1.1.val θ * dualCos N α.1.2.val φ) volume 0 π :=
      (continuous_const.mul (hc_fn β)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finset_sum fun β _ => houter_int β, Finset.mul_sum]
  rw [hsum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single α]
  · by_cases hdiag : α.1.1 = α.1.2
    · simp only [c, hdiag, if_true]; ring
    · have hne : ¬(α.1.2.val = α.1.1.val ∧ α.1.1.val = α.1.2.val) := fun ⟨h1, _⟩ =>
        hdiag (Fin.ext h1.symm)
      have hne1 : α.1.2.val ≠ α.1.1.val := fun h1 => hdiag (Fin.ext h1.symm)
      simp only [c, hdiag, hne1, if_false, if_true, zero_mul, add_zero]; ring
  · intro β _ hβα
    have h1 : ¬(β.1.1.val = α.1.1.val ∧ β.1.2.val = α.1.2.val) := by
      intro ⟨h1, h2⟩
      exact hβα (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    have h2 : ¬(β.1.2.val = α.1.1.val ∧ β.1.1.val = α.1.2.val) := by
      intro ⟨h1', h2'⟩
      have heq1 : β.1.1.val = α.1.1.val := by have := β.2; have := α.2; omega
      have heq2 : β.1.2.val = α.1.2.val := by have := β.2; have := α.2; omega
      exact hβα (Subtype.ext (Prod.ext (Fin.ext heq1) (Fin.ext heq2)))
    have ht1 : (if β.1.1.val = α.1.1.val then w α.1.1.val else 0) *
        (if β.1.2.val = α.1.2.val then w α.1.2.val else 0) = 0 := by
      by_cases ha : β.1.1.val = α.1.1.val
      · have hb : β.1.2.val ≠ α.1.2.val := fun hb => h1 ⟨ha, hb⟩
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
    have ht2 : (if β.1.2.val = α.1.1.val then w α.1.1.val else 0) *
        (if β.1.1.val = α.1.2.val then w α.1.2.val else 0) = 0 := by
      by_cases ha : β.1.2.val = α.1.1.val
      · have hb : β.1.1.val ≠ α.1.2.val := fun hb => h2 ⟨ha, hb⟩
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
    rw [ht1, ht2]; ring
  · intro h; exact absurd (Finset.mem_univ α) h

theorem patchK_cont_uncurry {lam : ℝ} (hl : 0 < lam) :
    Continuous (fun p : ℝ × ℝ => patchK lam (window lam) p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => patchK lam (window lam) p.1 p.2) =
      Function.uncurry (patchK lam (window lam)) := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact (patch_smooth hl).continuous

theorem patchK_cont_right {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    Continuous (fun y => patchK lam (window lam) x y) := by
  have heq : (fun y => patchK lam (window lam) x y) =
      (Function.uncurry (patchK lam (window lam))) ∘ (fun y => (x, y)) := by
    ext y; rfl
  rw [heq]
  exact (patch_smooth hl).continuous.comp (continuous_const.prodMk continuous_id)

theorem patchK_cont_left {lam : ℝ} (hl : 0 < lam) (y : ℝ) :
    Continuous (fun x => patchK lam (window lam) x y) := by
  have heq : (fun x => patchK lam (window lam) x y) =
      (Function.uncurry (patchK lam (window lam))) ∘ (fun x => (x, y)) := by
    ext x; rfl
  rw [heq]
  exact (patch_smooth hl).continuous.comp (continuous_id.prodMk continuous_const)

theorem symPoly_cont_uncurry (lam : ℝ) {j : ℕ} (s : SymPair j → ℝ) :
    Continuous (fun p : ℝ × ℝ => symPoly lam s p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => symPoly lam s p.1 p.2) =
      Function.uncurry (symPoly lam s) := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact symPoly_cont lam s

theorem symPoly_cont_right (lam : ℝ) {j : ℕ} (s : SymPair j → ℝ) (x : ℝ) :
    Continuous (fun y => symPoly lam s x y) := by
  have heq : (fun y => symPoly lam s x y) =
      (Function.uncurry (symPoly lam s)) ∘ (fun y => (x, y)) := by
    ext y; rfl
  rw [heq]
  exact (symPoly_cont lam s).comp (continuous_const.prodMk continuous_id)

theorem kernel_floor {lam : ℝ} (hl : 0 < lam) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, |x| ≤ bohrRawRadius lam → ∀ y, |y| ≤ bohrRawRadius lam →
      k ≤ bohrMehlerKernel lam x y := by
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  have h01 : |(0 : ℝ) / a| ≤ 1 := by simp
  have hK0 : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl h01 h01
  refine ⟨bohrMehlerKernel lam 0 0 * exp (-(4 * bohrMehlerLogPrice lam)), by positivity,
    fun x hx y hy => ?_⟩
  have hx1 : |x / a| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx
  have hy1 : |y / a| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy
  have hKxy : 0 < bohrMehlerKernel lam x y := bohr_mehler_kernel_pos hl hx1 hy1
  have hser := bohr_mehler_log_ratio_series hl h01 h01 hx1 hy1
  have hcoeff_nn (k : ℕ) : 0 ≤ bohrMehlerLogCoeff lam k := by
    have hq₀ : 0 ≤ canonicalHeatQ lam := (exp_pos _).le
    have hq₁ : canonicalHeatQ lam < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
    have hden : 0 < 1 - canonicalHeatQ lam ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k))
    unfold bohrMehlerLogCoeff
    positivity
  have hbound : (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam 0 0 / bohrMehlerKernel lam x y) ≤
      2 * bohrMehlerLogPrice lam := by
    rw [← hser.tsum_eq, (show (2 : ℝ) * bohrMehlerLogPrice lam = ∑' k : ℕ, 2 * bohrMehlerLogCoeff lam k
      from by unfold bohrMehlerLogPrice; rw [tsum_mul_left])]
    refine hser.summable.tsum_le_tsum (fun k => ?_) ((bohr_mehler_log_price_summable hl).mul_left 2)
    have h1 := abs_eval_T_real_le_one ((k : ℤ) + 1) h01
    have h2 := abs_eval_T_real_le_one ((k : ℤ) + 1) hx1
    have h3 := abs_eval_T_real_le_one ((k : ℤ) + 1) hy1
    have hdiff :
        (T ℝ ((k : ℤ) + 1)).eval (0 / a) * (T ℝ ((k : ℤ) + 1)).eval (0 / a) -
        (T ℝ ((k : ℤ) + 1)).eval (x / a) * (T ℝ ((k : ℤ) + 1)).eval (y / a) ≤ 2 := by
      have ha1 : |(T ℝ ((k : ℤ) + 1)).eval (0 / a) * (T ℝ ((k : ℤ) + 1)).eval (0 / a)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h1
      have ha2 : |(T ℝ ((k : ℤ) + 1)).eval (x / a) * (T ℝ ((k : ℤ) + 1)).eval (y / a)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h2 (abs_nonneg _) h3
      linarith [(abs_le.mp ha1).2, (abs_le.mp ha2).1]
    rw [mul_comm (2 : ℝ) (bohrMehlerLogCoeff lam k)]
    exact mul_le_mul_of_nonneg_left hdiff (hcoeff_nn k)
  have hlog : Real.log (bohrMehlerKernel lam 0 0 / bohrMehlerKernel lam x y) ≤
      4 * bohrMehlerLogPrice lam := by linarith
  have hdiv : bohrMehlerKernel lam 0 0 / bohrMehlerKernel lam x y ≤ exp (4 * bohrMehlerLogPrice lam) :=
    (Real.log_le_iff_le_exp (div_pos hK0 hKxy)).mp hlog
  rw [div_le_iff₀ hKxy, mul_comm (exp _)] at hdiv
  calc bohrMehlerKernel lam 0 0 * exp (-(4 * bohrMehlerLogPrice lam))
      ≤ (bohrMehlerKernel lam x y * exp (4 * bohrMehlerLogPrice lam)) *
          exp (-(4 * bohrMehlerLogPrice lam)) :=
        mul_le_mul_of_nonneg_right hdiv (exp_pos _).le
    _ = bohrMehlerKernel lam x y := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem native_continuous_integrable {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (qLaw hl : Measure ℝ) := by
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [q_band hl] with x hx
  exact hC x hx

theorem nativeGram_symm {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    Matrix.IsSymm (nativeGram hl j) := by
  ext α β
  simp only [Matrix.transpose_apply, nativeGram]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  ring

theorem nativeGram_quad {lam : ℝ} (hl : 0 < lam) (j : ℕ) (s : SymPair j → ℝ) :
    ∑ α, ∑ β, s α * nativeGram hl j α β * s β =
    ∫ x, ∫ y, bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  have hle : bohrRawRadius lam ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  have hpatch_eq : ∀ x, |x| ≤ bohrRawRadius lam → ∀ y, |y| ≤ bohrRawRadius lam →
      bohrMehlerKernel lam x y = patchK lam (window lam) x y := fun x hx y hy =>
    (patch_matches hl (hx.trans hle) (hy.trans hle)).symm
  have hgram_eq (α β : SymPair j) :
      nativeGram hl j α β =
      ∫ x, ∫ y, patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    unfold nativeGram
    refine integral_congr_ae ((q_band hl).mono fun x hx => integral_congr_ae ((q_band hl).mono fun y hy => ?_))
    dsimp only
    rw [hpatch_eq x (abs_le.mpr hx) y (abs_le.mpr hy)]
  have hcont_term (α β : SymPair j) :
      Continuous (fun p : ℝ × ℝ =>
        patchK lam (window lam) p.1 p.2 * symFeature lam α p.1 p.2 * symFeature lam β p.1 p.2) :=
    ((patchK_cont_uncurry hl).mul (symFeature_cont lam α)).mul (symFeature_cont lam β)
  have hcont_inner (α β : SymPair j) :
      Continuous (fun x => ∫ y,
        patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
        ∂(qLaw hl : Measure ℝ)) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun y =>
        let R := max (|x₀| + 1) (bohrRawRadius lam)
        sSup ((fun p : ℝ × ℝ => ‖patchK lam (window lam) p.1 p.2 *
          symFeature lam α p.1 p.2 * symFeature lam β p.1 p.2‖) ''
          (Icc (-R) R ×ˢ Icc (-R) R))) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((hcont_term α β).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun x hx => ?_⟩
      filter_upwards [q_band hl] with y hy
      let R := max (|x₀| + 1) (bohrRawRadius lam)
      have hcompR : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
      have hxR : x ∈ Icc (-R) R := by
        rw [Real.dist_eq] at hx
        have hax : |x| ≤ |x₀| + 1 := by
          have := abs_sub_abs_le_abs_sub x x₀
          linarith
        exact abs_le.mp (hax.trans (le_max_left _ _))
      have hyR : y ∈ Icc (-R) R := abs_le.mp ((abs_le.mpr hy).trans (le_max_right _ _))
      exact le_csSup (hcompR.image (hcont_term α β).norm).bddAbove ⟨(x, y), ⟨hxR, hyR⟩, rfl⟩
    · exact integrable_const _
    · exact ae_of_all _ fun y => ((hcont_term α β).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hquad_patch :
      ∑ α, ∑ β, s α * nativeGram hl j α β * s β =
      ∫ x, ∫ y, patchK lam (window lam) x y * (symPoly lam s x y) ^ 2
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    simp_rw [hgram_eq]
    have hpull (α β : SymPair j) :
        s α * (∫ x, ∫ y, patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) * s β =
        ∫ x, ∫ y, (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y
          ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
      rw [mul_comm _ (s β), ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    simp_rw [hpull]
    have hint_x (α β : SymPair j) :
        Integrable (fun x => ∫ y,
          (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
      have heq : (fun x => ∫ y,
          (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ)) =
          fun x => (s α * s β) * ∫ y,
            patchK lam (window lam) x y * symFeature lam α x y * symFeature lam β x y
            ∂(qLaw hl : Measure ℝ) := by
        funext x
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        ring
      rw [heq]
      exact (native_continuous_integrable hl (hcont_inner α β)).const_mul _
    have hint_y (α β : SymPair j) (x : ℝ) :
        Integrable (fun y =>
          (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y) (qLaw hl : Measure ℝ) :=
      native_continuous_integrable hl (by
        have h1 : Continuous (fun y => symFeature lam α x y) :=
          (symFeature_cont lam α).comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun y => symFeature lam β x y) :=
          (symFeature_cont lam β).comp (continuous_const.prodMk continuous_id)
        have h3 : Continuous (fun y => patchK lam (window lam) x y) :=
          patchK_cont_right hl x
        exact ((continuous_const.mul h1).mul (continuous_const.mul h2)).mul h3)
    have hsum1 : ∀ α : SymPair j,
        ∑ β : SymPair j, (∫ x, ∫ y, (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) =
        ∫ x, ∑ β : SymPair j, ∫ y, (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
            patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := fun α =>
      (integral_finset_sum _ fun β _ => hint_x α β).symm
    simp_rw [hsum1]
    rw [← integral_finset_sum _ fun α _ =>
      integrable_finset_sum _ fun β _ => hint_x α β]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hsum2 : ∀ α : SymPair j,
        (∑ β : SymPair j, ∫ y, (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
          patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ)) =
        ∫ y, ∑ β : SymPair j, (s α * symFeature lam α x y) * (s β * symFeature lam β x y) *
          patchK lam (window lam) x y ∂(qLaw hl : Measure ℝ) := fun α =>
      (integral_finset_sum _ fun β _ => hint_y α β x).symm
    simp_rw [hsum2]
    rw [← integral_finset_sum _ fun α _ =>
      integrable_finset_sum _ fun β _ => hint_y α β x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [symPoly]
    calc ∑ i : SymPair j, ∑ i_1 : SymPair j,
          (s i * symFeature lam i x y) * (s i_1 * symFeature lam i_1 x y) *
            patchK lam (window lam) x y
        = patchK lam (window lam) x y *
            ∑ i : SymPair j, ∑ i_1 : SymPair j,
              (s i * symFeature lam i x y) * (s i_1 * symFeature lam i_1 x y) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i_1 _ => by ring
      _ = patchK lam (window lam) x y * (∑ α : SymPair j, s α * symFeature lam α x y) ^ 2 := by
            congr 1; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  rw [hquad_patch]
  refine integral_congr_ae ((q_band hl).mono fun x hx => integral_congr_ae ((q_band hl).mono fun y hy => ?_))
  dsimp only
  rw [hpatch_eq x (abs_le.mpr hx) y (abs_le.mpr hy)]

theorem angle_cs (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) :
    (π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|)) ^ 2 ≤
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (g θ φ) ^ 2) := by
  let u := π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|)
  let V := π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (g θ φ) ^ 2)
  have hcont_abs : Continuous (fun p : ℝ × ℝ => |g p.1 p.2|) := hg.abs
  have hcont_sq : Continuous (fun p : ℝ × ℝ => (g p.1 p.2) ^ 2) := hg.pow 2
  have hinner_nn (θ : ℝ) :
      0 ≤ π⁻¹ * ∫ φ in (0 : ℝ)..π, (|g θ φ| - u) ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg pi_pos.le fun φ _ => sq_nonneg _
  have houter_nn : 0 ≤ π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (|g θ φ| - u) ^ 2) := by
    refine mul_nonneg (inv_nonneg.mpr pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg pi_pos.le fun θ _ => hinner_nn θ
  have hexpand : ∀ θ φ, (|g θ φ| - u) ^ 2 = (g θ φ) ^ 2 - 2 * u * |g θ φ| + u ^ 2 := fun θ φ => by
    have := sq_abs (g θ φ)
    linarith [show (|g θ φ| - u) ^ 2 = |g θ φ| ^ 2 - 2 * u * |g θ φ| + u ^ 2 by ring]
  have hinner_eval (θ : ℝ) :
      π⁻¹ * ∫ φ in (0 : ℝ)..π, (|g θ φ| - u) ^ 2 =
      (π⁻¹ * ∫ φ in (0 : ℝ)..π, (g θ φ) ^ 2) -
      2 * u * (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|) + u ^ 2 := by
    simp_rw [hexpand]
    have hc1 : IntervalIntegrable (fun φ => (g θ φ) ^ 2) volume 0 π :=
      Continuous.intervalIntegrable (hcont_sq.comp (continuous_const.prodMk continuous_id)) _ _
    have hc2 : IntervalIntegrable (fun φ => 2 * u * |g θ φ|) volume 0 π :=
      Continuous.intervalIntegrable (continuous_const.mul (hcont_abs.comp (continuous_const.prodMk continuous_id))) _ _
    have hc3 : IntervalIntegrable (fun _ => u ^ 2) volume 0 π := intervalIntegrable_const
    rw [intervalIntegral.integral_add (hc1.sub hc2) hc3,
      intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [pi_ne_zero]
  have houter_eval :
      π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (|g θ φ| - u) ^ 2) = V - u ^ 2 := by
    simp_rw [hinner_eval]
    have hci1 : Continuous (fun θ => π⁻¹ * ∫ φ in (0 : ℝ)..π, (g θ φ) ^ 2) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_sq _ _)
    have hci2 : Continuous (fun θ => 2 * u * (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|)) :=
      continuous_const.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_abs _ _))
    rw [intervalIntegral.integral_add ((hci1.sub hci2).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpull2 : (∫ (x : ℝ) in (0 : ℝ)..π, 2 * u * (π⁻¹ * ∫ (φ : ℝ) in (0 : ℝ)..π, |g x φ|)) =
        2 * u * (∫ (x : ℝ) in (0 : ℝ)..π, π⁻¹ * ∫ (φ : ℝ) in (0 : ℝ)..π, |g x φ|) :=
      intervalIntegral.integral_const_mul _ _
    have hpull1' : π⁻¹ * (∫ (x : ℝ) in (0 : ℝ)..π, ∫ (φ : ℝ) in (0 : ℝ)..π, (g x φ) ^ 2) = π * V := by
      unfold V
      rw [← intervalIntegral.integral_const_mul]
      field_simp [pi_ne_zero]
    have hpull2' : (∫ (x : ℝ) in (0 : ℝ)..π, 2 * u * (π⁻¹ * ∫ (φ : ℝ) in (0 : ℝ)..π, |g x φ|)) =
        2 * u * (π * u) := by
      rw [hpull2]; unfold u; field_simp [pi_ne_zero]
    rw [hpull1', hpull2']
    have hfin : π⁻¹ * (π * V - 2 * u * (π * u) + π * u ^ 2) = V - u ^ 2 := by
      field_simp [pi_ne_zero]
      ring
    exact hfin
  linarith [houter_nn, houter_eval]

theorem gram_coercivity {lam : ℝ} (hl : 0 < lam) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (j : ℕ) (s : SymPair j → ℝ) (α : SymPair j),
      0 ≤ ∑ β, ∑ γ, s β * nativeGram hl j β γ * s γ ∧
      |s α| ≤ K₀ * ((j + 1 : ℕ) : ℝ) ^ 2 * √(∑ β, ∑ γ, s β * nativeGram hl j β γ * s γ) := by
  obtain ⟨m, hm, hprof⟩ := profile_minimum hl
  obtain ⟨k, hk, hker⟩ := kernel_floor hl
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  let hstar := a ^ 2 * m / 2
  have hhstar : 0 < hstar := by unfold hstar; positivity
  refine ⟨32 / (hstar * √k), by positivity, fun j s α => ?_⟩
  let E := ∑ β, ∑ γ, s β * nativeGram hl j β γ * s γ
  have hEeq : E = ∫ x, ∫ y, bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := nativeGram_quad hl j s
  have hle : bohrRawRadius lam ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  have hEnn : 0 ≤ E := by
    rw [hEeq]
    refine integral_nonneg_of_ae ((q_band hl).mono fun x hx =>
      integral_nonneg_of_ae ((q_band hl).mono fun y hy => ?_))
    exact mul_nonneg (hk.le.trans (hker x (abs_le.mpr hx) y (abs_le.mpr hy))) (sq_nonneg _)
  refine ⟨hEnn, ?_⟩
  let g (θ φ : ℝ) := symPoly lam s (a * cos θ) (a * cos φ) * sin θ * sin φ
  have hg_cont : Continuous (Function.uncurry g) := by
    have hsp : Continuous (fun p : ℝ × ℝ => symPoly lam s (a * cos p.1) (a * cos p.2)) :=
      (symPoly_cont lam s).comp
        (Continuous.prodMk
          (continuous_const.mul (continuous_cos.comp continuous_fst))
          (continuous_const.mul (continuous_cos.comp continuous_snd)))
    exact (hsp.mul (continuous_sin.comp continuous_fst)).mul (continuous_sin.comp continuous_snd)
  let V := π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, (g θ φ) ^ 2)
  have hVnn : 0 ≤ V := mul_nonneg (inv_nonneg.mpr pi_pos.le)
    (intervalIntegral.integral_nonneg pi_pos.le fun θ _ =>
      mul_nonneg (inv_nonneg.mpr pi_pos.le)
        (intervalIntegral.integral_nonneg pi_pos.le fun φ _ => sq_nonneg _))
  -- Lower bound E by k * hstar^2 * V
  have hE_ge : k * hstar ^ 2 * V ≤ E := by
    have hinner_ge (x : ℝ) (hx : |x| ≤ a) :
        k * hstar * (π⁻¹ * ∫ φ in (0 : ℝ)..π, (symPoly lam s x (a * cos φ)) ^ 2 * sin φ ^ 2) ≤
        ∫ y, bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2 ∂(qLaw hl : Measure ℝ) := by
      have h1 : ∫ y, k * (symPoly lam s x y) ^ 2 ∂(qLaw hl : Measure ℝ) ≤
          ∫ y, bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2 ∂(qLaw hl : Measure ℝ) := by
        have hint1 : Integrable (fun y => k * (symPoly lam s x y) ^ 2) (qLaw hl : Measure ℝ) :=
          native_continuous_integrable hl (continuous_const.mul ((symPoly_cont_right lam s x).pow 2))
        have hint2 : Integrable (fun y => bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2)
            (qLaw hl : Measure ℝ) := by
          refine (native_continuous_integrable hl
            (show Continuous (fun y => patchK lam (window lam) x y * (symPoly lam s x y) ^ 2) from
              (patchK_cont_right hl x).mul ((symPoly_cont_right lam s x).pow 2))).congr
            ((q_band hl).mono fun y hy => ?_)
          dsimp only
          rw [patch_matches hl (hx.trans hle) ((abs_le.mpr hy).trans hle)]
        exact integral_mono_ae hint1 hint2 ((q_band hl).mono fun y hy =>
          mul_le_mul_of_nonneg_right (hker x hx y (abs_le.mpr hy)) (sq_nonneg _))
      have hcont_y (x : ℝ) : Continuous (fun φ =>
          (symPoly lam s x (a * cos φ)) ^ 2 *
            ((a ^ 2 - (a * cos φ) ^ 2) * bohrRawQProfile lam (a * cos φ) / 2)) := by
        have hsp : Continuous (fun φ => symPoly lam s x (a * cos φ)) :=
          (symPoly_cont_right lam s x).comp (continuous_const.mul continuous_cos)
        have hpr : Continuous (fun φ => bohrRawQProfile lam (a * cos φ)) :=
          (bohr_raw_q_profile_smooth hl).continuous.comp (continuous_const.mul continuous_cos)
        exact (hsp.pow 2).mul (((continuous_const.sub ((continuous_const.mul continuous_cos).pow 2)).mul hpr).div_const 2)
      have h2 : ∫ y, k * (symPoly lam s x y) ^ 2 ∂(qLaw hl : Measure ℝ) =
          k * (π⁻¹ * ∫ φ in (0 : ℝ)..π,
            (symPoly lam s x (a * cos φ)) ^ 2 *
              ((a ^ 2 - (a * cos φ) ^ 2) * bohrRawQProfile lam (a * cos φ) / 2)) := by
        have hcont_arc0 : Continuous (fun y => symPoly lam s x y ^ 2 * H a (bohrRawQProfile lam) y / 2) := by
          have hsp : Continuous (fun y => symPoly lam s x y ^ 2) := (symPoly_cont_right lam s x).pow 2
          have hpr : Continuous (bohrRawQProfile lam) := (bohr_raw_q_profile_smooth hl).continuous
          unfold H W
          exact (hsp.mul ((continuous_const.sub (continuous_pow 2)).mul hpr)).div_const 2
        rw [integral_const_mul, arc_expectation hl ((symPoly_cont_right lam s x).pow 2),
          arc_eval a hcont_arc0]
        congr 2
        refine intervalIntegral.integral_congr fun φ _ => ?_
        unfold H W; ring
      refine le_trans ?_ h1
      rw [h2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      rw [← mul_assoc, mul_comm hstar, mul_assoc, ← intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
      have hcont_left0 : Continuous (fun φ => hstar * (symPoly lam s x (a * cos φ) ^ 2 * sin φ ^ 2)) := by
        have hsp : Continuous (fun φ => symPoly lam s x (a * cos φ) ^ 2) :=
          ((symPoly_cont_right lam s x).comp (continuous_const.mul continuous_cos)).pow 2
        exact continuous_const.mul (hsp.mul (continuous_sin.pow 2))
      refine intervalIntegral.integral_mono_on pi_pos.le
        (Continuous.intervalIntegrable hcont_left0 _ _)
        (Continuous.intervalIntegrable (hcont_y x) _ _) fun φ _ => ?_
      have hsin2 : a ^ 2 - (a * cos φ) ^ 2 = a ^ 2 * sin φ ^ 2 := by
        linear_combination -(a ^ 2) * sin_sq_add_cos_sq φ
      have hpr_ge : m ≤ bohrRawQProfile lam (a * cos φ) := hprof _ (by
        rw [abs_mul, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le (abs_cos_le_one φ))
      rw [hsin2]
      have heq1 : hstar * ((symPoly lam s x (a * cos φ)) ^ 2 * sin φ ^ 2) =
          (symPoly lam s x (a * cos φ)) ^ 2 * (a ^ 2 * sin φ ^ 2 * m / 2) := by
        unfold hstar; ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_ge (by positivity)) (by norm_num))
        (sq_nonneg _)
    -- Now integrate over x with qLaw hl
    let F (x : ℝ) := π⁻¹ * ∫ φ in (0 : ℝ)..π, (symPoly lam s x (a * cos φ)) ^ 2 * sin φ ^ 2
    have hF_cont : Continuous F := by
      unfold F
      refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have ha_cos : Continuous (fun p : ℝ × ℝ => a * cos p.2) :=
        continuous_const.mul (continuous_cos.comp continuous_snd)
      have hsp : Continuous (fun p : ℝ × ℝ => symPoly lam s p.1 (a * cos p.2)) :=
        (symPoly_cont_uncurry lam s).comp (continuous_fst.prodMk ha_cos)
      exact (hsp.pow 2).mul ((continuous_sin.comp continuous_snd).pow 2)
    have houter1 : k * hstar * (∫ x, F x ∂(qLaw hl : Measure ℝ)) ≤ E := by
      rw [hEeq, ← integral_const_mul]
      have hint1 : Integrable (fun x => k * hstar * F x) (qLaw hl : Measure ℝ) :=
        (native_continuous_integrable hl hF_cont).const_mul _
      have hint2 : Integrable (fun x => ∫ y, bohrMehlerKernel lam x y * (symPoly lam s x y) ^ 2
          ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
        have hcont_y : Continuous (fun p : ℝ × ℝ =>
            patchK lam (window lam) p.1 p.2 * (symPoly lam s p.1 p.2) ^ 2) :=
          (patchK_cont_uncurry hl).mul ((symPoly_cont_uncurry lam s).pow 2)
        have hcont_outer : Continuous (fun x => ∫ y,
            patchK lam (window lam) x y * (symPoly lam s x y) ^ 2 ∂(qLaw hl : Measure ℝ)) := by
          refine continuous_iff_continuousAt.mpr fun x₀ => ?_
          refine continuousAt_of_dominated (bound := fun y =>
              let R := max (|x₀| + 1) (bohrRawRadius lam)
              sSup ((fun p : ℝ × ℝ => ‖patchK lam (window lam) p.1 p.2 * (symPoly lam s p.1 p.2) ^ 2‖) ''
                (Icc (-R) R ×ˢ Icc (-R) R))) ?_ ?_ ?_ ?_
          · exact Filter.Eventually.of_forall fun x =>
              (hcont_y.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun x hx => ?_⟩
            filter_upwards [q_band hl] with y hy
            let R := max (|x₀| + 1) (bohrRawRadius lam)
            have hcompR : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
            have hxR : x ∈ Icc (-R) R := by
              rw [Real.dist_eq] at hx
              exact abs_le.mp ((by have := abs_sub_abs_le_abs_sub x x₀; linarith : |x| ≤ |x₀| + 1).trans
                (le_max_left _ _))
            have hyR : y ∈ Icc (-R) R := abs_le.mp ((abs_le.mpr hy).trans (le_max_right _ _))
            exact le_csSup (hcompR.image hcont_y.norm).bddAbove ⟨(x, y), ⟨hxR, hyR⟩, rfl⟩
          · exact integrable_const _
          · exact ae_of_all _ fun y => (hcont_y.comp (continuous_id.prodMk continuous_const)).continuousAt
        refine (native_continuous_integrable hl hcont_outer).congr ((q_band hl).mono fun x hx => ?_)
        refine integral_congr_ae ((q_band hl).mono fun y hy => ?_)
        dsimp only
        rw [patch_matches hl ((abs_le.mpr hx).trans hle) ((abs_le.mpr hy).trans hle)]
      exact integral_mono_ae hint1 hint2 ((q_band hl).mono fun x hx => hinner_ge x (abs_le.mpr hx))
    have houter2 : hstar * V ≤ ∫ x, F x ∂(qLaw hl : Measure ℝ) := by
      have hcont_arc : Continuous (fun x => F x * H a (bohrRawQProfile lam) x / 2) := by
        unfold H W
        exact (hF_cont.mul ((continuous_const.sub (continuous_pow 2)).mul
          (bohr_raw_q_profile_smooth hl).continuous)).div_const 2
      rw [arc_expectation hl hF_cont, arc_eval a hcont_arc]
      have hVeq : V = π⁻¹ * ∫ θ in (0 : ℝ)..π, F (a * cos θ) * sin θ ^ 2 := by
        unfold V F g
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hsin_pull : (∫ φ in (0 : ℝ)..π,
            (symPoly lam s (a * cos θ) (a * cos φ) * sin θ * sin φ) ^ 2) =
            (∫ φ in (0 : ℝ)..π, symPoly lam s (a * cos θ) (a * cos φ) ^ 2 * sin φ ^ 2) *
              sin θ ^ 2 := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun φ _ => by ring
        rw [hsin_pull]
        ring
      rw [hVeq, ← mul_assoc, mul_comm hstar, mul_assoc, ← intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
      refine intervalIntegral.integral_mono_on pi_pos.le
        (Continuous.intervalIntegrable (continuous_const.mul
          ((hF_cont.comp (continuous_const.mul continuous_cos)).mul (continuous_sin.pow 2))) _ _)
        (Continuous.intervalIntegrable
          (hcont_arc.comp (continuous_const.mul continuous_cos)) _ _) fun θ _ => ?_
      have hsin2 : a ^ 2 - (a * cos θ) ^ 2 = a ^ 2 * sin θ ^ 2 := by
        linear_combination -(a ^ 2) * sin_sq_add_cos_sq θ
      have hpr_ge : m ≤ bohrRawQProfile lam (a * cos θ) := hprof _ (by
        rw [abs_mul, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le (abs_cos_le_one θ))
      have hFnn : 0 ≤ F (a * cos θ) := mul_nonneg (inv_nonneg.mpr pi_pos.le)
        (intervalIntegral.integral_nonneg pi_pos.le fun φ _ => by positivity)
      dsimp only [H, W]
      rw [hsin2]
      have heq1 : hstar * (F (a * cos θ) * sin θ ^ 2) =
          F (a * cos θ) * (a ^ 2 * sin θ ^ 2 * m) / 2 := by
        unfold hstar; ring
      rw [heq1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpr_ge (by positivity)) hFnn)
        (by norm_num)
    calc k * hstar ^ 2 * V = k * hstar * (hstar * V) := by ring
      _ ≤ k * hstar * (∫ x, F x ∂(qLaw hl : Measure ℝ)) :=
          mul_le_mul_of_nonneg_left houter2 (by positivity)
      _ ≤ E := houter1
  -- Upper bound |s α| via dual_extract + abs_dualCos_le + angle_cs
  have hex := dual_extract hl s α
  dsimp only at hex
  let w : ℕ → ℝ := fun n => if n = 0 then 1 else 1 / 2
  let c : ℝ := if α.1.1 = α.1.2 then w α.1.1.val * w α.1.2.val
               else w α.1.1.val * w α.1.2.val / 2
  have hw_ge (n : ℕ) : (1 / 2 : ℝ) ≤ w n := by
    unfold w; split <;> norm_num
  have hc_ge : (1 / 8 : ℝ) ≤ c := by
    unfold c
    split
    · nlinarith [hw_ge α.1.1.val, hw_ge α.1.2.val]
    · nlinarith [hw_ge α.1.1.val, hw_ge α.1.2.val]
  let u := π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|)
  have hu_le : |c * s α| ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 * u := by
    rw [← hex]
    have hstep1 : |π⁻¹ * ∫ θ in (0 : ℝ)..π, (π⁻¹ * ∫ φ in (0 : ℝ)..π,
        symPoly lam s (a * cos θ) (a * cos φ) *
          dualCos (j + 1) α.1.1.val θ * dualCos (j + 1) α.1.2.val φ)| ≤
        π⁻¹ * ∫ θ in (0 : ℝ)..π, |π⁻¹ * ∫ φ in (0 : ℝ)..π,
          symPoly lam s (a * cos θ) (a * cos φ) *
            dualCos (j + 1) α.1.1.val θ * dualCos (j + 1) α.1.2.val φ| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs pi_pos.le) (inv_nonneg.mpr pi_pos.le)
    have hstep2 (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) π) :
        |π⁻¹ * ∫ φ in (0 : ℝ)..π,
          symPoly lam s (a * cos θ) (a * cos φ) *
            dualCos (j + 1) α.1.1.val θ * dualCos (j + 1) α.1.2.val φ| ≤
        4 * ((j + 1 : ℕ) : ℝ) ^ 2 * (π⁻¹ * ∫ φ in (0 : ℝ)..π, |g θ φ|) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
      refine (mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs pi_pos.le) (inv_nonneg.mpr pi_pos.le)).trans ?_
      rw [← mul_assoc, mul_comm (4 * ((j + 1 : ℕ) : ℝ) ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on pi_pos.le
        (Continuous.intervalIntegrable (by
          have hsp : Continuous (fun φ => symPoly lam s (a * cos θ) (a * cos φ)) :=
            (symPoly_cont lam s).comp (continuous_const.prodMk (continuous_const.mul continuous_cos))
          have hdc : Continuous (fun φ => dualCos (j + 1) α.1.2.val φ) := by
            unfold dualCos
            exact (continuous_cos.comp (continuous_const.mul continuous_id)).sub
              (continuous_cos.comp (continuous_const.mul continuous_id))
          exact ((hsp.mul continuous_const).mul hdc).abs) _ _)
        (Continuous.intervalIntegrable (continuous_const.mul
          (hg_cont.abs.comp (continuous_const.prodMk continuous_id))) _ _) fun φ hφ => ?_
      have hd1 := abs_dualCos_le (j + 1) α.1.1.val hθ
      have hd2 := abs_dualCos_le (j + 1) α.1.2.val hφ
      have hs1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have hs2 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
      have hge : |g θ φ| = |symPoly lam s (a * cos θ) (a * cos φ)| * sin θ * sin φ := by
        unfold g
        rw [abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg hs2]
      rw [abs_mul, abs_mul, hge]
      calc |symPoly lam s (a * cos θ) (a * cos φ)| * |dualCos (j + 1) α.1.1.val θ| *
              |dualCos (j + 1) α.1.2.val φ|
          ≤ |symPoly lam s (a * cos θ) (a * cos φ)| * (2 * ((j + 1 : ℕ) : ℝ) * sin θ) *
              (2 * ((j + 1 : ℕ) : ℝ) * sin φ) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _))
              hd2 (abs_nonneg _) (by positivity)
        _ = 4 * ((j + 1 : ℕ) : ℝ) ^ 2 *
              (|symPoly lam s (a * cos θ) (a * cos φ)| * sin θ * sin φ) := by ring
    refine hstep1.trans ?_
    unfold u
    rw [← mul_assoc, mul_comm (4 * ((j + 1 : ℕ) : ℝ) ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pi_pos.le)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on pi_pos.le
      (Continuous.intervalIntegrable (by
        have hc_in : Continuous (fun p : ℝ × ℝ =>
            symPoly lam s (a * cos p.1) (a * cos p.2) *
              dualCos (j + 1) α.1.1.val p.1 * dualCos (j + 1) α.1.2.val p.2) := by
          have ha1 : Continuous (fun p : ℝ × ℝ => a * cos p.1) :=
            continuous_const.mul (continuous_cos.comp continuous_fst)
          have ha2 : Continuous (fun p : ℝ × ℝ => a * cos p.2) :=
            continuous_const.mul (continuous_cos.comp continuous_snd)
          have hsp : Continuous (fun p : ℝ × ℝ => symPoly lam s (a * cos p.1) (a * cos p.2)) :=
            (symPoly_cont_uncurry lam s).comp (ha1.prodMk ha2)
          have hdc1 : Continuous (fun p : ℝ × ℝ => dualCos (j + 1) α.1.1.val p.1) := by
            unfold dualCos
            exact (continuous_cos.comp (continuous_const.mul continuous_fst)).sub
              (continuous_cos.comp (continuous_const.mul continuous_fst))
          have hdc2 : Continuous (fun p : ℝ × ℝ => dualCos (j + 1) α.1.2.val p.2) := by
            unfold dualCos
            exact (continuous_cos.comp (continuous_const.mul continuous_snd)).sub
              (continuous_cos.comp (continuous_const.mul continuous_snd))
          exact (hsp.mul hdc1).mul hdc2
        exact (continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_in _ _)).abs) _ _)
      (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont.abs _ _))) _ _)
      fun θ hθ => hstep2 θ hθ
  have hu_cs : u ≤ √V := Real.le_sqrt_of_sq_le (angle_cs g hg_cont)
  have hsqrtV : √V ≤ √E / (hstar * √k) := by
    have h1 : √(k * hstar ^ 2 * V) ≤ √E := Real.sqrt_le_sqrt hE_ge
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hk.le,
      Real.sqrt_sq hhstar.le] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith [h1]
  have hs_le : |s α| ≤ 8 * |c * s α| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
    nlinarith [hc_ge, abs_nonneg (s α)]
  calc |s α| ≤ 8 * |c * s α| := hs_le
    _ ≤ 8 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 * u) := by linarith [hu_le]
    _ ≤ 8 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 * √V) := by
        have hpos : 0 ≤ 8 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
        nlinarith [hu_cs, hpos]
    _ ≤ 8 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2 * (√E / (hstar * √k))) := by
        have hpos : 0 ≤ 8 * (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
        nlinarith [hsqrtV, hpos]
    _ = 32 / (hstar * √k) * ((j + 1 : ℕ) : ℝ) ^ 2 * √E := by ring

#print axioms SymPair
#print axioms chebT
#print axioms symFeature
#print axioms symPoly
#print axioms dualCos
#print axioms nativeGram
#print axioms chebT_cos
#print axioms chebT_abs_le_one
#print axioms symFeature_cos
#print axioms symFeature_abs_le_one
#print axioms dualCos_eq_mul_sin
#print axioms abs_dualCos_le
#print axioms cos_orthog
#print axioms dualCos_orthog
#print axioms dual_extract
#print axioms kernel_floor
#print axioms nativeGram_symm
#print axioms nativeGram_quad
#print axioms angle_cs
#print axioms gram_coercivity
end SixBirdsBH.Replica.Gravitational.WallInverse
