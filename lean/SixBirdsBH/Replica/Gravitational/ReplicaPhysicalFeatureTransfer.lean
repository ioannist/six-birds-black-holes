import SixBirdsBH.Replica.Gravitational.ReplicaPhysicalSourceFamily

/-!
# Physical Co-Moving Feature Transfer and Diagonal Quadratic Mean Limit

Establishes the uniform weighted finite-sine bilinear transfer machine and discharges the diagonal
quadratic mean limit (`hgF_lim`) unconditionally from `PhysicalSourceSequence`:

1. `weightedSineBilinear`, `abs_weightedSineBilinear_le`, `abs_weightedSineBilinear_sub_le`:
   uniform Bessel operator norm `π Z₀ / (2 L_b)` on arbitrary finite index sets `I` with
   `L_b ≤ ℓ n` and `0 ≤ W n ≤ Z₀`.
2. `weightedSineBilinear_headIdx_tendsto`:
   reusable moving-head finite-to-continuum bilinear transfer theorem paying deformed-to-canonical
   `L²` approximation, the explicit boundary mode `n₀ = ⌈b₀ (k + 1)⌉` at `O(1 / (k + 1))`,
   the fixed intermediate head `(b₀, H]`, and the uniform `O(H⁻¹)` moving-head and continuum tails.
3. `deformedFeatureDeriv`, `abs_deformedFeatureDeriv_le`, `deformedFeatureDeriv_L2_tendsto`:
   common `L²(Ioi 0 × Ioi 0)` majorant and strong `L²` convergence of the zero-extended deformed
   cutoff derivative features to `gammaFeatureDeriv`.
4. `physicalQMat_sum_tendsto_featureMean`:
   exact convergence of `∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalQMat S T n n`
   to `physicalFeatureMean S.C S.b₀ S.Z_Dir S T`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set PhysicalSourceSequence
open scoped BigOperators

/-! ### Section 1: Uniform Weighted Finite-Sine Bilinear Form and Moving-Head Transfer -/

section WeightedSineBilinear

/-- Weighted finite-sine bilinear form `(π / 2) ∑_{n ∈ I} (W n / (ℓ n)) c_n(ℓ, f) c_n(ℓ, g)`. -/
def weightedSineBilinear (ℓ : ℝ) (I : Finset ℕ) (W : ℕ → ℝ) (f g : ℝ → ℝ) : ℝ :=
  (Real.pi / 2) * ∑ n ∈ I, (W n / (ℓ * (n : ℝ))) * finiteSineCoeff ℓ n f * finiteSineCoeff ℓ n g

lemma finiteSineCoeff_sub {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 (Real.pi / ℓ))) (hf₂ : ContinuousOn f₂ (Icc 0 (Real.pi / ℓ))) :
    finiteSineCoeff ℓ n (fun s => f₁ s - f₂ s) = finiteSineCoeff ℓ n f₁ - finiteSineCoeff ℓ n f₂ := by
  have hpiℓ : 0 ≤ Real.pi / ℓ := div_nonneg Real.pi_pos.le hℓ.le
  have hs : ContinuousOn (fun s => Real.sin ((ℓ * (n : ℝ)) * s)) (Icc 0 (Real.pi / ℓ)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hi1 : IntervalIntegrable (fun s => Real.sin (ℓ * (n : ℝ) * s) * f₁ s) volume 0 (Real.pi / ℓ) :=
    (hs.mul hf₁).intervalIntegrable_of_Icc hpiℓ
  have hi2 : IntervalIntegrable (fun s => Real.sin (ℓ * (n : ℝ) * s) * f₂ s) volume 0 (Real.pi / ℓ) :=
    (hs.mul hf₂).intervalIntegrable_of_Icc hpiℓ
  unfold finiteSineCoeff
  rw [show (fun s => Real.sin (ℓ * (n : ℝ) * s) * (f₁ s - f₂ s)) =
      fun s => Real.sin (ℓ * (n : ℝ) * s) * f₁ s - Real.sin (ℓ * (n : ℝ) * s) * f₂ s by ext s; ring,
    intervalIntegral.integral_sub hi1 hi2, mul_sub]

/-- **Uniform Bessel Operator Norm on `weightedSineBilinear`:**
`|B_{ℓ,I}(f, g)| ≤ (π Z₀ / (2 L_b)) √(∫_0^{π/ℓ} f²) √(∫_0^{π/ℓ} g²)`. -/
theorem abs_weightedSineBilinear_le {ℓ L_b Z₀ : ℝ} {I : Finset ℕ} {W : ℕ → ℝ} {f g : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hLb : 0 < L_b) (hZ₀ : 0 ≤ Z₀)
    (hI_pos : ∀ n ∈ I, 1 ≤ n) (hI_lb : ∀ n ∈ I, L_b ≤ ℓ * (n : ℝ))
    (hW_bd : ∀ n ∈ I, 0 ≤ W n ∧ W n ≤ Z₀)
    (hf : ContinuousOn f (Icc 0 (Real.pi / ℓ))) (hg : ContinuousOn g (Icc 0 (Real.pi / ℓ))) :
    |weightedSineBilinear ℓ I W f g| ≤
      (Real.pi * Z₀ / (2 * L_b)) *
        Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (f s) ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (g s) ^ 2) := by
  have hterm : ∀ n ∈ I, |(W n / (ℓ * (n : ℝ))) * finiteSineCoeff ℓ n f * finiteSineCoeff ℓ n g| ≤
      (Z₀ / L_b) * (|finiteSineCoeff ℓ n f| * |finiteSineCoeff ℓ n g|) := fun n hn => by
    have hbn : 0 < ℓ * (n : ℝ) := lt_of_lt_of_le hLb (hI_lb n hn)
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hW_bd n hn).1 hbn.le), mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ hZ₀ (hW_bd n hn).2 hLb (hI_lb n hn)) (by positivity)
  have hcs : ∑ n ∈ I, |finiteSineCoeff ℓ n f| * |finiteSineCoeff ℓ n g| ≤
      Real.sqrt (∑ n ∈ I, finiteSineCoeff ℓ n f ^ 2) * Real.sqrt (∑ n ∈ I, finiteSineCoeff ℓ n g ^ 2) := by
    simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt I (fun n => |finiteSineCoeff ℓ n f|) (fun n => |finiteSineCoeff ℓ n g|)
  have hbf := finiteSine_bessel_le hℓ hI_pos hf
  have hbg := finiteSine_bessel_le hℓ hI_pos hg
  unfold weightedSineBilinear
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  calc (Real.pi / 2) * |∑ n ∈ I, (W n / (ℓ * (n : ℝ))) * finiteSineCoeff ℓ n f * finiteSineCoeff ℓ n g|
      ≤ (Real.pi / 2) * ∑ n ∈ I, |(W n / (ℓ * (n : ℝ))) * finiteSineCoeff ℓ n f * finiteSineCoeff ℓ n g| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Real.pi / 2) * ∑ n ∈ I, (Z₀ / L_b) * (|finiteSineCoeff ℓ n f| * |finiteSineCoeff ℓ n g|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (Real.pi * Z₀ / (2 * L_b)) * ∑ n ∈ I, |finiteSineCoeff ℓ n f| * |finiteSineCoeff ℓ n g| := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Real.pi * Z₀ / (2 * L_b)) *
          (Real.sqrt (∑ n ∈ I, finiteSineCoeff ℓ n f ^ 2) * Real.sqrt (∑ n ∈ I, finiteSineCoeff ℓ n g ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (Real.pi * Z₀ / (2 * L_b)) *
          (Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (f s) ^ 2) *
           Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (g s) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hbf) (Real.sqrt_le_sqrt hbg) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)
    _ = _ := by ring

/-- **Uniform Bilinear Difference Bound** on `weightedSineBilinear`. -/
theorem abs_weightedSineBilinear_sub_le {ℓ L_b Z₀ : ℝ} {I : Finset ℕ} {W : ℕ → ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hLb : 0 < L_b) (hZ₀ : 0 ≤ Z₀)
    (hI_pos : ∀ n ∈ I, 1 ≤ n) (hI_lb : ∀ n ∈ I, L_b ≤ ℓ * (n : ℝ))
    (hW_bd : ∀ n ∈ I, 0 ≤ W n ∧ W n ≤ Z₀)
    (hf₁ : ContinuousOn f₁ (Icc 0 (Real.pi / ℓ))) (hg₁ : ContinuousOn g₁ (Icc 0 (Real.pi / ℓ)))
    (hf₂ : ContinuousOn f₂ (Icc 0 (Real.pi / ℓ))) (hg₂ : ContinuousOn g₂ (Icc 0 (Real.pi / ℓ))) :
    |weightedSineBilinear ℓ I W f₁ g₁ - weightedSineBilinear ℓ I W f₂ g₂| ≤
      (Real.pi * Z₀ / (2 * L_b)) *
        (Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (f₁ s - f₂ s) ^ 2) *
          Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (g₁ s) ^ 2) +
         Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (f₂ s) ^ 2) *
          Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / ℓ), (g₁ s - g₂ s) ^ 2)) := by
  have hsplit : weightedSineBilinear ℓ I W f₁ g₁ - weightedSineBilinear ℓ I W f₂ g₂ =
      weightedSineBilinear ℓ I W (fun s => f₁ s - f₂ s) g₁ +
        weightedSineBilinear ℓ I W f₂ (fun s => g₁ s - g₂ s) := by
    unfold weightedSineBilinear
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [finiteSineCoeff_sub hℓ n hf₁ hf₂, finiteSineCoeff_sub hℓ n hg₁ hg₂]; ring
  rw [hsplit]
  have h1 := abs_weightedSineBilinear_le hℓ hLb hZ₀ hI_pos hI_lb hW_bd (hf₁.sub hf₂) hg₁
  have h2 := abs_weightedSineBilinear_le hℓ hLb hZ₀ hI_pos hI_lb hW_bd hf₂ (hg₁.sub hg₂)
  linarith [abs_add_le (weightedSineBilinear ℓ I W (fun s => f₁ s - f₂ s) g₁)
    (weightedSineBilinear ℓ I W f₂ (fun s => g₁ s - g₂ s))]

/-- Fixed-head Riemann-sum convergence of `weightedSineBilinear` on `(b₀, H]` at mesh `mesh k = 1/(k+1)`
for any continuous `L¹ ∩ L²` pair `(f, g)`. -/
theorem weightedSineBilinear_fixedHead_tendsto (S : PhysicalSourceSequence) {H : ℝ} (hH : S.b₀ < H)
    {f g : ℝ → ℝ} (hf_c : Continuous f) (hg_c : Continuous g)
    (hf_L1 : IntegrableOn f (Ioi 0) volume) (hg_L1 : IntegrableOn g (Ioi 0) volume)
    (hf_L2 : IntegrableOn (fun s => (f s) ^ 2) (Ioi 0) volume)
    (hg_L2 : IntegrableOn (fun s => (g s) ^ 2) (Ioi 0) volume) :
    Tendsto (fun k : ℕ =>
      weightedSineBilinear (mesh k)
        (Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) + 1) (Nat.floor (H * ((k : ℝ) + 1))))
        (S.modeWeight k) f g)
      atTop (𝓝 ((Real.pi / 2) * ∫ b in Ioc S.b₀ H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b)) := by
  have hH_pos : 0 < H := S.hb₀.trans hH
  have hSf := sineTransform_L2_le S.hb₀ hf_c hf_L1 hf_L2
  have hSg := sineTransform_L2_le S.hb₀ hg_c hg_L1 hg_L2
  let G : ℝ → ℝ := fun b => (S.Z_Dir b / b) * sineTransform f b * sineTransform g b
  have hZ_Icc : ContinuousOn S.Z_Dir (Icc S.b₀ H) := S.hZ_cont.mono fun b hb => hb.1
  have hG_c : ContinuousOn G (Icc S.b₀ H) :=
    ((hZ_Icc.div continuousOn_id fun b hb => (lt_of_lt_of_le S.hb₀ hb.1).ne').mul hSf.1.continuousOn).mul hSg.1.continuousOn
  have hRiem_base := riemann_sum_Icc_tendsto S.hb₀ hH hG_c
  rw [intervalIntegral.integral_of_le hH.le] at hRiem_base
  have hRiem : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) *
      ∑ n ∈ Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) + 1) (Nat.floor (H * ((k : ℝ) + 1))),
        G ((n : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (∫ b in Ioc S.b₀ H, G b)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hRiem_base.comp (tendsto_add_atTop_nat 1)
  have htail_zero : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) volume →
      Tendsto (fun k : ℕ => Real.sqrt (2 / Real.pi) * ∫ s in Ioi (((k : ℝ) + 1) * Real.pi), |h s|) atTop (𝓝 0) := fun {h} hhL1 => by
    have hha : IntegrableOn (fun s => |h s|) (Ioi 0) volume := hhL1.abs
    have hsub : Tendsto (fun R : ℝ => (∫ s in Ioi (0 : ℝ), |h s|) - ∫ s in (0 : ℝ)..R, |h s|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), |h s|)).sub (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hha tendsto_id)
    have htailR : Tendsto (fun R : ℝ => ∫ s in Ioi R, |h s|) atTop (𝓝 0) :=
      hsub.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
                      have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
                        (hha.mono_set Ioc_subset_Ioi_self) (hha.mono_set (Ioi_subset_Ioi hR))
                      rw [Ioc_union_Ioi_eq_Ioi hR] at hu; rw [intervalIntegral.integral_of_le hR, hu]; ring)
    simpa using (htailR.comp ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos)).const_mul (Real.sqrt (2 / Real.pi))
  set Lf := Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |f s|
  set Lg := Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |g s|
  let tf : ℕ → ℝ := fun k => Real.sqrt (2 / Real.pi) * ∫ s in Ioi (((k : ℝ) + 1) * Real.pi), |f s|
  let tg : ℕ → ℝ := fun k => Real.sqrt (2 / Real.pi) * ∫ s in Ioi (((k : ℝ) + 1) * Real.pi), |g s|
  have herr_zero : Tendsto (fun k : ℕ =>
      (∑ n ∈ Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) + 1) (Nat.floor (H * ((k : ℝ) + 1))),
        (S.modeWeight k n / (mesh k * (n : ℝ))) * finiteSineCoeff (mesh k) n f * finiteSineCoeff (mesh k) n g) -
      (1 / ((k : ℝ) + 1)) * ∑ n ∈ Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) + 1) (Nat.floor (H * ((k : ℝ) + 1))),
        G ((n : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => (H + 1) * (S.Z₀ / S.b₀) * (Lf * tg k + Lg * tf k)) ?_
      (by simpa [tf, tg] using (((htail_zero hg_L1).const_mul Lf).add ((htail_zero hf_L1).const_mul Lg)).const_mul ((H + 1) * (S.Z₀ / S.b₀)))
    refine Eventually.of_forall fun k => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hℓ_pos : (0 : ℝ) < mesh k := mesh_pos k
    have hpiℓ : Real.pi / mesh k = ((k : ℝ) + 1) * Real.pi := pi_div_mesh k
    have hkpi : 0 ≤ ((k : ℝ) + 1) * Real.pi := by positivity
    set I_k := Finset.Icc (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) + 1) (Nat.floor (H * ((k : ℝ) + 1)))
    have hcard_le : (I_k.card : ℝ) * mesh k ≤ H + 1 := by
      have hcl_r : (I_k.card : ℝ) ≤ (Nat.floor (H * ((k : ℝ) + 1)) : ℝ) + 1 := by
        exact_mod_cast (by dsimp only [I_k]; rw [Nat.card_Icc]; omega : I_k.card ≤ Nat.floor (H * ((k : ℝ) + 1)) + 1)
      have hM_le : (Nat.floor (H * ((k : ℝ) + 1)) : ℝ) ≤ H * ((k : ℝ) + 1) := Nat.floor_le (by positivity)
      have hle1 : mesh k ≤ 1 := by unfold mesh; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk_pos.le
      calc (I_k.card : ℝ) * mesh k ≤ (H * ((k : ℝ) + 1) + 1) * mesh k := mul_le_mul_of_nonneg_right (by linarith) hℓ_pos.le
        _ = H + mesh k := by unfold mesh; field_simp [hk_pos.ne']
        _ ≤ H + 1 := by linarith
    have htrunc : ∀ {h : ℝ → ℝ}, Continuous h → IntegrableOn h (Ioi 0) volume → ∀ b : ℝ,
        |Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * h s) - sineTransform h b| ≤
          Real.sqrt (2 / Real.pi) * ∫ s in Ioi (((k : ℝ) + 1) * Real.pi), |h s| ∧
        |Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * h s| ≤
          Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |h s| ∧
        |sineTransform h b| ≤ Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |h s| := fun {h} hhc hhL1 b => by
      have hha : IntegrableOn (fun s => |h s|) (Ioi 0) volume := hhL1.abs
      have hpt : ∀ s : ℝ, ‖Real.sin (b * s) * h s‖ ≤ |h s| := fun s => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
      have hi_sin : IntegrableOn (fun s => Real.sin (b * s) * h s) (Ioi 0) volume :=
        hha.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hhc).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => hpt s))
      refine ⟨?_, ?_, ?_⟩
      · have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi (hi_sin.mono_set Ioc_subset_Ioi_self) (hi_sin.mono_set (Ioi_subset_Ioi hkpi))
        rw [Ioc_union_Ioi_eq_Ioi hkpi] at hu
        rw [show Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * h s) - sineTransform h b =
            -(Real.sqrt (2 / Real.pi) * ∫ s in Ioi (((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * h s) by unfold sineTransform; rw [intervalIntegral.integral_of_le hkpi, hu]; ring,
          abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hi_sin.mono_set (Ioi_subset_Ioi hkpi)).norm (hha.mono_set (Ioi_subset_Ioi hkpi)) measurableSet_Ioi fun s _ => hpt s)) (Real.sqrt_nonneg _)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), intervalIntegral.integral_of_le hkpi, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
          (setIntegral_mono_on (hi_sin.mono_set Ioc_subset_Ioi_self).norm (hha.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s _ => hpt s).trans
            (setIntegral_mono_set hha (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h' => h'.1))) (Real.sqrt_nonneg _)
      · unfold sineTransform; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi_sin.norm hha measurableSet_Ioi fun s _ => hpt s)) (Real.sqrt_nonneg _)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ n ∈ I_k,
        |(S.modeWeight k n / (mesh k * (n : ℝ))) * finiteSineCoeff (mesh k) n f * finiteSineCoeff (mesh k) n g -
          (1 / ((k : ℝ) + 1)) * G ((n : ℝ) / ((k : ℝ) + 1))| ≤ mesh k * ((S.Z₀ / S.b₀) * (Lf * tg k + Lg * tf k)) := fun n hn => by
      set b : ℝ := (n : ℝ) / ((k : ℝ) + 1)
      have hb_eq : mesh k * (n : ℝ) = b := by unfold mesh; dsimp only [b]; ring
      have hb_lb : S.b₀ ≤ b := by
        rw [le_div_iff₀ hk_pos]
        have h1 : (Nat.ceil (S.b₀ * ((k : ℝ) + 1)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith [Nat.le_ceil (S.b₀ * ((k : ℝ) + 1))]
      have hW_eq : S.modeWeight k n = S.Z_Dir b := by unfold PhysicalSourceSequence.modeWeight; rw [hb_eq, if_pos hb_lb]
      set af := Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * f s
      set ag := Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * g s
      have hfc : finiteSineCoeff (mesh k) n f * finiteSineCoeff (mesh k) n g = mesh k * (af * ag) := by
        unfold finiteSineCoeff; rw [hpiℓ, hb_eq, show 2 * mesh k / Real.pi = mesh k * (2 / Real.pi) by ring, Real.sqrt_mul hℓ_pos.le]
        dsimp only [af, ag]
        rw [show Real.sqrt (mesh k) * Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * f s) *
              (Real.sqrt (mesh k) * Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * g s)) =
            (Real.sqrt (mesh k) ^ 2) * ((Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * f s) *
              (Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), Real.sin (b * s) * g s)) by ring, Real.sq_sqrt hℓ_pos.le]
      rw [show (S.modeWeight k n / (mesh k * (n : ℝ))) * finiteSineCoeff (mesh k) n f * finiteSineCoeff (mesh k) n g - (1 / ((k : ℝ) + 1)) * G b =
            mesh k * (S.Z_Dir b / b) * (af * (ag - sineTransform g b) + sineTransform g b * (af - sineTransform f b)) by
          rw [hW_eq, hb_eq, mul_assoc, hfc]; dsimp only [G, mesh]; ring,
        abs_mul, abs_mul, abs_of_nonneg hℓ_pos.le, abs_of_nonneg (div_nonneg (S.hZ_bd b hb_lb).1 (lt_of_lt_of_le S.hb₀ hb_lb).le), mul_assoc]
      have hf_e := htrunc hf_c hf_L1 b; have hg_e := htrunc hg_c hg_L1 b
      have hprod_e : |af * (ag - sineTransform g b) + sineTransform g b * (af - sineTransform f b)| ≤ Lf * tg k + Lg * tf k := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul (a := af), abs_mul (a := sineTransform g b)]
        exact add_le_add (mul_le_mul hf_e.2.1 hg_e.1 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)))
          (mul_le_mul hg_e.2.2 hf_e.1 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div₀ S.hZ₀ (S.hZ_bd b hb_lb).2 S.hb₀ hb_lb) hprod_e (abs_nonneg _) (div_nonneg S.hZ₀ S.hb₀.le)) hℓ_pos.le
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hnn : 0 ≤ (S.Z₀ / S.b₀) * (Lf * tg k + Lg * tf k) := by
      have h1 : 0 ≤ Lf := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
      have h2 : 0 ≤ Lg := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
      have h3 : 0 ≤ tf k := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
      have h4 : 0 ≤ tg k := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
      have := S.hb₀; have := S.hZ₀; positivity
    exact (mul_le_mul_of_nonneg_right hcard_le hnn).trans_eq (by ring)
  have hsum_lim := (herr_zero.add hRiem).congr fun k => by ring
  rw [zero_add] at hsum_lim; exact hsum_lim.const_mul (Real.pi / 2)

/-- **Master Moving-Head Weighted Finite-Sine Bilinear Transfer Theorem:**
for any `L²`-convergent sequences `f_k → f`, `g_k → g` on `(0, π / ℓ_k)` with `f, g ∈ C ∩ L¹ ∩ L²`,
the full moving-head bilinear form over `S.headIdx k` (including boundary mode `n₀ = ⌈b₀(k+1)⌉` and
moving upper head `H_k = b₀ + k + 2`) converges to `(π / 2) ∫_{b₀}^∞ (Z_Dir b / b) S[f](b) S[g](b) db`. -/
theorem weightedSineBilinear_headIdx_tendsto (S : PhysicalSourceSequence)
    {f_k g_k : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_k_cont : ∀ k, ContinuousOn (f_k k) (Icc 0 (Real.pi / mesh k)))
    (hg_k_cont : ∀ k, ContinuousOn (g_k k) (Icc 0 (Real.pi / mesh k)))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_L1 : IntegrableOn f (Ioi 0) volume) (hg_L1 : IntegrableOn g (Ioi 0) volume)
    (hf_L2 : IntegrableOn (fun s => (f s) ^ 2) (Ioi 0) volume)
    (hg_L2 : IntegrableOn (fun s => (g s) ^ 2) (Ioi 0) volume)
    (hf_err : Tendsto (fun k => ∫ s in (0 : ℝ)..(Real.pi / mesh k), (f_k k s - f s) ^ 2) atTop (𝓝 0))
    (hg_err : Tendsto (fun k => ∫ s in (0 : ℝ)..(Real.pi / mesh k), (g_k k s - g s) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) (f_k k) (g_k k))
      atTop (𝓝 ((Real.pi / 2) * ∫ b in Ioi S.b₀, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b)) := by
  have hSf := sineTransform_L2_le S.hb₀ hf_cont hf_L1 hf_L2
  have hSg := sineTransform_L2_le S.hb₀ hg_cont hg_L1 hg_L2
  set Nf : ℝ := ∫ s in Ioi (0 : ℝ), (f s) ^ 2
  set Ng : ℝ := ∫ s in Ioi (0 : ℝ), (g s) ^ 2
  have hNf_nn : 0 ≤ Nf := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hNg_nn : 0 ≤ Ng := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hZ_meas : AEStronglyMeasurable S.Z_Dir (volume.restrict (Ioi S.b₀)) :=
    (S.hZ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint_all : IntegrableOn (fun b => (S.Z_Dir b / b) * sineTransform f b * sineTransform g b) (Ioi S.b₀) volume := by
    have hmaj : IntegrableOn (fun b => (S.Z₀ / S.b₀) * (((sineTransform f b) ^ 2 + (sineTransform g b) ^ 2) / 2)) (Ioi S.b₀) volume :=
      ((hSf.2.1.add hSg.2.1).div_const 2).const_mul (S.Z₀ / S.b₀)
    refine hmaj.mono' ((((by simpa [div_eq_mul_inv] using hZ_meas.mul measurable_id.inv.aestronglyMeasurable : AEStronglyMeasurable (fun b => S.Z_Dir b / b) _).mul hSf.1.aestronglyMeasurable).mul hSg.1.aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun b (hb : S.b₀ < b) => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (S.hZ_bd b hb.le).1 (S.hb₀.trans hb).le), mul_assoc]
        exact mul_le_mul (div_le_div₀ S.hZ₀ (S.hZ_bd b hb.le).2 S.hb₀ hb.le)
          (by nlinarith [sq_nonneg (|sineTransform f b| - |sineTransform g b|), sq_abs (sineTransform f b), sq_abs (sineTransform g b)])
          (by positivity) (div_nonneg S.hZ₀ S.hb₀.le)))
  have hdiff_zero : Tendsto (fun k => weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) (f_k k) (g_k k) -
      weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) f g) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun k => (Real.pi * S.Z₀ / (2 * S.b₀)) *
        (Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / mesh k), (f_k k s - f s) ^ 2) *
           Real.sqrt (2 * (∫ s in (0 : ℝ)..(Real.pi / mesh k), (g_k k s - g s) ^ 2) + 2 * Ng) +
         Real.sqrt Nf * Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / mesh k), (g_k k s - g s) ^ 2))) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_sqrt.tendsto 0).comp hf_err).mul
        ((Real.continuous_sqrt.tendsto (2 * Ng)).comp (by simpa using (hg_err.const_mul 2).add (tendsto_const_nhds (x := 2 * Ng))))
      have h2 := (tendsto_const_nhds (x := Real.sqrt Nf)).mul ((Real.continuous_sqrt.tendsto 0).comp hg_err)
      simpa using (h1.add h2).const_mul (Real.pi * S.Z₀ / (2 * S.b₀))
    refine squeeze_zero_norm' ?_ hlim_rhs
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs]
    have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le (mesh_pos k).le
    have hbase := abs_weightedSineBilinear_sub_le (mesh_pos k) S.hb₀ S.hZ₀
      (fun n hn => (S.headIdx_mem_bounds k hn).1) (fun n hn => (S.headIdx_mem_bounds k hn).2.1)
      (fun n _ => S.modeWeight_bounds k n) (hf_k_cont k) (hg_k_cont k) hf_cont.continuousOn hg_cont.continuousOn
    have hf_le : ∫ s in (0 : ℝ)..(Real.pi / mesh k), (f s) ^ 2 ≤ Nf := by
      rw [intervalIntegral.integral_of_le hpiℓ]
      exact setIntegral_mono_set hf_L2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
    have hg_le : ∫ s in (0 : ℝ)..(Real.pi / mesh k), (g_k k s) ^ 2 ≤
        2 * (∫ s in (0 : ℝ)..(Real.pi / mesh k), (g_k k s - g s) ^ 2) + 2 * Ng := by
      have hi1 : IntervalIntegrable (fun s => (g_k k s) ^ 2) volume 0 (Real.pi / mesh k) :=
        ((hg_k_cont k).pow 2).intervalIntegrable_of_Icc hpiℓ
      have hi2 : IntervalIntegrable (fun s => 2 * (g_k k s - g s) ^ 2) volume 0 (Real.pi / mesh k) :=
        (((hg_k_cont k).sub hg_cont.continuousOn).pow 2).intervalIntegrable_of_Icc hpiℓ |>.const_mul 2
      have hi3 : IntervalIntegrable (fun s => 2 * (g s) ^ 2) volume 0 (Real.pi / mesh k) :=
        (hg_cont.continuousOn.pow 2).intervalIntegrable_of_Icc hpiℓ |>.const_mul 2
      have hm := intervalIntegral.integral_mono_on hpiℓ hi1 (hi2.add hi3) fun s _ => by
        nlinarith [sq_nonneg (g_k k s - 2 * g s)]
      rw [intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      have hg_sub : ∫ s in (0 : ℝ)..(Real.pi / mesh k), (g s) ^ 2 ≤ Ng := by
        rw [intervalIntegral.integral_of_le hpiℓ]
        exact setIntegral_mono_set hg_L2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
      linarith
    exact hbase.trans <| mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_le) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf_le) (Real.sqrt_nonneg _))) (by have := S.hb₀; have := S.hZ₀; positivity)
  suffices hcanon : Tendsto (fun k => weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) f g)
      atTop (𝓝 ((Real.pi / 2) * ∫ b in Ioi S.b₀, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b)) by
    simpa using (hdiff_zero.add hcanon).congr fun k => by ring
  rw [Metric.tendsto_atTop]; intro ε hε
  set M_tail : ℝ := (Real.pi * S.Z₀ / 2) * (Real.sqrt Nf * Real.sqrt Ng + (Nf + Ng) / 2)
  have hM_nn : 0 ≤ M_tail := by have := S.hZ₀; positivity
  set H : ℝ := max (S.b₀ + 1) (2 * (M_tail + 1) / ε)
  have hH_gt : S.b₀ < H := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hH_pos : 0 < H := S.hb₀.trans hH_gt
  have htail_small : M_tail / H < ε / 2 := by
    have hH_ge : 2 * (M_tail + 1) / ε ≤ H := le_max_right _ _
    have hmul : 2 * (M_tail + 1) ≤ H * ε := by rwa [div_le_iff₀ hε] at hH_ge
    rw [div_lt_iff₀ hH_pos]; linarith
  have hcont_tail : |(Real.pi / 2) * ∫ b in Ioi H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b| ≤
      (Real.pi * S.Z₀ / (2 * H)) * ((Nf + Ng) / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2), ← Real.norm_eq_abs]
    have hmajH : IntegrableOn (fun b => (S.Z₀ / H) * (((sineTransform f b) ^ 2 + (sineTransform g b) ^ 2) / 2)) (Ioi H) volume :=
      (((hSf.2.1.mono_set (Ioi_subset_Ioi hH_gt.le)).add (hSg.2.1.mono_set (Ioi_subset_Ioi hH_gt.le))).div_const 2).const_mul (S.Z₀ / H)
    have h1 := (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi hH_gt.le)).norm hmajH measurableSet_Ioi fun b (hb : H < b) => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (S.hZ_bd b (hH_gt.trans hb).le).1 (hH_pos.trans hb).le), mul_assoc]
        exact mul_le_mul (div_le_div₀ S.hZ₀ (S.hZ_bd b (hH_gt.trans hb).le).2 hH_pos hb.le)
          (by nlinarith [sq_nonneg (|sineTransform f b| - |sineTransform g b|), sq_abs (sineTransform f b), sq_abs (sineTransform g b)])
          (by positivity) (div_nonneg S.hZ₀ hH_pos.le)
    rw [integral_const_mul, integral_div, integral_add (hSf.2.1.mono_set (Ioi_subset_Ioi hH_gt.le)) (hSg.2.1.mono_set (Ioi_subset_Ioi hH_gt.le))] at h1
    have hsfH := (setIntegral_mono_set hSf.2.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Ioi_subset_Ioi hH_gt.le))).trans hSf.2.2
    have hsgH := (setIntegral_mono_set hSg.2.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (Ioi_subset_Ioi hH_gt.le))).trans hSg.2.2
    calc (Real.pi / 2) * ‖∫ b in Ioi H, _‖
        ≤ (Real.pi / 2) * ((S.Z₀ / H) * ((Nf + Ng) / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hsfH hsgH) zero_le_two) (by have := S.hZ₀; positivity))) (by positivity)
      _ = _ := by ring
  have hmid_lim := Metric.tendsto_atTop.mp (weightedSineBilinear_fixedHead_tendsto S hH_gt hf_cont hg_cont hf_L1 hg_L1 hf_L2 hg_L2) (ε / 4) (by positivity)
  rcases hmid_lim with ⟨K₁, hK₁⟩
  set C_bdry : ℝ := (S.Z₀ / S.b₀) * (∫ s in Ioi (0 : ℝ), |f s|) * (∫ s in Ioi (0 : ℝ), |g s|)
  have hC_bdry_nn : 0 ≤ C_bdry := mul_nonneg (mul_nonneg (div_nonneg S.hZ₀ S.hb₀.le)
    (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
  set K₂ : ℕ := max (Nat.ceil (H - S.b₀) + 2) (max (Nat.ceil (2 / (H - S.b₀)) + 2) (Nat.ceil (4 * (C_bdry + 1) / ε) + 2))
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk; have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le (mesh_pos k).le
  set n₀ : ℕ := Nat.ceil (S.b₀ * ((k : ℝ) + 1)); set M_k : ℕ := Nat.floor (H * ((k : ℝ) + 1)); set N_k : ℕ := Nat.floor (S.headH k * ((k : ℝ) + 1))
  have hH_le_Hk : H ≤ S.headH k := by
    have : H - S.b₀ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (by omega) (le_trans (le_max_left _ _) hk2) : Nat.ceil (H - S.b₀) ≤ k))
    unfold PhysicalSourceSequence.headH; linarith
  have hM_le_N : M_k ≤ N_k := Nat.floor_mono (mul_le_mul_of_nonneg_right hH_le_Hk hk_pos.le)
  have hn0_lt_M : n₀ < M_k := by
    have : Nat.ceil (2 / (H - S.b₀)) + 2 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk2)
    have hmul : 2 ≤ (H - S.b₀) * (k : ℝ) := (div_le_iff₀ (sub_pos.mpr hH_gt)).mp ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / (H - S.b₀)) ≤ k))) |>.trans_eq (mul_comm _ _)
    exact_mod_cast (by have h1 := Nat.ceil_lt_add_one (show 0 ≤ S.b₀ * ((k : ℝ) + 1) by have := S.hb₀; positivity); have h2 := Nat.lt_floor_add_one (H * ((k : ℝ) + 1)); dsimp only [n₀, M_k]; nlinarith [sub_pos.mpr hH_gt] : (n₀ : ℝ) < (M_k : ℝ))
  have hsplit_sum : weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k) f g =
      weightedSineBilinear (mesh k) {n₀} (S.modeWeight k) f g +
      weightedSineBilinear (mesh k) (Finset.Icc (n₀ + 1) M_k) (S.modeWeight k) f g +
      weightedSineBilinear (mesh k) (Finset.Icc (M_k + 1) N_k) (S.modeWeight k) f g := by
    unfold weightedSineBilinear PhysicalSourceSequence.headIdx; rw [← mul_add, ← mul_add]; congr 1
    have hU : Finset.Icc n₀ N_k = ({n₀} ∪ Finset.Icc (n₀ + 1) M_k) ∪ Finset.Icc (M_k + 1) N_k := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint ({n₀} : Finset ℕ) (Finset.Icc (n₀ + 1) M_k) := by simp
    have hd2 : Disjoint ({n₀} ∪ Finset.Icc (n₀ + 1) M_k) (Finset.Icc (M_k + 1) N_k) := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hU, Finset.sum_union hd2, Finset.sum_union hd1]
  have hbdry_le : |weightedSineBilinear (mesh k) {n₀} (S.modeWeight k) f g| < ε / 4 := by
    have hn0_mem : n₀ ∈ S.headIdx k := Finset.mem_Icc.mpr ⟨le_rfl, le_trans hn0_lt_M.le hM_le_N⟩
    have hbn0 : S.b₀ ≤ mesh k * (n₀ : ℝ) := (S.headIdx_mem_bounds k hn0_mem).2.1
    have hfc_le : ∀ {h : ℝ → ℝ}, Continuous h → IntegrableOn h (Ioi 0) volume →
        |finiteSineCoeff (mesh k) n₀ h| ≤ Real.sqrt (2 * mesh k / Real.pi) * ∫ s in Ioi (0 : ℝ), |h s| := fun {h} hhc hhL1 => by
      have hha : IntegrableOn (fun s => |h s|) (Ioi 0) volume := hhL1.abs
      unfold finiteSineCoeff; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), intervalIntegral.integral_of_le hpiℓ, ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (Real.sqrt_nonneg _)
      have hi_sin : IntegrableOn (fun s => Real.sin (mesh k * (n₀ : ℝ) * s) * h s) (Ioc 0 (Real.pi / mesh k)) volume :=
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hhc).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      exact (setIntegral_mono_on hi_sin.norm (hha.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s _ => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (setIntegral_mono_set hha (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h' => h'.1))
    have hbd1 : |weightedSineBilinear (mesh k) {n₀} (S.modeWeight k) f g| ≤ C_bdry * mesh k := by
      unfold weightedSineBilinear
      rw [Finset.sum_singleton, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        abs_of_nonneg (div_nonneg (S.modeWeight_bounds k n₀).1 (S.hb₀.trans_le hbn0).le)]
      have hsq : Real.sqrt (2 * mesh k / Real.pi) * Real.sqrt (2 * mesh k / Real.pi) = 2 * mesh k / Real.pi :=
        Real.mul_self_sqrt (by have := mesh_pos k; positivity)
      have h1 := mul_le_mul (hfc_le hf_cont hf_L1) (hfc_le hg_cont hg_L1) (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _))
      have hprod : |finiteSineCoeff (mesh k) n₀ f| * |finiteSineCoeff (mesh k) n₀ g| ≤
          (2 * mesh k / Real.pi) * ((∫ s in Ioi (0 : ℝ), |f s|) * (∫ s in Ioi (0 : ℝ), |g s|)) := by
        calc |finiteSineCoeff (mesh k) n₀ f| * |finiteSineCoeff (mesh k) n₀ g|
            ≤ (Real.sqrt (2 * mesh k / Real.pi) * Real.sqrt (2 * mesh k / Real.pi)) *
                ((∫ s in Ioi (0 : ℝ), |f s|) * (∫ s in Ioi (0 : ℝ), |g s|)) := by linarith
          _ = _ := by rw [hsq]
      calc (Real.pi / 2) * (S.modeWeight k n₀ / (mesh k * (n₀ : ℝ)) * |finiteSineCoeff (mesh k) n₀ f| * |finiteSineCoeff (mesh k) n₀ g|)
          = (Real.pi / 2) * ((S.modeWeight k n₀ / (mesh k * (n₀ : ℝ))) * (|finiteSineCoeff (mesh k) n₀ f| * |finiteSineCoeff (mesh k) n₀ g|)) := by ring
        _ ≤ (Real.pi / 2) * ((S.Z₀ / S.b₀) * ((2 * mesh k / Real.pi) * ((∫ s in Ioi (0 : ℝ), |f s|) * (∫ s in Ioi (0 : ℝ), |g s|)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div₀ S.hZ₀ (S.modeWeight_bounds k n₀).2 S.hb₀ hbn0) hprod (by positivity) (div_nonneg S.hZ₀ S.hb₀.le)) (by positivity)
        _ = C_bdry * mesh k := by dsimp only [C_bdry]; field_simp [Real.pi_pos.ne']
    have hlt_eps : C_bdry * mesh k < ε / 4 := by
      have : Nat.ceil (4 * (C_bdry + 1) / ε) ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk2))
      have h2 : 4 * (C_bdry + 1) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (by exact_mod_cast this))
      unfold mesh; rw [mul_one_div, div_lt_iff₀ hk_pos]; linarith
    exact hbd1.trans_lt hlt_eps
  have hdisc_tail : |weightedSineBilinear (mesh k) (Finset.Icc (M_k + 1) N_k) (S.modeWeight k) f g| ≤
      (Real.pi * S.Z₀ / (2 * H)) * (Real.sqrt Nf * Real.sqrt Ng) := by
    have hI_pos : ∀ n ∈ Finset.Icc (M_k + 1) N_k, 1 ≤ n := fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega
    have hI_lb : ∀ n ∈ Finset.Icc (M_k + 1) N_k, H ≤ mesh k * (n : ℝ) := fun n hn => by
      have h1 : (M_k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have h2 : H * ((k : ℝ) + 1) < (M_k : ℝ) + 1 := Nat.lt_floor_add_one _
      unfold mesh; rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]; linarith
    have hf_le : ∫ s in (0 : ℝ)..(Real.pi / mesh k), (f s) ^ 2 ≤ Nf := by
      rw [intervalIntegral.integral_of_le hpiℓ]; exact setIntegral_mono_set hf_L2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
    have hg_le : ∫ s in (0 : ℝ)..(Real.pi / mesh k), (g s) ^ 2 ≤ Ng := by
      rw [intervalIntegral.integral_of_le hpiℓ]; exact setIntegral_mono_set hg_L2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
    refine (abs_weightedSineBilinear_le (mesh_pos k) hH_pos S.hZ₀ hI_pos hI_lb (fun n _ => S.modeWeight_bounds k n)
      hf_cont.continuousOn hg_cont.continuousOn).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hf_le) (Real.sqrt_le_sqrt hg_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by have := S.hZ₀; positivity)
  have hmid_dist : |weightedSineBilinear (mesh k) (Finset.Icc (n₀ + 1) M_k) (S.modeWeight k) f g -
      (Real.pi / 2) * ∫ b in Ioc S.b₀ H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b| < ε / 4 := by
    simpa [Real.dist_eq, n₀, M_k] using hK₁ k hk1
  have hcont_split : (Real.pi / 2) * ∫ b in Ioi S.b₀, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b =
      (Real.pi / 2) * (∫ b in Ioc S.b₀ H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b) +
      (Real.pi / 2) * (∫ b in Ioi H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b) := by
    rw [← mul_add, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hH_gt.le)), Ioc_union_Ioi_eq_Ioi hH_gt.le]
  rw [Real.dist_eq, hsplit_sum, hcont_split]
  set A := weightedSineBilinear (mesh k) {n₀} (S.modeWeight k) f g
  set B_mid := weightedSineBilinear (mesh k) (Finset.Icc (n₀ + 1) M_k) (S.modeWeight k) f g
  set I_mid := (Real.pi / 2) * ∫ b in Ioc S.b₀ H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b
  set C1 := weightedSineBilinear (mesh k) (Finset.Icc (M_k + 1) N_k) (S.modeWeight k) f g
  set C2 := (Real.pi / 2) * ∫ b in Ioi H, (S.Z_Dir b / b) * sineTransform f b * sineTransform g b
  rw [show A + B_mid + C1 - (I_mid + C2) = A + (B_mid - I_mid) + C1 - C2 by ring]
  have htri : |A + (B_mid - I_mid) + C1 - C2| ≤ |A| + |B_mid - I_mid| + |C1| + |C2| := by
    linarith [abs_sub (A + (B_mid - I_mid) + C1) C2, abs_add_le (A + (B_mid - I_mid)) C1, abs_add_le A (B_mid - I_mid)]
  have hC_sum : |C1| + |C2| ≤ M_tail / H := by
    calc |C1| + |C2| ≤ (Real.pi * S.Z₀ / (2 * H)) * (Real.sqrt Nf * Real.sqrt Ng) +
          (Real.pi * S.Z₀ / (2 * H)) * ((Nf + Ng) / 2) := add_le_add hdisc_tail hcont_tail
      _ = M_tail / H := by dsimp only [M_tail]; ring
  linarith

end WeightedSineBilinear

/-! ### Section 2: Deformed Derivative Features, Common `L²` Majorant, and `hgF_lim` -/

section DeformedFeatureTransfer

/-- Zero-extended cutoff deformed derivative feature `χ_k(x_k(s)) ∂_s[exp(-γ X(R_k(s)) - p E_k(s))]`. -/
def deformedFeatureDeriv (S : PhysicalSourceSequence) (k : ℕ) (γ p s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) then
    S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
      deriv (fun u => Real.exp (-γ * diracX S.C (S.e_canon k u) - p * S.E_q k u))
        (S.a_raw k * Real.cos (mesh k * s)) *
      (-(S.a_raw k * mesh k * Real.sin (mesh k * s)))
  else 0

/-- Exact chain-rule identity on `(0, π / mesh k)` for `deformedFeatureDeriv`. -/
lemma deformedFeatureDeriv_eq_chain (S : PhysicalSourceSequence) (k : ℕ) (γ p : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    deformedFeatureDeriv S k γ p s =
      S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
        Real.exp (-γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s) *
        (-(γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
            (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s) +
           p * deriv (S.E_pull k) s)) := by
  have hm := mesh_pos k
  have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
    (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
  have hcos_lt : |Real.cos (mesh k * s)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
  set x : ℝ := S.a_raw k * Real.cos (mesh k * s)
  have hx_open : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k) := by
    rw [abs_lt] at hcos_lt; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩
  have hxe : HasDerivAt (S.e_canon k) (deriv (S.e_canon k) x) x :=
    ((S.he_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt
  have hxE : HasDerivAt (S.E_q k) (deriv (S.E_q k) x) x :=
    ((S.hEq_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt
  have hcos_d : HasDerivAt (fun t => S.a_raw k * Real.cos (mesh k * t)) (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) s := by
    have h1 : HasDerivAt (fun t : ℝ => mesh k * t) (mesh k) s := by simpa using (hasDerivAt_id s).const_mul (mesh k)
    convert ((Real.hasDerivAt_cos (mesh k * s)).comp s h1).const_mul (S.a_raw k) using 1; ring
  have hR_der : deriv (S.R_pull k) s = deriv (S.e_canon k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) :=
    (hxe.comp s hcos_d).deriv
  have hE_der : deriv (S.E_pull k) s = deriv (S.E_q k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) :=
    (hxE.comp s hcos_d).deriv
  have hX_d := (hasDerivAt_diracX S.hC (S.he_pos_open k x hx_open)).comp x hxe
  have hF_d : HasDerivAt (fun u => Real.exp (-γ * diracX S.C (S.e_canon k u) - p * S.E_q k u))
      (Real.exp (-γ * diracX S.C (S.e_canon k x) - p * S.E_q k x) *
        (-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
          (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) - p * deriv (S.E_q k) x)) x :=
    ((hX_d.const_mul (-γ)).sub (hxE.const_mul p)).exp
  unfold deformedFeatureDeriv
  rw [if_pos hs, hF_d.deriv]
  change S.commonCutoff k x * (Real.exp (-γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s) *
      (-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
        (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.e_canon k) x) - p * deriv (S.E_q k) x)) *
      (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) = _
  rw [hR_der, hE_der]; ring

lemma deformedFeatureDeriv_continuousOn (S : PhysicalSourceSequence) (k : ℕ) (γ p : ℝ) :
    ContinuousOn (deformedFeatureDeriv S k γ p) (Icc 0 (Real.pi / mesh k)) := by
  have hspec := S.commonCutoff_spec k
  set a_lo := -(S.a_raw k) + S.commonWidth k
  set a_hi := S.a_raw k - S.commonWidth k
  have hsub : Icc a_lo a_hi ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) := fun x hx => ⟨by linarith [hx.1, hspec.1], by linarith [hx.2, hspec.1]⟩
  have hder_c : ContinuousOn (deriv (fun u => Real.exp (-γ * diracX S.C (S.e_canon k u) - p * S.E_q k u))) (Icc a_lo a_hi) := by
    have heq : EqOn (deriv (fun u => Real.exp (-γ * diracX S.C (S.e_canon k u) - p * S.E_q k u)))
        (fun x => Real.exp (-γ * diracX S.C (S.e_canon k x) - p * S.E_q k x) *
          (-γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.e_canon k x)) *
            (S.C / Real.sqrt (2 * S.C * S.e_canon k x)) * deriv (S.e_canon k) x) - p * deriv (S.E_q k) x)) (Icc a_lo a_hi) := fun x hx => by
      have hxe := ((S.he_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt
      have hxE := ((S.hEq_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt
      exact ((((hasDerivAt_diracX S.hC (S.he_pos_open k x (hsub hx))).comp x hxe).const_mul (-γ)).sub (hxE.const_mul p)).exp.deriv
    refine ContinuousOn.congr ?_ heq
    have he_b := (S.he_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩
    have hE_b := (S.hEq_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩
    have hsq_c : ContinuousOn (fun x => Real.sqrt (2 * S.C * S.e_canon k x)) (Icc a_lo a_hi) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul he_b)
    have hsq_ne : ∀ x ∈ Icc a_lo a_hi, Real.sqrt (2 * S.C * S.e_canon k x) ≠ 0 := fun x hx =>
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos S.hC) (S.he_pos_open k x (hsub hx)))).ne'
    exact (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul ((continuous_diracX S.C).comp_continuousOn he_b)).sub
        (continuousOn_const.mul hE_b))).mul
      ((continuousOn_const.mul (((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hsq_c))).mul
        (continuousOn_const.div hsq_c hsq_ne)).mul (((S.he_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub))).sub
        (continuousOn_const.mul (((S.hEq_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)))
  set H_x : ℝ → ℝ := fun x => S.commonCutoff k x * (if x ∈ Icc a_lo a_hi then
    deriv (fun u => Real.exp (-γ * diracX S.C (S.e_canon k u) - p * S.E_q k u)) x else 0)
  have hH_c : ContinuousOn H_x (Icc (-(S.a_raw k)) (S.a_raw k)) := by
    have h1 : ContinuousOn H_x (Icc a_lo a_hi) :=
      (hspec.2.2.1.continuous.continuousOn.mul hder_c).congr fun x hx => by dsimp only [H_x]; rw [if_pos hx]; rfl
    have h2 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_lo) :=
      continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inl hx.2), zero_mul]
    have h3 : ContinuousOn H_x (Icc a_hi (S.a_raw k)) :=
      continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inr hx.1), zero_mul]
    have h12 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_hi) := by
      rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1] : -(S.a_raw k) ≤ a_lo) (by linarith [hspec.1, hspec.2.1] : a_lo ≤ a_hi)).symm]
      exact h2.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1, hspec.2.1] : -(S.a_raw k) ≤ a_hi) (by linarith [hspec.1] : a_hi ≤ S.a_raw k)).symm]
    exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  have hg_img : ∀ s ∈ Icc (0 : ℝ) (Real.pi / mesh k), S.a_raw k * Real.cos (mesh k * s) ∈ Icc (-(S.a_raw k)) (S.a_raw k) := fun s _ => by
    have hc := Real.abs_cos_le_one (mesh k * s); rw [abs_le] at hc; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩
  have hcomp : ContinuousOn (fun s => H_x (S.a_raw k * Real.cos (mesh k * s)) * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))))
      (Icc 0 (Real.pi / mesh k)) :=
    (hH_c.comp (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn hg_img).mul (by fun_prop : Continuous _).continuousOn
  refine hcomp.congr fun s hs => ?_
  unfold deformedFeatureDeriv
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [if_pos hio]; dsimp only [H_x]
    by_cases hband : S.a_raw k * Real.cos (mesh k * s) ∈ Icc a_lo a_hi
    · rw [if_pos hband]
    · rw [if_neg hband]
      have hout : S.a_raw k * Real.cos (mesh k * s) ≤ a_lo ∨ a_hi ≤ S.a_raw k * Real.cos (mesh k * s) := by
        rw [Set.mem_Icc, not_and_or] at hband; rcases hband with h | h <;> [exact Or.inl (le_of_not_ge h); exact Or.inr (le_of_not_ge h)]
      rw [hspec.2.2.2.2.1 _ hout]; ring
  · rw [if_neg hio]
    have hsin0 : Real.sin (mesh k * s) = 0 := by
      rw [Set.mem_Ioo, not_and_or] at hio; rcases hio with h | h
      · have hs0 : s = 0 := le_antisymm (le_of_not_gt h) hs.1; simp [hs0]
      · have hsp : s = Real.pi / mesh k := le_antisymm hs.2 (le_of_not_gt h)
        rw [hsp, mul_div_cancel₀ _ (mesh_pos k).ne', Real.sin_pi]
    simp [hsin0]

/-- Common `L²(Ioi 0 × Ioi 0)` majorant `M(γ, s) = e^{-γ/2} e^{-p c_* s²} (8π² C e⁻¹ r_*(s) + p s / C)`. -/
def deformedFeatureMajorant (S : PhysicalSourceSequence) (p γ s : ℝ) : ℝ :=
  Real.exp (-γ / 2) * Real.exp (-p * S.c_star * s ^ 2) *
    (8 * Real.pi ^ 2 * S.C * Real.exp (-1) * rStar S.A₀ s + p * (s / S.C))

lemma deformedFeatureMajorant_nonneg (S : PhysicalSourceSequence) {p γ s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    0 ≤ deformedFeatureMajorant S p γ s := by
  unfold deformedFeatureMajorant
  have := rStar_nonneg S.hA₀ hs; have := S.hC; positivity

/-- Uniform pointwise bound `|deformedFeatureDeriv S k γ p s| ≤ deformedFeatureMajorant S p γ s`
for ALL `k : ℕ`, `γ > 0`, `p > 0`, `s > 0`. -/
lemma abs_deformedFeatureDeriv_le (S : PhysicalSourceSequence) (k : ℕ) {γ p s : ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (hs : 0 < s) :
    |deformedFeatureDeriv S k γ p s| ≤ deformedFeatureMajorant S p γ s := by
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [deformedFeatureDeriv_eq_chain S k γ p hio]
    have hm := mesh_pos k
    have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hio.1)
      (by have := mul_lt_mul_of_pos_left hio.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
    have hcos_lt : |Real.cos (mesh k * s)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
    have hx_open : S.a_raw k * Real.cos (mesh k * s) ∈ Ioo (-(S.a_raw k)) (S.a_raw k) := by
      rw [abs_lt] at hcos_lt; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩
    have hR_pos : 0 < S.R_pull k s := S.he_pos_open k _ hx_open
    have hX_ge1 : 1 ≤ diracX S.C (S.R_pull k s) := one_le_diracX S.C (S.R_pull k s)
    have hX'_bd := diracX_deriv_div_le S.hC hR_pos
    have hχ_bd := (S.commonCutoff_spec k).2.2.2.1 (S.a_raw k * Real.cos (mesh k * s))
    have hE_lb : S.c_star * s ^ 2 ≤ S.E_pull k s := S.hE_lb k s hio
    have hR'_bd : |deriv (S.R_pull k) s| ≤ rStar S.A₀ s := S.hR_deriv_bd k s hio
    have hE'_bd : |deriv (S.E_pull k) s| ≤ s / S.C := S.hE_deriv_bd k s hio
    have hte : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t / 2) ≤ 2 * Real.exp (-1) := fun t _ => by
      have h1 : t / 2 ≤ Real.exp (t / 2 - 1) := by linarith [Real.add_one_le_exp (t / 2 - 1)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t / 2)).le
      rw [← Real.exp_add, show t / 2 - 1 + -t / 2 = -1 by ring] at h2; linarith
    have hγX_exp : γ * diracX S.C (S.R_pull k s) * Real.exp (-γ * diracX S.C (S.R_pull k s)) ≤ 2 * Real.exp (-1) * Real.exp (-γ / 2) := by
      set t := γ * diracX S.C (S.R_pull k s)
      have ht_ge : γ ≤ t := by dsimp only [t]; nlinarith
      rw [show -γ * diracX S.C (S.R_pull k s) = -t by dsimp only [t]; ring,
        show Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul (hte t (by linarith)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    have hexp_γ : Real.exp (-γ * diracX S.C (S.R_pull k s)) ≤ Real.exp (-γ / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp_E : Real.exp (-p * S.E_pull k s) ≤ Real.exp (-p * S.c_star * s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_mul, abs_mul, abs_of_nonneg hχ_bd.1, abs_of_nonneg (Real.exp_pos _).le, abs_neg, mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) hχ_bd.2).trans ?_
    rw [show Real.exp (-γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s) =
        Real.exp (-γ * diracX S.C (S.R_pull k s)) * Real.exp (-p * S.E_pull k s) by
      rw [show -γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s = -γ * diracX S.C (S.R_pull k s) + -p * S.E_pull k s by ring, Real.exp_add]]
    have htri : |γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
          (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s) + p * deriv (S.E_pull k) s| ≤
        γ * (4 * Real.pi ^ 2 * S.C * diracX S.C (S.R_pull k s)) * rStar S.A₀ s + p * (s / S.C) := by
      refine (abs_add_le _ _).trans ?_
      have h1 : |γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
            (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s)| ≤
          γ * (4 * Real.pi ^ 2 * S.C * diracX S.C (S.R_pull k s)) * rStar S.A₀ s := by
        rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_nonneg hX'_bd.1]
        have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul hX'_bd.2 hR'_bd (abs_nonneg _) (by have := S.hC; positivity)) hγ.le
        linarith
      have h2 : |p * deriv (S.E_pull k) s| ≤ p * (s / S.C) := by
        rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hE'_bd hp.le
      linarith
    calc Real.exp (-γ * diracX S.C (S.R_pull k s)) * Real.exp (-p * S.E_pull k s) * |_|
        ≤ Real.exp (-γ * diracX S.C (S.R_pull k s)) * Real.exp (-p * S.c_star * s ^ 2) *
            (γ * (4 * Real.pi ^ 2 * S.C * diracX S.C (S.R_pull k s)) * rStar S.A₀ s + p * (s / S.C)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_E (Real.exp_pos _).le) htri (abs_nonneg _) (by positivity)
      _ = Real.exp (-p * S.c_star * s ^ 2) *
            ((4 * Real.pi ^ 2 * S.C) * (γ * diracX S.C (S.R_pull k s) * Real.exp (-γ * diracX S.C (S.R_pull k s))) * rStar S.A₀ s +
             Real.exp (-γ * diracX S.C (S.R_pull k s)) * (p * (s / S.C))) := by ring
      _ ≤ Real.exp (-p * S.c_star * s ^ 2) *
            ((4 * Real.pi ^ 2 * S.C) * (2 * Real.exp (-1) * Real.exp (-γ / 2)) * rStar S.A₀ s +
             Real.exp (-γ / 2) * (p * (s / S.C))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγX_exp (by have := S.hC; positivity)) (rStar_nonneg S.hA₀ hs.le))
            (mul_le_mul_of_nonneg_right hexp_γ (by have := S.hC; positivity))) (Real.exp_pos _).le
      _ = deformedFeatureMajorant S p γ s := by unfold deformedFeatureMajorant; ring
  · unfold deformedFeatureDeriv; rw [if_neg hio, abs_zero]; exact deformedFeatureMajorant_nonneg S hp.le hs.le

/-- Square-integrability of `deformedFeatureMajorant S p γ` in `s ∈ (0, ∞)` with explicit `exp(-γ)` factor. -/
lemma integrableOn_sq_deformedFeatureMajorant (S : PhysicalSourceSequence) {p : ℝ} (hp : 0 < p) :
    ∃ C_s : ℝ, 0 ≤ C_s ∧
      ∀ γ : ℝ, IntegrableOn (fun s => (deformedFeatureMajorant S p γ s) ^ 2) (Ioi 0) volume ∧
        ∫ s in Ioi (0 : ℝ), (deformedFeatureMajorant S p γ s) ^ 2 ≤ C_s * Real.exp (-γ) := by
  set K : ℝ := 16 * Real.pi ^ 2 * S.C * Real.exp (-1) * S.A₀ + p / S.C
  have hK_nn : 0 ≤ K := by have := S.hC; have := S.hA₀; positivity
  set α : ℝ := p * S.c_star; have hα : 0 < α := mul_pos hp S.hc_star
  set C_s : ℝ := K ^ 2 * Real.exp ((4 * Real.pi + 3) ^ 2 / (8 * α))
  refine ⟨C_s, by positivity, fun γ => ?_⟩
  have hpt : ∀ s ∈ Ioi (0 : ℝ), ‖(deformedFeatureMajorant S p γ s) ^ 2‖ ≤ C_s * Real.exp (-γ) * Real.exp (-s) := fun s (hs : 0 < s) => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs_exp : s ≤ Real.exp ((2 * Real.pi + 1) * s) :=
      (by linarith [Real.add_one_le_exp s] : s ≤ Real.exp s).trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    have hpoly : 8 * Real.pi ^ 2 * S.C * Real.exp (-1) * rStar S.A₀ s + p * (s / S.C) ≤ K * Real.exp ((2 * Real.pi + 1) * s) := by
      have h1 := rStar_le_exp S.hA₀ hs.le
      have h2 : p * (s / S.C) ≤ (p / S.C) * Real.exp ((2 * Real.pi + 1) * s) := by
        rw [show p * (s / S.C) = (p / S.C) * s by ring]; exact mul_le_mul_of_nonneg_left hs_exp (by have := S.hC; positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * Real.pi ^ 2 * S.C * Real.exp (-1) by have := S.hC; positivity)
      dsimp only [K]; linarith
    have hmaj_le : deformedFeatureMajorant S p γ s ≤ Real.exp (-γ / 2) * Real.exp (-α * s ^ 2) * (K * Real.exp ((2 * Real.pi + 1) * s)) := by
      unfold deformedFeatureMajorant; rw [show -p * S.c_star * s ^ 2 = -α * s ^ 2 by dsimp only [α]; ring]
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have hsq_le : (deformedFeatureMajorant S p γ s) ^ 2 ≤ K ^ 2 * Real.exp (-γ) * Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s) := by
      refine (pow_le_pow_left₀ (deformedFeatureMajorant_nonneg S hp.le hs.le) hmaj_le 2).trans_eq ?_
      have he1 : Real.exp (-γ / 2) ^ 2 = Real.exp (-γ) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : (Real.exp (-α * s ^ 2) * Real.exp ((2 * Real.pi + 1) * s)) ^ 2 = Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s) := by rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      calc (Real.exp (-γ / 2) * Real.exp (-α * s ^ 2) * (K * Real.exp ((2 * Real.pi + 1) * s))) ^ 2
          = K ^ 2 * Real.exp (-γ / 2) ^ 2 * (Real.exp (-α * s ^ 2) * Real.exp ((2 * Real.pi + 1) * s)) ^ 2 := by ring
        _ = _ := by rw [he1, he2]
    have hexp_q : Real.exp (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s) ≤ Real.exp ((4 * Real.pi + 3) ^ 2 / (8 * α)) * Real.exp (-s) := by
      rw [← Real.exp_add, show (4 * Real.pi + 3) ^ 2 / (8 * α) + -s = (4 * Real.pi + 3) ^ 2 / (8 * α) - s by ring]
      exact Real.exp_le_exp.mpr (by
        have hsq : 0 ≤ (4 * α * s - (4 * Real.pi + 3)) ^ 2 / (8 * α) := by positivity
        have hid : (4 * Real.pi + 3) ^ 2 / (8 * α) - s - (-2 * α * s ^ 2 + (4 * Real.pi + 2) * s) = (4 * α * s - (4 * Real.pi + 3)) ^ 2 / (8 * α) := by field_simp [hα.ne']; ring
        linarith)
    exact (hsq_le.trans (mul_le_mul_of_nonneg_left hexp_q (by positivity))).trans_eq (by dsimp only [C_s]; ring)
  have hdom : IntegrableOn (fun s => C_s * Real.exp (-γ) * Real.exp (-s)) (Ioi 0) volume := by
    simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (C_s * Real.exp (-γ))
  have hint : IntegrableOn (fun s => (deformedFeatureMajorant S p γ s) ^ 2) (Ioi 0) volume :=
    hdom.mono' (by unfold deformedFeatureMajorant rStar diracRhoS; fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint hdom measurableSet_Ioi fun s hs => by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hpt s hs
  have he1 : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    simpa [neg_one_mul] using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)
  rw [integral_const_mul, he1, mul_one] at hle; exact hle

/-- Pointwise convergence `deformedFeatureDeriv S k γ p s → gammaFeatureDeriv S.C γ p s` for every `γ, p, s > 0`. -/
lemma deformedFeatureDeriv_tendsto_pointwise (S : PhysicalSourceSequence) {γ p s : ℝ}
    (_hγ : 0 < γ) (_hp : 0 < p) (hs : 0 < s) :
    Tendsto (fun k => deformedFeatureDeriv S k γ p s) atTop (𝓝 (gammaFeatureDeriv S.C γ p s)) := by
  have hev_io : ∀ᶠ k : ℕ in atTop, s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) := by
    have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
    exact (ht.eventually (Filter.eventually_gt_atTop s)).mono fun k hk => ⟨hs, by rw [pi_div_mesh]; exact hk⟩
  have hχ_lim : Tendsto (fun k => S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((S.commonCutoff_eventually_one hs).mono fun _ h => h.symm)
  have hR_lim : Tendsto (fun k => S.R_pull k s) atTop (𝓝 (diracEnergyS S.C s)) := S.hR_lim s hs
  have hR'_lim : Tendsto (fun k => deriv (S.R_pull k) s) atTop (𝓝 (s / S.C)) := S.hR'_lim s hs
  have hE_lim : Tendsto (fun k => S.E_pull k s) atTop (𝓝 (diracEnergyS S.C s)) := S.hE_lim s hs
  have hE'_lim : Tendsto (fun k => deriv (S.E_pull k) s) atTop (𝓝 (s / S.C)) := S.hE'_lim s hs
  have hsq_lim : Tendsto (fun k => Real.sqrt (2 * S.C * S.R_pull k s)) atTop (𝓝 s) := by
    have h1 := (hR_lim.const_mul (2 * S.C)).sqrt
    rwa [show 2 * S.C * diracEnergyS S.C s = s ^ 2 by unfold diracEnergyS; field_simp [S.hC.ne'], Real.sqrt_sq hs.le] at h1
  have hX_lim : Tendsto (fun k => diracX S.C (S.R_pull k s)) atTop (𝓝 (Real.cosh (2 * Real.pi * s))) := by
    simpa [diracX_energyS S.hC hs.le] using ((continuous_diracX S.C).tendsto _).comp hR_lim
  have hexp_lim : Tendsto (fun k => Real.exp (-γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s))
      atTop (𝓝 (Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS S.C s))) :=
    (Real.continuous_exp.tendsto _).comp ((hX_lim.const_mul (-γ)).sub (hE_lim.const_mul p))
  have hsh_lim : Tendsto (fun k => 2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
        (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s)
      atTop (𝓝 (2 * Real.pi * Real.sinh (2 * Real.pi * s))) := by
    have h1 := ((((Real.continuous_sinh.tendsto _).comp (hsq_lim.const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).mul
      ((tendsto_const_nhds (x := S.C)).div hsq_lim hs.ne')).mul hR'_lim
    convert h1 using 1; field_simp [S.hC.ne', hs.ne']
  have hbr_lim := ((hsh_lim.const_mul γ).add (hE'_lim.const_mul p)).neg
  have hprod := (hχ_lim.mul hexp_lim).mul hbr_lim
  refine (hprod.congr' (hev_io.mono fun k hk => (deformedFeatureDeriv_eq_chain S k γ p hk).symm)).trans (le_of_eq ?_)
  congr 1; unfold gammaFeatureDeriv; ring

private lemma aestronglyMeasurable_deformedFeatureDeriv (S : PhysicalSourceSequence) (k : ℕ) (γ p : ℝ) :
    AEStronglyMeasurable (deformedFeatureDeriv S k γ p) (volume.restrict (Ioi 0)) := by
  have heq : deformedFeatureDeriv S k γ p = Set.indicator (Ioo 0 (Real.pi / mesh k)) (deformedFeatureDeriv S k γ p) := by
    ext s; by_cases h : s ∈ Ioo 0 (Real.pi / mesh k)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; unfold deformedFeatureDeriv; rw [if_neg h]
  rw [heq]
  exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
    (((deformedFeatureDeriv_continuousOn S k γ p).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)).mono_measure Measure.restrict_le_self

private lemma sqrt_integral_deformedFeatureDeriv_le (S : PhysicalSourceSequence) (k : ℕ)
    {γ p C_p : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hMp : IntegrableOn (fun s => (deformedFeatureMajorant S p γ s) ^ 2) (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ), (deformedFeatureMajorant S p γ s) ^ 2 ≤ C_p * Real.exp (-γ)) :
    Real.sqrt (∫ s in (0 : ℝ)..(Real.pi / mesh k), (deformedFeatureDeriv S k γ p s) ^ 2) ≤
      Real.sqrt C_p * Real.exp (-γ / 2) := by
  have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le (mesh_pos k).le
  rw [intervalIntegral.integral_of_le hpiℓ]
  have hint_d : IntegrableOn (fun s => (deformedFeatureDeriv S k γ p s) ^ 2) (Ioc 0 (Real.pi / mesh k)) volume :=
    ((deformedFeatureDeriv_continuousOn S k γ p).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle1 : ∫ s in Ioc 0 (Real.pi / mesh k), (deformedFeatureDeriv S k γ p s) ^ 2 ≤ C_p * Real.exp (-γ) :=
    ((setIntegral_mono_on hint_d (hMp.1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs => by
      rw [← sq_abs (deformedFeatureDeriv S k γ p s)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_deformedFeatureDeriv_le S k hγ hp hs.1) 2).trans
      (setIntegral_mono_set hMp.1 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1))).trans hMp.2
  have hCp_nn : 0 ≤ C_p := nonneg_of_mul_nonneg_left
    ((setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _).trans hMp.2) (Real.exp_pos _)
  refine (Real.sqrt_le_sqrt hle1).trans_eq ?_
  rw [Real.sqrt_mul hCp_nn, show Real.exp (-γ) = Real.exp (-γ / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Strong `L²` convergence `∫_0^{π/mesh k} (deformedFeatureDeriv S k γ p s - gammaFeatureDeriv S.C γ p s)² ds → 0`. -/
lemma deformedFeatureDeriv_L2_tendsto (S : PhysicalSourceSequence) {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..(Real.pi / mesh k),
      (deformedFeatureDeriv S k γ p s - gammaFeatureDeriv S.C γ p s) ^ 2) atTop (𝓝 0) := by
  rcases integrableOn_sq_deformedFeatureMajorant S hp with ⟨_, _, hmaj⟩
  have hdom : IntegrableOn (fun s => 2 * (deformedFeatureMajorant S p γ s) ^ 2 + 2 * (gammaFeatureDeriv S.C γ p s) ^ 2) (Ioi 0) volume :=
    ((hmaj γ).1.const_mul 2).add (((gammaFeature_gammaFirst_bound (B_max := p) S.hC hp.le le_rfl).2.1 γ hγ).const_mul 2)
  have hbd_pt : ∀ k : ℕ, ∀ s ∈ Ioi (0 : ℝ),
      ‖(deformedFeatureDeriv S k γ p s - gammaFeatureDeriv S.C γ p s) ^ 2‖ ≤
        2 * (deformedFeatureMajorant S p γ s) ^ 2 + 2 * (gammaFeatureDeriv S.C γ p s) ^ 2 := fun k s hs => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : (deformedFeatureDeriv S k γ p s) ^ 2 ≤ (deformedFeatureMajorant S p γ s) ^ 2 := by
      rw [← sq_abs (deformedFeatureDeriv S k γ p s)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_deformedFeatureDeriv_le S k hγ hp hs) 2
    nlinarith [sq_nonneg (deformedFeatureDeriv S k γ p s + gammaFeatureDeriv S.C γ p s)]
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun s => (deformedFeatureDeriv S k γ p s - gammaFeatureDeriv S.C γ p s) ^ 2)
      (volume.restrict (Ioi 0)) := fun k =>
    ((aestronglyMeasurable_deformedFeatureDeriv S k γ p).sub
      (by unfold gammaFeatureDeriv diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable).pow 2
  have hIoi : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), (deformedFeatureDeriv S k γ p s - gammaFeatureDeriv S.C γ p s) ^ 2) atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ))
      (fun s => 2 * (deformedFeatureMajorant S p γ s) ^ 2 + 2 * (gammaFeatureDeriv S.C γ p s) ^ 2) hmeas_k hdom
      (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          simpa using ((deformedFeatureDeriv_tendsto_pointwise S hγ hp hs).sub (tendsto_const_nhds (x := gammaFeatureDeriv S.C γ p s))).pow 2)
    simpa using hlim
  refine squeeze_zero (fun k => intervalIntegral.integral_nonneg (div_nonneg Real.pi_pos.le (mesh_pos k).le) fun _ _ => sq_nonneg _) ?_ hIoi
  intro k; rw [intervalIntegral.integral_of_le (div_nonneg Real.pi_pos.le (mesh_pos k).le)]
  exact setIntegral_mono_set (hdom.mono' (hmeas_k k) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k))))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)

private lemma continuousOn_finiteSineCoeff_deformedFeatureDeriv (S : PhysicalSourceSequence)
    (k n : ℕ) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun γ : ℝ => finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ p)) (Ioi 0) := by
  have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le (mesh_pos k).le
  have hrew : ∀ γ : ℝ, finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ p) =
      Real.sqrt (2 * mesh k / Real.pi) * ∫ s in Ioo (0 : ℝ) (Real.pi / mesh k), Real.sin (mesh k * (n : ℝ) * s) * deformedFeatureDeriv S k γ p s := fun γ => by
    unfold finiteSineCoeff; rw [intervalIntegral.integral_of_le hpiℓ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine (continuousOn_const.mul (continuousOn_of_dominated (μ := volume.restrict (Ioo 0 (Real.pi / mesh k)))
    (F := fun γ s => Real.sin (mesh k * (n : ℝ) * s) * deformedFeatureDeriv S k γ p s)
    (bound := fun s => deformedFeatureMajorant S p 0 s)
    (fun γ _ => (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (deformedFeatureDeriv_continuousOn S k γ p)).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (fun γ (hγ : 0 < γ) => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans <| (abs_deformedFeatureDeriv_le S k hγ hp hs.1).trans ?_
      unfold deformedFeatureMajorant
      have hs1 : 0 < s := hs.1
      have hnn : 0 ≤ Real.exp (-p * S.c_star * s ^ 2) * (8 * Real.pi ^ 2 * S.C * Real.exp (-1) * rStar S.A₀ s + p * (s / S.C)) := by
        have := rStar_nonneg S.hA₀ hs1.le; have := S.hC; positivity
      have he : Real.exp (-γ / 2) ≤ Real.exp (-(0 : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
      nlinarith)
    (((by unfold deformedFeatureMajorant rStar diracRhoS; fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine (Continuous.continuousOn (f := fun γ : ℝ => Real.sin (mesh k * (n : ℝ) * s) *
            (S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
              Real.exp (-γ * diracX S.C (S.R_pull k s) - p * S.E_pull k s) *
              (-(γ * (2 * Real.pi * Real.sinh (2 * Real.pi * Real.sqrt (2 * S.C * S.R_pull k s)) *
                  (S.C / Real.sqrt (2 * S.C * S.R_pull k s)) * deriv (S.R_pull k) s) +
                 p * deriv (S.E_pull k) s)))) (by fun_prop)).congr fun γ _ => by
          rw [deformedFeatureDeriv_eq_chain S k γ p hs]))).congr fun γ _ => by
      dsimp only [Pi.mul_apply]; exact hrew γ

/-- Exact identity expressing `∑_n P_k.physicalQMat S T n n` via `weightedSineBilinear` of `deformedFeatureDeriv`. -/
theorem physicalQMat_sum_eq_weightedSineBilinear (S : PhysicalSourceSequence) (k : ℕ)
    {S_arc T_arc : ℝ} (hS : 0 < S_arc) (hT : 0 < T_arc) :
    ∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalQMat (S_arc : ℂ) (T_arc : ℂ) n n =
      (((1 / Real.pi ^ 2) * (Real.pi / (2 * S.C)) *
        ∫ γ in Ioi (0 : ℝ), weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k)
          (deformedFeatureDeriv S k γ S_arc) (deformedFeatureDeriv S k γ T_arc) : ℝ) : ℂ) := by
  set P := S.toPhysicalData k
  have hm := mesh_pos k
  have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le hm.le
  have hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / mesh k), P.h_q (P.a_raw * Real.cos (mesh k * s)) ≠ 0 := fun s hs => by
    have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
      (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
    have hcos_lt : |Real.cos (mesh k * s)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
    rw [abs_lt] at hcos_lt; dsimp only [P, PhysicalSourceSequence.toPhysicalData]
    exact (S.hhq_pos_open k _ ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩).ne'
  have he_pos : ∀ x ∈ Icc P.a_lo P.a_hi, 0 < P.e_canon x := fun x hx =>
    S.he_pos_open k x ⟨lt_of_lt_of_le P.ha_lo hx.1, lt_of_le_of_lt hx.2 P.ha_hi⟩
  have hdiag : ∀ n : P.I, P.physicalQMat (S_arc : ℂ) (T_arc : ℂ) n n =
      (((1 / Real.pi ^ 2) * (Real.pi / (2 * S.C)) *
        ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) * (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
          finiteSineCoeff (mesh k) n.1 (deformedFeatureDeriv S k γ S_arc) *
          finiteSineCoeff (mesh k) n.1 (deformedFeatureDeriv S k γ T_arc) : ℝ) : ℂ) := fun n => by
    have h0 := physicalQMat_diag_eq_sine_integral_interior P hm hS hT (S.modeWeight_bounds k n.1).1
      (S.he_cont k) (S.hEq_cont k) (S.hr_fac k) hhq_ne he_pos (S.he_C1 k) (S.hEq_C1 k) (n := n)
    rw [h0]; congr 1; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_
    have hint_eq : ∀ p : ℝ,
        ∫ s in (0 : ℝ)..(Real.pi / mesh k), P.χ (P.a_raw * Real.cos (mesh k * s)) * Real.sin (mesh k * (n.1 : ℝ) * s) *
            ((if P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi then
              deriv (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u)) (P.a_raw * Real.cos (mesh k * s)) else 0) *
              (-(P.a_raw * mesh k * Real.sin (mesh k * s)))) =
        ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedFeatureDeriv S k γ p s := fun p => by
      rw [intervalIntegral.integral_of_le hpiℓ, intervalIntegral.integral_of_le hpiℓ,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      unfold deformedFeatureDeriv; rw [if_pos hs]
      by_cases hb : P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi
      · rw [if_pos hb]; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; ring
      · rw [if_neg hb]
        have hout : P.a_raw * Real.cos (mesh k * s) ∉ Ioo P.a_lo P.a_hi := fun h => hb ⟨h.1.le, h.2.le⟩
        have hχ0 := P.hχ_supp _ hout
        dsimp only [P, PhysicalSourceSequence.toPhysicalData] at hχ0 ⊢
        rw [hχ0]; ring
    rw [hint_eq S_arc, hint_eq T_arc]
    unfold finiteSineCoeff
    have hsq : Real.sqrt (2 * mesh k / Real.pi) * Real.sqrt (2 * mesh k / Real.pi) = 2 * mesh k / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    dsimp only [P, PhysicalSourceSequence.toPhysicalData]
    calc mesh k * S.modeWeight k n.1 / (mesh k * (n.1 : ℝ)) *
            (∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedFeatureDeriv S k γ S_arc s) *
            (∫ r in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * r) * deformedFeatureDeriv S k γ T_arc r)
        = (Real.pi / 2) * (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * (2 * mesh k / Real.pi) *
            ((∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedFeatureDeriv S k γ S_arc s) *
             (∫ r in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * r) * deformedFeatureDeriv S k γ T_arc r)) := by
          field_simp [Real.pi_pos.ne', hm.ne']
      _ = (Real.pi / 2) * (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
            (Real.sqrt (2 * mesh k / Real.pi) * Real.sqrt (2 * mesh k / Real.pi)) *
            ((∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedFeatureDeriv S k γ S_arc s) *
             (∫ r in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * r) * deformedFeatureDeriv S k γ T_arc r)) := by rw [hsq]
      _ = _ := by ring
  rcases integrableOn_sq_deformedFeatureMajorant S hS with ⟨CS, hCS_nn, hMS⟩
  rcases integrableOn_sq_deformedFeatureMajorant S hT with ⟨CT, hCT_nn, hMT⟩
  have hint_n : ∀ n ∈ S.headIdx k,
      IntegrableOn (fun γ => (Real.pi / 2) * (S.modeWeight k n / (mesh k * (n : ℝ))) *
        finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ S_arc) *
        finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ T_arc)) (Ioi 0) volume := fun n hn => by
    have hdom : IntegrableOn (fun γ => (Real.pi * S.Z₀ / (2 * S.b₀)) * Real.sqrt CS * Real.sqrt CT * Real.exp (-γ)) (Ioi 0) volume := by
      simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    have hmeas_fc : ∀ {p : ℝ}, 0 < p → AEStronglyMeasurable (fun γ => finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ p)) (volume.restrict (Ioi 0)) := fun hp =>
      (continuousOn_finiteSineCoeff_deformedFeatureDeriv S k n hp).aestronglyMeasurable measurableSet_Ioi
    exact hdom.mono' (((aestronglyMeasurable_const.mul (hmeas_fc hS)).mul (hmeas_fc hT)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun γ (hγ : 0 < γ) => by
        rw [Real.norm_eq_abs]
        have h1 := abs_weightedSineBilinear_le hm S.hb₀ S.hZ₀
          (I := {n}) (fun m hm' => by rw [Finset.mem_singleton.mp hm']; exact (S.headIdx_mem_bounds k hn).1)
          (fun m hm' => by rw [Finset.mem_singleton.mp hm']; exact (S.headIdx_mem_bounds k hn).2.1)
          (fun m _ => S.modeWeight_bounds k m)
          (deformedFeatureDeriv_continuousOn S k γ S_arc) (deformedFeatureDeriv_continuousOn S k γ T_arc)
        unfold weightedSineBilinear at h1; rw [Finset.sum_singleton, ← mul_assoc, ← mul_assoc] at h1
        have hS_sq := sqrt_integral_deformedFeatureDeriv_le S k hγ hS (hMS γ)
        have hT_sq := sqrt_integral_deformedFeatureDeriv_le S k hγ hT (hMT γ)
        calc |(Real.pi / 2) * (S.modeWeight k n / (mesh k * (n : ℝ))) *
                finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ S_arc) *
                finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ T_arc)|
            ≤ (Real.pi * S.Z₀ / (2 * S.b₀)) * (Real.sqrt CS * Real.exp (-γ / 2)) * (Real.sqrt CT * Real.exp (-γ / 2)) :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hS_sq (by have := S.hb₀; have := S.hZ₀; positivity)) hT_sq (Real.sqrt_nonneg _) (by have := S.hb₀; have := S.hZ₀; positivity))
          _ = (Real.pi * S.Z₀ / (2 * S.b₀)) * Real.sqrt CS * Real.sqrt CT * (Real.exp (-γ / 2) * Real.exp (-γ / 2)) := by ring
          _ = _ := by rw [← Real.exp_add, show -γ / 2 + -γ / 2 = -γ by ring]))
  rw [Finset.sum_congr rfl fun n _ => hdiag n, ← Complex.ofReal_sum]; congr 1
  rw [← Finset.mul_sum]; congr 1
  have hsum_att : ∑ n : P.I, ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) * (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
      finiteSineCoeff (mesh k) n.1 (deformedFeatureDeriv S k γ S_arc) *
      finiteSineCoeff (mesh k) n.1 (deformedFeatureDeriv S k γ T_arc) =
    ∑ n ∈ S.headIdx k, ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) * (S.modeWeight k n / (mesh k * (n : ℝ))) *
      finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ S_arc) *
      finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ T_arc) := by
    exact Finset.sum_coe_sort (S.headIdx k) (fun n => ∫ γ in Ioi (0 : ℝ),
      (Real.pi / 2) * (S.modeWeight k n / (mesh k * (n : ℝ))) *
        finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ S_arc) *
        finiteSineCoeff (mesh k) n (deformedFeatureDeriv S k γ T_arc))
  rw [hsum_att, ← integral_finset_sum _ hint_n]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_
  unfold weightedSineBilinear; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **Diagonal Quadratic Mean Convergence (`hgF_lim`):**
derives the finite-head diagonal quadratic mean limit directly from `PhysicalSourceSequence`. -/
theorem physicalQMat_sum_tendsto_featureMean (S : PhysicalSourceSequence)
    {S_arc T_arc : ℝ} (hS : 0 < S_arc) (hT : 0 < T_arc) :
    Tendsto (fun k => ∑ n : (S.toPhysicalData k).I, (S.toPhysicalData k).physicalQMat (S_arc : ℂ) (T_arc : ℂ) n n)
      atTop (𝓝 (physicalFeatureMean S.C S.b₀ S.Z_Dir S_arc T_arc : ℂ)) := by
  suffices hR : Tendsto (fun k => (1 / Real.pi ^ 2) * (Real.pi / (2 * S.C)) *
      ∫ γ in Ioi (0 : ℝ), weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k)
        (deformedFeatureDeriv S k γ S_arc) (deformedFeatureDeriv S k γ T_arc))
      atTop (𝓝 (physicalFeatureMean S.C S.b₀ S.Z_Dir S_arc T_arc)) by
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hR).congr fun k =>
      (physicalQMat_sum_eq_weightedSineBilinear S k hS hT).symm
  unfold physicalFeatureMean
  refine (Tendsto.const_mul ((1 / Real.pi ^ 2) * (Real.pi / (2 * S.C))) ?_)
  rcases integrableOn_sq_deformedFeatureMajorant S hS with ⟨CS, hCS_nn, hMS⟩
  rcases integrableOn_sq_deformedFeatureMajorant S hT with ⟨CT, hCT_nn, hMT⟩
  have hdom : IntegrableOn (fun γ => (Real.pi * S.Z₀ / (2 * S.b₀)) * Real.sqrt CS * Real.sqrt CT * Real.exp (-γ)) (Ioi 0) volume := by
    simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun γ => (Real.pi * S.Z₀ / (2 * S.b₀)) * Real.sqrt CS * Real.sqrt CT * Real.exp (-γ)) ?_ hdom ?_ ?_
  · intro k
    unfold weightedSineBilinear
    exact (continuousOn_const.mul (continuousOn_finset_sum (S.headIdx k) fun n _ =>
      (continuousOn_const.mul (continuousOn_finiteSineCoeff_deformedFeatureDeriv S k n hS)).mul
        (continuousOn_finiteSineCoeff_deformedFeatureDeriv S k n hT))).aestronglyMeasurable measurableSet_Ioi
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    rw [Real.norm_eq_abs]
    have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le (mesh_pos k).le
    have h1 := abs_weightedSineBilinear_le (mesh_pos k) S.hb₀ S.hZ₀
      (fun n hn => (S.headIdx_mem_bounds k hn).1) (fun n hn => (S.headIdx_mem_bounds k hn).2.1)
      (fun n _ => S.modeWeight_bounds k n)
      (deformedFeatureDeriv_continuousOn S k γ S_arc) (deformedFeatureDeriv_continuousOn S k γ T_arc)
    have hS_sq := sqrt_integral_deformedFeatureDeriv_le S k hγ hS (hMS γ)
    have hT_sq := sqrt_integral_deformedFeatureDeriv_le S k hγ hT (hMT γ)
    calc |weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k)
            (deformedFeatureDeriv S k γ S_arc) (deformedFeatureDeriv S k γ T_arc)|
        ≤ (Real.pi * S.Z₀ / (2 * S.b₀)) * (Real.sqrt CS * Real.exp (-γ / 2)) * (Real.sqrt CT * Real.exp (-γ / 2)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hS_sq (by have := S.hb₀; have := S.hZ₀; positivity))
            hT_sq (Real.sqrt_nonneg _) (by have := S.hb₀; have := S.hZ₀; positivity))
      _ = (Real.pi * S.Z₀ / (2 * S.b₀)) * Real.sqrt CS * Real.sqrt CT * (Real.exp (-γ / 2) * Real.exp (-γ / 2)) := by ring
      _ = _ := by rw [← Real.exp_add, show -γ / 2 + -γ / 2 = -γ by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    have hBS := gammaFeature_gammaFirst_bound (B_max := S_arc) S.hC hS.le le_rfl
    have hBT := gammaFeature_gammaFirst_bound (B_max := T_arc) S.hC hT.le le_rfl
    exact weightedSineBilinear_headIdx_tendsto S
      (fun k => deformedFeatureDeriv_continuousOn S k γ S_arc)
      (fun k => deformedFeatureDeriv_continuousOn S k γ T_arc)
      (by unfold gammaFeatureDeriv diracEnergyS; fun_prop)
      (by unfold gammaFeatureDeriv diracEnergyS; fun_prop)
      (hBS.2.2.1 γ hγ) (hBT.2.2.1 γ hγ) (hBS.2.1 γ hγ) (hBT.2.1 γ hγ)
      (deformedFeatureDeriv_L2_tendsto S hγ hS) (deformedFeatureDeriv_L2_tendsto S hγ hT)

end DeformedFeatureTransfer

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
