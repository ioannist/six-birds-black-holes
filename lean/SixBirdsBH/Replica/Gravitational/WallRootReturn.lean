import SixBirdsBH.Replica.Gravitational.WallRootJoint

/-!
# Selected Physical Source, Ceiling-Head Target Instantiation, and WIDTH Return

Assembles the exact simultaneous full-ensemble mean and clipped-mode covariance root on the
selected physical source (`physicalSourcePoly`, `torusSpectrum`) at the literal ceiling head
`ceilHead D = ⌈12 * log D / log log D⌉₊` and Sobolev index `s = 12`:
1. Literal ceiling-head sublogarithmic scaling `ceilHead D / log D → 0`.
2. Prescribed four-primary target functionals (`rawTargetFunctional`, `capTargetFunctional`),
   literal cutoff mode weights `physicalModeWeight lam b₀ m = 1_{b₀ ≤ lam (m+1)} Z_sc(lam (m+1))`
   via `bohrEmptyScalarPartition`, exact ceil-cell vanishing below the cutoff, and exact
   `orthoQHermitePoly`-to-Chebyshev basis lift `dressedFourEval` with explicit
   `C_q (h + 1)^{4s + 6} exp(5 λ h)` mixed-`H^s` growth estimates (`rieszHead`, `rawTargetVec`,
   `capTargetVec`).
3. Measurability of the coefficient readout `X ↦ (ξ_total X).toSub.val` with both Hermitian-cyclic
   directions and pointwise chart-radius bound for every raw sample.
4. Separation of the deterministic prefix (`¬ prefixReady` giving `effJ0 = effJ = 1`,
   `effTheta = 1`, `effQ0 = sylvesterRef`) from the random failed-chart fallback.
5. Direct instantiation of the unrestricted two-tag WIDTH return (`physical_gram_width_return`,
   without requiring `0 < leadingOne hl p`), keeping `0 < leadingOne hl p` strictly confined to
   the conditional posterior-division clause (`permChart_physical_gram_width_return`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallRoot

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallChart
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
open scoped BigOperators ENNReal NNReal Topology Interval Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩

/-! ### 1. Literal Ceiling Head and Sublogarithmic Scaling -/

/-- Literal ceiling head `M_D = ⌈12 log D / log log D⌉₊`. -/
def ceilHead (D : ℕ) : ℕ :=
  Nat.ceil (12 * Real.log (D : ℝ) / Real.log (Real.log (D : ℝ)))

/-- Fixed dominating-mixed Sobolev index `s = 12` for the four-primary head space. -/
def physicalHeadSobolev : ℕ := 12

theorem physicalHeadSobolev_ge_three : 3 ≤ physicalHeadSobolev := by decide

theorem ceilHead_div_log_tendsto_zero {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    Tendsto (fun i => (ceilHead (D i) : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0) := by
  have hDr : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD
  have hlog : Tendsto (fun i => Real.log (D i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hDr
  have hloglog : Tendsto (fun i => Real.log (Real.log (D i : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have h1 : Tendsto (fun i => 12 * (Real.log (Real.log (D i : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hloglog).const_mul (12 : ℝ)
  have h2 : Tendsto (fun i => (Real.log (D i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  refine squeeze_zero' ?_ ?_ ((h1.add h2).mono_right (by simp only [add_zero]; exact le_rfl))
  · filter_upwards [hlog.eventually_gt_atTop 0] with i hl0
    exact div_nonneg (Nat.cast_nonneg _) hl0.le
  · filter_upwards [hlog.eventually_gt_atTop 0, hloglog.eventually_gt_atTop 0] with i hl0 hll0
    have hnn : 0 ≤ 12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) := by positivity
    have hlt := (Nat.ceil_lt_add_one hnn).le
    rw [div_le_iff₀ hl0]
    calc (ceilHead (D i) : ℝ) ≤ 12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) + 1 := hlt
      _ = (12 * (Real.log (Real.log (D i : ℝ)))⁻¹ + (Real.log (D i : ℝ))⁻¹) *
            Real.log (D i : ℝ) := by field_simp [hl0.ne', hll0.ne']

theorem complexLab_N_ge_one {lam : ℝ} (L : ComplexLaboratory lam) (i : ℕ) : 1 ≤ L.N i :=
  Nat.succ_le_of_lt ((L.size.positive i).trans (L.size.space i))

/-! ### 2. Prescribed Four-Primary Target Functionals and Mode Weights -/

/-- Scale `a_λ⁴ = (λ (1 - q)³)⁻²` for `q = exp(-λ)`. -/
def rawFourPrimaryScale (lam : ℝ) : ℝ :=
  ((lam * (1 - canonicalHeatQ lam) ^ 3) ^ 2)⁻¹

theorem rawFourPrimaryScale_pos {lam : ℝ} (hl : 0 < lam) : 0 < rawFourPrimaryScale lam := by
  have hq : 0 < 1 - canonicalHeatQ lam :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  unfold rawFourPrimaryScale; positivity

/-- Upper geodesic length window `R_λ = B + 1 + log⁺(1 / λ) / 64`. -/
def targetLengthCap (lam b₀ : ℝ) : ℝ :=
  b₀ + 1 + max (Real.log (1 / lam)) 0 / 64

theorem b₀_lt_targetLengthCap (lam b₀ : ℝ) : b₀ < targetLengthCap lam b₀ := by
  unfold targetLengthCap; linarith [le_max_right (Real.log (1 / lam)) 0]

/-- Exact cosine-Fourier cap filter `T_{λ, T_{m+1}}(b) = (1 / (2λ)) 1_{⌈b/λ⌉₊ = m+1}`. -/
def capModeFilter (lam : ℝ) (m : ℕ) (b : ℝ) : ℝ :=
  if Nat.ceil (b / lam) = m + 1 then (2 * lam)⁻¹ else 0

theorem cheb_cos_orthog (m k : ℕ) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if k = m + 1 then 2⁻¹ else 0 := by
  have hsplit : ∀ θ : ℝ, Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      2⁻¹ * Real.cos ((((m + 1 : ℕ) : ℝ) - (k : ℝ)) * θ) +
      2⁻¹ * Real.cos ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) * θ) := fun θ => by
    have h1 := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) ((k : ℝ) * θ)
    rw [sub_mul, add_mul]; linarith
  have hcos_int : ∀ a : ℤ, ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((a : ℝ) * θ) =
      if a = 0 then Real.pi else 0 := fun a => by
    by_cases ha : a = 0
    · subst ha; simp
    · rw [if_neg ha]
      have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
      have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t => Real.sin ((a : ℝ) * t) / (a : ℝ)) (Real.cos ((a : ℝ) * θ)) θ := fun θ _ => by
        have := (Real.hasDerivAt_sin ((a : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (a : ℝ))
        simpa [mul_comm, mul_div_cancel_left₀ _ haR] using this.div_const (a : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => Real.cos ((a : ℝ) * x)).intervalIntegrable _ _)]
      simp [Real.sin_int_mul_pi]
  rw [intervalIntegral.integral_congr (fun θ _ => hsplit θ),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ => 2⁻¹ * Real.cos ((((m + 1 : ℕ) : ℝ) - (k : ℝ)) * θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => 2⁻¹ * Real.cos ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) * θ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hminus : (((m + 1 : ℕ) : ℝ) - (k : ℝ)) = ((((m + 1 : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  have hplus : (((m + 1 : ℕ) : ℝ) + (k : ℝ)) = ((((m + 1 : ℕ) : ℤ) + (k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hminus, hplus, hcos_int, hcos_int, if_neg (by omega : ((m + 1 : ℕ) : ℤ) + (k : ℤ) ≠ 0)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hkm : k = m + 1
  · subst hkm; simp; field_simp [hpi]
  · rw [if_neg hkm, if_neg (by omega)]; simp

/-- Independently prescribed scalar mode weight `W_{m+1} = 1_{B ≤ λ(m+1)} Z_sc(λ(m+1))`. -/
def physicalModeWeight (lam b₀ : ℝ) (m : ℕ) : ℝ :=
  if b₀ ≤ lam * ((m + 1 : ℕ) : ℝ) then bohrEmptyScalarPartition (lam * ((m + 1 : ℕ) : ℝ)) else 0

theorem physicalModeWeight_ge_one {lam b₀ : ℝ} (h₀ : 0 < b₀) {m : ℕ}
    (hm : b₀ ≤ lam * ((m + 1 : ℕ) : ℝ)) :
    1 ≤ physicalModeWeight lam b₀ m := by
  unfold physicalModeWeight; rw [if_pos hm]
  exact (bohr_empty_scalar_partition_bound h₀ hm).1

theorem physicalModeWeight_eq_zero {lam b₀ : ℝ} {m : ℕ}
    (hm : lam * ((m + 1 : ℕ) : ℝ) < b₀) :
    physicalModeWeight lam b₀ m = 0 := by
  unfold physicalModeWeight; rw [if_neg (not_le.mpr hm)]

/-- Continuum 2D hyperbolic moduli / three-Wick packet input data for the four-primary raw and
cap Chebyshev-tensor functionals `L_λ(T_k)` and `A_{4,λ,b}(T_k)`. -/
structure FourPrimaryTargetData (lam b₀ : ℝ) where
  rawIntegral : (Fin 4 → ℕ) → ℝ
  rawConst : ℝ
  rawConst_nn : 0 ≤ rawConst
  rawBound : ∀ k : Fin 4 → ℕ,
    |rawIntegral k| ≤ rawConst * Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ))
  capKernel : (Fin 4 → ℕ) → ℝ → ℝ
  capProfile : ℝ → ℝ
  capKernel_meas : ∀ k : Fin 4 → ℕ,
    AEStronglyMeasurable (capKernel k) (volume.restrict (uIoc b₀ (targetLengthCap lam b₀)))
  capProfile_nn : ∀ b : ℝ, b₀ ≤ b → 0 ≤ capProfile b
  capProfile_int : IntervalIntegrable capProfile volume b₀ (targetLengthCap lam b₀)
  capBound : ∀ (k : Fin 4 → ℕ) (b : ℝ), b₀ ≤ b → b ≤ targetLengthCap lam b₀ →
    |capKernel k b| ≤ capProfile b * Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ))

/-- Raw four-primary functional `c_λ(T_k) = L_λ(T_k) / (a_λ⁴ Bcal)`. -/
def rawTargetFunctional (lam : ℝ) (L_lam : (Fin 4 → ℕ) → ℝ) (k : Fin 4 → ℕ) : ℝ :=
  L_lam k / (rawFourPrimaryScale lam * diskScale lam)

/-- Cap four-primary functional `d_λ(T_k; T_{m+1}) = a_λ⁻⁴ ∫_B^{R_λ} b Z_sc(b) A_{4,λ,b}(T_k) T_{λ,T_{m+1}}(b) db`. -/
def capTargetFunctional (lam b₀ : ℝ) (A4 : (Fin 4 → ℕ) → ℝ → ℝ) (k : Fin 4 → ℕ) (m : ℕ) : ℝ :=
  (rawFourPrimaryScale lam)⁻¹ *
    ∫ b in b₀..targetLengthCap lam b₀,
      b * bohrEmptyScalarPartition b * A4 k b * capModeFilter lam m b

theorem capTargetFunctional_eq_zero_of_le {lam b₀ : ℝ} (hl : 0 < lam)
    (A4 : (Fin 4 → ℕ) → ℝ → ℝ) (k : Fin 4 → ℕ) {m : ℕ}
    (hm : lam * ((m + 1 : ℕ) : ℝ) ≤ b₀) :
    capTargetFunctional lam b₀ A4 k m = 0 := by
  unfold capTargetFunctional
  have hle : b₀ ≤ targetLengthCap lam b₀ := (b₀_lt_targetLengthCap lam b₀).le
  rw [intervalIntegral.integral_of_le hle,
    setIntegral_eq_zero_of_forall_eq_zero (fun b hb => ?_), mul_zero]
  have hlt : ((m + 1 : ℕ) : ℝ) < b / lam := by
    rw [lt_div_iff₀ hl]; linarith [hb.1]
  have hne : Nat.ceil (b / lam) ≠ m + 1 := by
    intro heq
    have := Nat.le_ceil (b / lam)
    rw [heq] at this; linarith
  simp [capModeFilter, hne]

theorem abs_rawTargetFunctional_le {lam : ℝ} (hl : 0 < lam) {b₀ : ℝ}
    (td : FourPrimaryTargetData lam b₀) (k : Fin 4 → ℕ) :
    |rawTargetFunctional lam td.rawIntegral k| ≤
      (td.rawConst / (rawFourPrimaryScale lam * diskScale lam)) *
        Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ)) := by
  unfold rawTargetFunctional
  have hden : 0 < rawFourPrimaryScale lam * diskScale lam :=
    mul_pos (rawFourPrimaryScale_pos hl) (disk_pos hl)
  rw [abs_div, abs_of_pos hden, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (td.rawBound k) hden.le

theorem abs_capTargetFunctional_le {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (td : FourPrimaryTargetData lam b₀) :
    ∃ D_d : ℝ, 0 ≤ D_d ∧ ∀ (k : Fin 4 → ℕ) (m : ℕ),
      |capTargetFunctional lam b₀ td.capKernel k m| ≤
        D_d * Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ)) := by
  let R := targetLengthCap lam b₀
  have hle : b₀ ≤ R := (b₀_lt_targetLengthCap lam b₀).le
  have hR_pos : 0 < R := h₀.trans_le hle
  have hI_nn : 0 ≤ ∫ b in b₀..R, td.capProfile b :=
    intervalIntegral.integral_nonneg hle fun b hb => td.capProfile_nn b hb.1
  let D_d : ℝ := (rawFourPrimaryScale lam)⁻¹ *
    (R * cylinderBound b₀ * (2 * lam)⁻¹ * ∫ b in b₀..R, td.capProfile b)
  have ha_pos := rawFourPrimaryScale_pos hl
  have hcb_pos : 0 < cylinderBound b₀ := Real.exp_pos _
  refine ⟨D_d, by positivity, fun k m => ?_⟩
  unfold capTargetFunctional
  rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha_pos.le)
  have hf_meas : AEStronglyMeasurable
      (fun b => b * bohrEmptyScalarPartition b * td.capKernel k b * capModeFilter lam m b)
      (volume.restrict (uIoc b₀ R)) := by
    have hZ_eq : (fun b => bohrEmptyScalarPartition b) =ᵐ[volume.restrict (uIoc b₀ R)]
        fun b => bohrEmptyScalarPartition (max b₀ b) := by
      refine (ae_restrict_mem measurableSet_uIoc).mono fun b hb => ?_
      rw [uIoc_of_le hle] at hb
      dsimp only; rw [max_eq_right hb.1.le]
    have hZ_m : AEStronglyMeasurable bohrEmptyScalarPartition (volume.restrict (uIoc b₀ R)) :=
      (SoftClock.det_meas h₀).aestronglyMeasurable.congr hZ_eq.symm
    have hF_m : Measurable (capModeFilter lam m) := by
      unfold capModeFilter
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_id.div_const lam |>.nat_ceil) (measurableSet_singleton _)
    exact ((measurable_id.aestronglyMeasurable.mul hZ_m).mul (td.capKernel_meas k)).mul
      hF_m.aestronglyMeasurable
  let C_m : ℝ := R * cylinderBound b₀ * (2 * lam)⁻¹ *
    Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ))
  have hdom : ∀ b ∈ Icc b₀ R,
      ‖b * bohrEmptyScalarPartition b * td.capKernel k b * capModeFilter lam m b‖ ≤
        C_m * td.capProfile b := fun b hb => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hb_pos : 0 < b := h₀.trans_le hb.1
    have hZb := bohr_empty_scalar_partition_bound h₀ hb.1
    have hZle := cylinder_bound h₀ hb.1
    have hF_le : |capModeFilter lam m b| ≤ (2 * lam)⁻¹ := by
      unfold capModeFilter; split_ifs
      · rw [abs_of_pos (by positivity)]
      · simp; positivity
    have hK_le := td.capBound k b hb.1 hb.2
    rw [abs_of_pos hb_pos, abs_of_pos (by linarith : 0 < bohrEmptyScalarPartition b)]
    calc b * bohrEmptyScalarPartition b * |td.capKernel k b| * |capModeFilter lam m b|
        ≤ R * cylinderBound b₀ *
            (td.capProfile b * Real.exp (5 * lam * ((∑ r : Fin 4, k r : ℕ) : ℝ))) *
            (2 * lam)⁻¹ :=
          mul_le_mul (mul_le_mul (mul_le_mul hb.2 hZle (by linarith) hR_pos.le) hK_le
            (abs_nonneg _) (by positivity)) hF_le (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (td.capProfile_nn b hb.1) (by positivity)))
      _ = C_m * td.capProfile b := by dsimp only [C_m]; ring
  have hint_g : IntervalIntegrable (fun b => C_m * td.capProfile b) volume b₀ R :=
    td.capProfile_int.const_mul C_m
  have hint_f : IntervalIntegrable
      (fun b => b * bohrEmptyScalarPartition b * td.capKernel k b * capModeFilter lam m b)
      volume b₀ R :=
    hint_g.mono_fun' hf_meas ((ae_restrict_mem measurableSet_uIoc).mono fun b hb => by
      rw [uIoc_of_le hle] at hb; exact hdom b ⟨hb.1.le, hb.2⟩)
  rw [← Real.norm_eq_abs]
  calc ‖∫ b in b₀..R, b * bohrEmptyScalarPartition b * td.capKernel k b * capModeFilter lam m b‖
      ≤ ∫ b in b₀..R, ‖b * bohrEmptyScalarPartition b * td.capKernel k b * capModeFilter lam m b‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ b in b₀..R, C_m * td.capProfile b :=
        intervalIntegral.integral_mono_on hle hint_f.norm hint_g hdom
    _ = C_m * ∫ b in b₀..R, td.capProfile b := intervalIntegral.integral_const_mul _ _
    _ = _ := by dsimp only [C_m]; ring

/-! ### 3. Exact `orthoQHermitePoly`-to-Chebyshev Lift and Mixed-`H^s` Riesz Bounds -/

/-- Coefficient of `T_{|n - 2j|}(x / a)` in `orthoQHermitePoly lam n x`. -/
def qHermiteChebCoeff (lam : ℝ) (n j : ℕ) : ℝ :=
  let q := canonicalHeatQ lam
  Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹ *
    canonicalQChoose q n j

/-- Chebyshev degree `|n - 2j|` appearing in term `j` of `orthoQHermitePoly lam n`. -/
def qHermiteChebDeg (n j : ℕ) : ℕ :=
  Int.natAbs ((n : ℤ) - 2 * (j : ℤ))

/-- Exact evaluation of a four-variable functional given on Chebyshev tensors `T_{k₀} ⊗ ⋯ ⊗ T_{k₃}`
at the dressed `orthoQHermitePoly` tensor `e_{m₀} ⊗ ⋯ ⊗ e_{m₃}`. -/
def dressedFourEval (lam : ℝ) (φ : (Fin 4 → ℕ) → ℝ) (m : Fin 4 → ℕ) : ℝ :=
  ∑ j : ∀ r : Fin 4, Fin (m r + 1),
    (∏ r : Fin 4, qHermiteChebCoeff lam (m r) (j r).val) *
      φ (fun r => qHermiteChebDeg (m r) (j r).val)

theorem abs_dressedFourEval_le {lam K D_φ : ℝ} (hl : 0 < lam) (hK : 0 ≤ K) (hD : 0 ≤ D_φ)
    {φ : (Fin 4 → ℕ) → ℝ}
    (hφ : ∀ k : Fin 4 → ℕ, |φ k| ≤ D_φ * Real.exp (K * ((∑ r : Fin 4, k r : ℕ) : ℝ)))
    (m : Fin 4 → ℕ) :
    |dressedFourEval lam φ m| ≤
      D_φ * (canonicalHeatPochhammer lam ^ 12)⁻¹ *
        (((∑ r : Fin 4, m r : ℕ) : ℝ) + 1) ^ 4 *
        Real.exp (K * ((∑ r : Fin 4, m r : ℕ) : ℝ)) := by
  let B := canonicalHeatPochhammer lam
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hc_le : ∀ n j : ℕ, |qHermiteChebCoeff lam n j| ≤ (B ^ 3)⁻¹ := fun n j => by
    unfold qHermiteChebCoeff
    have hP := canonical_q_pochhammer_prefix_bounds lam hl n
    have hPpos : 0 < canonicalQPochhammerPrefix (canonicalHeatQ lam) n := hB.trans_le hP.1
    have hs_le : Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) *
        (canonicalQPochhammerPrefix (canonicalHeatQ lam) n)⁻¹ ≤ B⁻¹ := by
      have hsq1 : Real.sqrt (canonicalQPochhammerPrefix (canonicalHeatQ lam) n) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP.2
      exact ((mul_le_mul_of_nonneg_right hsq1 (inv_nonneg.mpr hPpos.le)).trans_eq (one_mul _)).trans
        (inv_anti₀ hB hP.1)
    have hqc_nn_le : 0 ≤ canonicalQChoose (canonicalHeatQ lam) n j ∧
        canonicalQChoose (canonicalHeatQ lam) n j ≤ (B ^ 2)⁻¹ := by
      unfold canonicalQChoose
      by_cases hjn : j ≤ n
      · rw [if_pos hjn]
        have h1 := canonical_q_pochhammer_prefix_bounds lam hl j
        have h2 := canonical_q_pochhammer_prefix_bounds lam hl (n - j)
        refine ⟨div_nonneg hPpos.le (mul_nonneg (hB.trans_le h1.1).le (hB.trans_le h2.1).le), ?_⟩
        rw [div_le_iff₀ (mul_pos (hB.trans_le h1.1) (hB.trans_le h2.1))]
        have hmul : B ^ 2 ≤ canonicalQPochhammerPrefix (canonicalHeatQ lam) j *
            canonicalQPochhammerPrefix (canonicalHeatQ lam) (n - j) := by
          rw [sq]; exact mul_le_mul h1.1 h2.1 hB.le (hB.trans_le h1.1).le
        calc canonicalQPochhammerPrefix (canonicalHeatQ lam) n ≤ 1 := hP.2
          _ = (B ^ 2)⁻¹ * B ^ 2 := (inv_mul_cancel₀ (pow_pos hB 2).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
      · rw [if_neg hjn]; exact ⟨le_rfl, by positivity⟩
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hPpos.le))
      hqc_nn_le.1)]
    exact (mul_le_mul hs_le hqc_nn_le.2 hqc_nn_le.1 (by positivity)).trans_eq (by ring)
  unfold dressedFourEval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : ∀ r : Fin 4, Fin (m r + 1),
          |(∏ r : Fin 4, qHermiteChebCoeff lam (m r) (j r).val) *
            φ (fun r => qHermiteChebDeg (m r) (j r).val)|
      ≤ ∑ _j : ∀ r : Fin 4, Fin (m r + 1),
          (B ^ 12)⁻¹ * (D_φ * Real.exp (K * ((∑ r : Fin 4, m r : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hp_le : ∏ r : Fin 4, |qHermiteChebCoeff lam (m r) (j r).val| ≤ (B ^ 12)⁻¹ :=
          (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun r _ => hc_le (m r) (j r).val)).trans_eq
            (by rw [Finset.prod_const, Finset.card_fin]; ring)
        have hdeg : ∑ r : Fin 4, qHermiteChebDeg (m r) (j r).val ≤ ∑ r : Fin 4, m r :=
          Finset.sum_le_sum fun r _ => by
            unfold qHermiteChebDeg; have := (j r).isLt; omega
        have hφ_le : |φ (fun r => qHermiteChebDeg (m r) (j r).val)| ≤
            D_φ * Real.exp (K * ((∑ r : Fin 4, m r : ℕ) : ℝ)) :=
          (hφ _).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) hK)) hD)
        exact mul_le_mul hp_le hφ_le (abs_nonneg _) (by positivity)
    _ ≤ D_φ * (B ^ 12)⁻¹ * (((∑ r : Fin 4, m r : ℕ) : ℝ) + 1) ^ 4 *
          Real.exp (K * ((∑ r : Fin 4, m r : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
        have hcard : ((∏ r : Fin 4, Fintype.card (Fin (m r + 1)) : ℕ) : ℝ) ≤
            (((∑ r : Fin 4, m r : ℕ) : ℝ) + 1) ^ 4 := by
          simp only [Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
          calc ∏ r : Fin 4, ((m r : ℝ) + 1)
              ≤ ∏ _r : Fin 4, (((∑ r : Fin 4, m r : ℕ) : ℝ) + 1) :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun r _ => by
                  have : m r ≤ ∑ t : Fin 4, m t :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                  exact_mod_cast Nat.succ_le_succ this
            _ = (((∑ r : Fin 4, m r : ℕ) : ℝ) + 1) ^ 4 := by rw [Finset.prod_const, Finset.card_fin]
        have hmul := mul_le_mul_of_nonneg_right hcard (by positivity :
          0 ≤ (B ^ 12)⁻¹ * (D_φ * Real.exp (K * ((∑ r : Fin 4, m r : ℕ) : ℝ))))
        linarith

/-- Hermitian-cyclic Riesz head vector in `HsHead s h` from real four-index coordinates. -/
def rieszHead (s h : ℕ) (f : (Fin 4 → ℕ) → ℝ) : HsHead s h :=
  ⟨⟨hermCyclicProj h (fun idx => (f idx.val : ℂ)), hermCyclicProj_mem h _⟩⟩

theorem norm_rieszHead_le (s h : ℕ) {M : ℝ} (hM : 0 ≤ M) {f : (Fin 4 → ℕ) → ℝ}
    (hf : ∀ idx : HeadIdx4 h, |f idx.val| ≤ M) :
    ‖rieszHead s h f‖ ≤ ((h : ℝ) + 1) ^ (4 * s + 2) * M := by
  rw [HsHead.norm_def]
  refine (hsNorm_hermCyclicProj_le s h _).trans ?_
  unfold hsNorm hsNormSq
  have hcard : (Fintype.card (HeadIdx4 h) : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    rw [Fintype.card_coe]
    have hsub : (headIdx4Finset h).card ≤
        (Fintype.piFinset fun _ : Fin 4 => Finset.range (h + 1)).card :=
      Finset.card_filter_le _ _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Finset.card_range] at hsub
    exact_mod_cast hsub
  have hsum : ∑ idx : HeadIdx4 h, (stdWeight s idx.val) ^ 2 * ‖(f idx.val : ℂ)‖ ^ 2 ≤
      (((h : ℝ) + 1) ^ (4 * s + 2) * M) ^ 2 := by
    calc ∑ idx : HeadIdx4 h, (stdWeight s idx.val) ^ 2 * ‖(f idx.val : ℂ)‖ ^ 2
        ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s)) ^ 2 * M ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have hmem := (mem_headIdx4Finset_iff.mp idx.property)
          have hw : stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := by
            unfold stdWeight
            calc ∏ r : Fin 4, ((idx.val r : ℝ) + 1) ^ s
                ≤ ∏ _r : Fin 4, ((h : ℝ) + 1) ^ s :=
                  Finset.prod_le_prod (fun _ _ => by positivity) fun r _ =>
                    pow_le_pow_left₀ (by positivity) (by
                      have hle : idx.val r ≤ h := by
                        fin_cases r
                        · change idx.val 0 ≤ h; omega
                        · change idx.val 1 ≤ h; omega
                        · change idx.val 2 ≤ h; omega
                        · change idx.val 3 ≤ h; omega
                      exact_mod_cast Nat.succ_le_succ hle) s
              _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (pow_le_pow_left₀ (stdWeight_pos s idx.val).le hw 2)
            (pow_le_pow_left₀ (abs_nonneg _) (hf idx) 2) (sq_nonneg _) (by positivity)
      _ = (Fintype.card (HeadIdx4 h) : ℝ) * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * M ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((h : ℝ) + 1) ^ (4 * s + 2) * M) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Prescribed raw target vector `c_h` in `HsHead s h` from `L_λ`. -/
def rawTargetVec (lam : ℝ) (L_lam : (Fin 4 → ℕ) → ℝ) (s h : ℕ) : HsHead s h :=
  rieszHead s h (dressedFourEval lam (rawTargetFunctional lam L_lam))

/-- Prescribed cap target vector `a_m = d_λ(·; T_{m+1}) / √W_{m+1}` (or `0` when `W_{m+1} = 0`). -/
def capTargetVec (lam b₀ : ℝ) (A4 : (Fin 4 → ℕ) → ℝ → ℝ) (s h : ℕ) (m : Fin h) : HsHead s h :=
  let W := physicalModeWeight lam b₀ m.val
  if 0 < W then
    (Real.sqrt W)⁻¹ • rieszHead s h (dressedFourEval lam (fun k => capTargetFunctional lam b₀ A4 k m.val))
  else 0

theorem capTargetVec_eq_zero_of_lt {lam b₀ : ℝ} (A4 : (Fin 4 → ℕ) → ℝ → ℝ) (s h : ℕ)
    (m : Fin h) (hm : lam * ((m.val + 1 : ℕ) : ℝ) < b₀) :
    capTargetVec lam b₀ A4 s h m = 0 := by
  unfold capTargetVec
  rw [physicalModeWeight_eq_zero hm, if_neg (lt_irrefl _)]

theorem norm_rawTargetVec_le {lam b₀ : ℝ} (hl : 0 < lam)
    (td : FourPrimaryTargetData lam b₀) (s h : ℕ) :
    ‖rawTargetVec lam td.rawIntegral s h‖ ≤
      (td.rawConst / (rawFourPrimaryScale lam * diskScale lam) *
          (canonicalHeatPochhammer lam ^ 12)⁻¹) *
        ((h : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam * (h : ℝ)) := by
  have hden : 0 < rawFourPrimaryScale lam * diskScale lam :=
    mul_pos (rawFourPrimaryScale_pos hl) (disk_pos hl)
  have hDc : 0 ≤ td.rawConst / (rawFourPrimaryScale lam * diskScale lam) :=
    div_nonneg td.rawConst_nn hden.le
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  refine (norm_rieszHead_le s h
    (M := td.rawConst / (rawFourPrimaryScale lam * diskScale lam) *
      (canonicalHeatPochhammer lam ^ 12)⁻¹ * ((h : ℝ) + 1) ^ 4 * Real.exp (5 * lam * (h : ℝ)))
    (by positivity) fun idx => ?_).trans_eq (by ring)
  have hdeg : ∑ r : Fin 4, idx.val r ≤ h := by
    rw [Fin.sum_univ_four]; exact mem_headIdx4Finset_iff.mp idx.property
  refine (abs_dressedFourEval_le hl (by positivity : 0 ≤ 5 * lam) hDc
    (abs_rawTargetFunctional_le hl td) idx.val).trans ?_
  have h1 : (((∑ r : Fin 4, idx.val r : ℕ) : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hdeg) 4
  have h2 : Real.exp (5 * lam * ((∑ r : Fin 4, idx.val r : ℕ) : ℝ)) ≤
      Real.exp (5 * lam * (h : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)

theorem norm_capTargetVec_le {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (td : FourPrimaryTargetData lam b₀) (s : ℕ) :
    ∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ (h : ℕ) (m : Fin h),
      ‖capTargetVec lam b₀ td.capKernel s h m‖ ≤
        C_a * ((h : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam * (h : ℝ)) := by
  obtain ⟨D_d, hDd, hcap⟩ := abs_capTargetFunctional_le hl h₀ td
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  refine ⟨D_d * (canonicalHeatPochhammer lam ^ 12)⁻¹, by positivity, fun h m => ?_⟩
  unfold capTargetVec; dsimp only
  split_ifs with hW
  · have hge1 : 1 ≤ physicalModeWeight lam b₀ m.val := by
      by_cases hm : b₀ ≤ lam * ((m.val + 1 : ℕ) : ℝ)
      · exact physicalModeWeight_ge_one h₀ hm
      · exfalso; rw [physicalModeWeight_eq_zero (lt_of_not_ge hm)] at hW; exact lt_irrefl 0 hW
    have hinv1 : (Real.sqrt (physicalModeWeight lam b₀ m.val))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr hW)]
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans ?_
    refine (norm_rieszHead_le s h
      (M := D_d * (canonicalHeatPochhammer lam ^ 12)⁻¹ * ((h : ℝ) + 1) ^ 4 * Real.exp (5 * lam * (h : ℝ)))
      (by positivity) fun idx => ?_).trans_eq (by ring)
    have hdeg : ∑ r : Fin 4, idx.val r ≤ h := by
      rw [Fin.sum_univ_four]; exact mem_headIdx4Finset_iff.mp idx.property
    refine (abs_dressedFourEval_le hl (by positivity : 0 ≤ 5 * lam) hDd
      (fun k => hcap k m.val) idx.val).trans ?_
    have h1 : (((∑ r : Fin 4, idx.val r : ℕ) : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hdeg) 4
    have h2 : Real.exp (5 * lam * ((∑ r : Fin 4, idx.val r : ℕ) : ℝ)) ≤
        Real.exp (5 * lam * (h : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) (by positivity))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
  · rw [norm_zero]; positivity

/-! ### 4. Coordinate Readout Continuity & Selected-Source Root Return -/

theorem hsHead_coe_continuous (s h : ℕ) :
    Continuous (fun u : HsHead s h => u.toSub.val) := by
  refine continuous_pi fun idx => Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have h1 : (1 : ℝ) ≤ stdWeight s idx.val := by
    unfold stdWeight
    calc (1 : ℝ) = ∏ _r : Fin 4, (1 : ℝ) := by simp
      _ ≤ ∏ r : Fin 4, ((idx.val r : ℝ) + 1) ^ s :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) fun r _ =>
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (idx.val r)])
  have hsq : ‖v.toSub.val idx - u.toSub.val idx‖ ^ 2 ≤ hsNormSq s (v - u).toSub.val := by
    have hle := Finset.single_le_sum (f := fun m : HeadIdx4 h =>
      (stdWeight s m.val) ^ 2 * ‖(v - u).toSub.val m‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ idx)
    have hdiff : (v - u).toSub.val idx = v.toSub.val idx - u.toSub.val idx := rfl
    dsimp only at hle; rw [hdiff] at hle
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)).trans hle
  calc ‖v.toSub.val idx - u.toSub.val idx‖
      = Real.sqrt (‖v.toSub.val idx - u.toSub.val idx‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ hsNorm s (v - u).toSub.val := Real.sqrt_le_sqrt hsq
    _ = ‖v - u‖ := (HsHead.norm_def _).symm
    _ < ε := hv

/-- **Selected Physical Source Root Return (Unrestricted + Conditional Posterior):**
Combines `m4b3br_selected_physical_response_package` and `full_joint_root_of_package` on the
literal ceiling head `ceilHead (2 ^ L.N i)` (`s = 12`) with the independently prescribed physical
target functionals `rawTargetVec` and `capTargetVec`, preserving the deterministic prefix
(`J₀ = J = 1`, `θ = 1`, `sylvesterRef`) separately from the random failed-chart fallback, and
returning both the unrestricted WIDTH rates (`physical_gram_width_return`, without
`0 < leadingOne hl p`) and the conditional posterior division (gated on `0 < leadingOne hl p`
via `permChart_physical_gram_width_return`). -/
theorem m4b4_selected_physical_root_return (bey : BeyTheorem24)
    (published : Closure.Approximate.MeckesConcentration.MeckesMeckesCor17)
    {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (L : ComplexLaboratory lam)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l) (hvol : ∀ len, b₀ ≤ len → w len univ = ENNReal.ofReal (wpVolume len))
    (hg : ∀ len, b₀ ≤ len → ∀ᵐ X ∂w len, (∀ j, b₀ ≤ l X j) → marked b₀ len (l X))
    (td : FourPrimaryTargetData lam b₀) :
    let s := physicalHeadSobolev
    let hSeq : ℕ → ℕ := fun i => ceilHead (2 ^ L.N i)
    let A_star := effAStar hl (by decide : 2 ≤ s)
    let G_star := effGStar hl (by decide : 2 ≤ s)
    let P := physicalSourcePoly lam b₀ hl w l nc
    let wSpec := fun D => torusSpectrum hl b₀ (wpProfile w l b₀) D
    let c_target : ∀ i, HsHead s (hSeq i) := fun i => rawTargetVec lam td.rawIntegral s (hSeq i)
    let a_target : ∀ i, Fin (hSeq i) → HsHead s (hSeq i) :=
      fun i m => capTargetVec lam b₀ td.capKernel s (hSeq i) m
    ∃ (ξ_b : ∀ i, HsHead s (hSeq i)) (v_star : ∀ i, AugHead s (hSeq i)),
      let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
        ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
      let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
        fun i X => (ξ_total i X).toSub.val
      let μ := effFactoryMeasure hl c L
      let raw : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → Fin (2 ^ L.N i) → ℝ :=
        fun _ => factoryRaw
      let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
        fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
      let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
        fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)
      -- 1. All-D measurability, Hermitian cyclicity, and pointwise chart-radius bound
      (∀ i, Continuous (ξ_total i)) ∧
      (∀ i, Measurable (ξ_coeff i)) ∧
      (∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X)) ∧
      (∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius A_star G_star) ∧
      -- 2. Base root convergence and uniform D^{-7/8+o(1)} correction
      Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ,
        ‖ξ_total i X - ξ_b i‖ ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (-(7 / 8 : ℝ) + ε)) ∧
      -- 3. Deterministic prefix preserved separately from random failed-chart fallback
      (∀ i, ¬ prefixReady hl c L i →
        effStage hl c L i = 0 ∧ effJ0 hl c L i = 1 ∧ effJ hl c L i = 1 ∧
        effTheta hl c L i = 1 ∧ effQ0 hl c L i = sylvesterRef (L.N i)) ∧
      (∀ᶠ i in atTop, prefixReady hl c L i) ∧
      -- 4. Exact full-ensemble mean and original clipped-mode covariance equations
      (∀ᶠ i in atTop,
        Integrable (fun w' => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w' (ξ_total i w'.1))
          (μ i) ∧
        (∫ w', avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w' (ξ_total i w'.1)
          ∂μ i) =
          (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
            (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
        jointResidual (c := c) hl h₀ P wSpec L hSeq A_star G_star c_target a_target ξ_b i (v_star i) = 0 ∧
        ∀ m : Fin (hSeq i),
          ((2 ^ L.N i : ℕ) : ℝ) •
            (∫ X, centeredClippedMode lam (2 ^ L.N i) m.val X •
              condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)
              ∂law lam (2 ^ L.N i)) = a_target i m) ∧
      -- 5. Uniform pointwise chartCore matrix ceiling and transported-spectrum monotonicity/chamber bound
      (∃ M_ceil : ℝ, ∀ i ω, chartCore (slotFn i ω) (q0 i ω) (effJ hl c L i) M_ceil) ∧
      (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (2 ^ L.N i),
        StrictMono (wSpec (2 ^ L.N i) X) ∧
        ∀ k, |wSpec (2 ^ L.N i) X k| ≤ chamber lam) ∧
      -- 6. Unrestricted WIDTH return and conditional posterior division, uniformly for ALL tags
      -- (0 < leadingOne hl p is strictly confined to posterior division)
      (∀ (p : Tags), 0 < p.Φ → 0 < p.Ω → ContDiff ℝ 2 p.χ₁ → ContDiff ℝ 2 p.χ₂ →
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
            leadingOne hl p)) atTop (𝓝 0) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (avgSecond hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
            leadingTwo hl p) -
          avgTrace p (μ i) (wSpec (2 ^ L.N i)) lam (raw i) (slotFn i) (q0 i)) atTop (𝓝 0) ∧
        (∃ B : ℝ, ∀ᶠ i in atTop,
          |avgTrace p (μ i) (wSpec (2 ^ L.N i)) lam (raw i) (slotFn i) (q0 i) /
            ((2 ^ L.N i : ℕ) : ℝ)| ≤ B) ∧
        (0 < leadingOne hl p →
          (∀ᶠ i in atTop,
            0 < avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i)) ∧
          Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
            (avgSecond hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) /
              avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
              leadingTwo hl p / leadingOne hl p) -
            avgTrace p (μ i) (wSpec (2 ^ L.N i)) lam (raw i) (slotFn i) (q0 i) /
              leadingOne hl p) atTop (𝓝 0))) := by
  let s := physicalHeadSobolev
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  let hSeq : ℕ → ℕ := fun i => ceilHead (D i)
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0) :=
    ceilHead_div_log_tendsto_zero hD_top
  have hN1 : ∀ i, 1 ≤ L.N i := complexLab_N_ge_one L
  have hpkg := m4b3br_selected_physical_response_package (c := c) bey published hl h₀ hc
    physicalHeadSobolev_ge_three w l nc hm hvol hg
  have hR1 : 1 ≤ Real.exp (5 * lam) := Real.one_le_exp (by positivity)
  let C_c := td.rawConst / (rawFourPrimaryScale lam * diskScale lam) *
    (canonicalHeatPochhammer lam ^ 12)⁻¹
  have hCc_nn : 0 ≤ C_c := by
    have := mul_pos (rawFourPrimaryScale_pos hl) (disk_pos hl)
    have := (canonical_heat_pochhammer_range lam hl).1
    have := td.rawConst_nn
    dsimp only [C_c]; positivity
  have hct_lim : Tendsto (fun i => ((D i : ℝ)⁻¹ ^ 2) *
      ‖rawTargetVec lam td.rawIntegral s (hSeq i)‖) atTop (𝓝 0) := by
    have hlim := (sublog_exp_mul_rpow_tendsto_zero hD_top hsub hR1 (by norm_num : (0 : ℝ) < 2)
      (4 * s + 6)).const_mul C_c
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (hlim.mono_right (by simp only [mul_zero]; exact le_rfl))
    filter_upwards [hD_top.eventually_ge_atTop 1] with i hD1
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
    have hb := norm_rawTargetVec_le hl td s (hSeq i)
    have hexp : Real.exp (5 * lam * (hSeq i : ℝ)) = Real.exp (5 * lam) ^ hSeq i := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hpow : (D i : ℝ) ^ (-(2 : ℝ)) = (D i : ℝ)⁻¹ ^ 2 := by
      rw [Real.rpow_neg hDp.le, show (D i : ℝ) ^ (2 : ℝ) = (D i : ℝ) ^ (2 : ℕ) by norm_cast, inv_pow]
    rw [hexp] at hb
    calc (D i : ℝ)⁻¹ ^ 2 * ‖rawTargetVec lam td.rawIntegral s (hSeq i)‖
        ≤ (D i : ℝ)⁻¹ ^ 2 * (C_c * ((hSeq i : ℝ) + 1) ^ (4 * s + 6) *
            Real.exp (5 * lam) ^ hSeq i) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C_c * (((hSeq i : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam) ^ hSeq i *
            (D i : ℝ) ^ (-(2 : ℝ))) := by rw [hpow]; ring
  obtain ⟨C_a, hCa_nn, hCa⟩ := norm_capTargetVec_le hl h₀ td s
  have ha_sub : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (D i : ℝ) ^ (-ε) *
      Real.sqrt (∑ m : Fin (hSeq i), ‖capTargetVec lam b₀ td.capKernel s (hSeq i) m‖ ^ 2))
      atTop (𝓝 0) := by
    intro ε hε
    have hlim := (sublog_exp_mul_rpow_tendsto_zero hD_top hsub hR1 hε (4 * s + 7)).const_mul C_a
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (hlim.mono_right (by simp only [mul_zero]; exact le_rfl))
    filter_upwards [hD_top.eventually_ge_atTop 1] with i hD1
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
    have hexp : Real.exp (5 * lam * (hSeq i : ℝ)) = Real.exp (5 * lam) ^ hSeq i := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hsq : Real.sqrt (∑ m : Fin (hSeq i), ‖capTargetVec lam b₀ td.capKernel s (hSeq i) m‖ ^ 2) ≤
        C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 7) * Real.exp (5 * lam) ^ hSeq i := by
      calc Real.sqrt (∑ m : Fin (hSeq i), ‖capTargetVec lam b₀ td.capKernel s (hSeq i) m‖ ^ 2)
          ≤ Real.sqrt (∑ _m : Fin (hSeq i),
              (C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam) ^ hSeq i) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ =>
              pow_le_pow_left₀ (norm_nonneg _) (by rw [← hexp]; exact hCa (hSeq i) m) 2)
        _ = Real.sqrt ((hSeq i : ℝ) *
              (C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam) ^ hSeq i) ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ Real.sqrt (((hSeq i : ℝ) + 1) ^ 2 *
              (C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 6) * Real.exp (5 * lam) ^ hSeq i) ^ 2) := by
            refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            nlinarith [Nat.cast_nonneg (α := ℝ) (hSeq i)]
        _ = C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 7) * Real.exp (5 * lam) ^ hSeq i := by
            rw [← mul_pow, Real.sqrt_sq (by positivity)]; ring
    calc (D i : ℝ) ^ (-ε) * Real.sqrt (∑ m : Fin (hSeq i),
            ‖capTargetVec lam b₀ td.capKernel s (hSeq i) m‖ ^ 2)
        ≤ (D i : ℝ) ^ (-ε) * (C_a * ((hSeq i : ℝ) + 1) ^ (4 * s + 7) *
            Real.exp (5 * lam) ^ hSeq i) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  obtain ⟨ξ_b, v_star, hcont, hrad, hξb_lim, hdisp, heq_ev⟩ :=
    full_joint_root_of_package (c := c) bey hl h₀ physicalHeadSobolev_ge_three _ _ hpkg
      L hSeq hsub _ hct_lim _ ha_sub
  let A_star := effAStar hl (by decide : 2 ≤ s)
  let G_star := effGStar hl (by decide : 2 ≤ s)
  let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
    ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
  let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
    fun i X => (ξ_total i X).toSub.val
  have hξ_meas : ∀ i, Measurable (ξ_coeff i) := fun i =>
    ((hsHead_coe_continuous s (hSeq i)).comp (hcont i)).measurable
  have hξ_hc : ∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X) := fun i X =>
    (ξ_total i X).toSub.property
  have hξ_rad : ∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius A_star G_star := fun i X => by
    rw [← HsHead.norm_def]; exact hrad i X
  have hA : 0 ≤ A_star := (effAStar_pos hl _).le
  have hG : 0 ≤ G_star := (effGStar_pos hl _).le
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl (by decide : 2 ≤ s)
  let M_ceil := (factoryNormCeil (selectedMbar lam)
    (A_star * chartFixedRadius A_star G_star)
    (C_Z * (max (selectedMbar lam + 1) 3) ^ 3 * chartFixedRadius A_star G_star)) ^ 2
  haveI : ∀ i, IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    fun i => effFactoryMeasure_isProbability hl c L (hN1 i)
  have hraw : ∀ i, MeasurePreserving (factoryRaw (D := 2 ^ L.N i) (J₀ := effJ0 hl c L i))
      (effFactoryMeasure hl c L i) (WallInverse.law lam (2 ^ L.N i)) := fun i =>
    factoryRaw_measurePreserving lam
      (physicalInterchangeRate_nonneg (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
  have hs_meas : ∀ i, Measurable (factorySlot (D := 2 ^ L.N i) (effJ0_pos hl c L i) (effJ_pos hl c L i)) :=
    fun i => factorySlot_measurable _ _
  have hq_meas : ∀ i, Measurable (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)) := fun i =>
    permChartMatrix_measurable hl _ _ _ _ _ _ _ _ _ _ _ (ξ_coeff i) (hξ_meas i)
  have hQ_pt : ∀ i ω,
      chartCore (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i) ω)
        (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i) ω)
        (effJ hl c L i) M_ceil := fun i ω =>
    permChartMatrix_chartCore hl (hN1 i) (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (effJ0_dvd hl c L i) (effJ_dvd hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) hA hG hCZ_pos.le (ξ_coeff i) ω
      (hξ_hc i ω.1) (hξ_rad i ω.1)
      (fun Q hQh => (hCZ (effJ0_pos hl c L i) (effJ_pos hl c L i) ω.2.2 (hξ_hc i ω.1)).1 hQh)
  have hQ : ∀ᶠ i in atTop, ∀ᵐ ω ∂effFactoryMeasure hl c L i,
      chartCore (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i) ω)
        (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i) ω)
        (effJ hl c L i) M_ceil :=
    Eventually.of_forall fun i => ae_of_all _ fun ω => hQ_pt i ω
  have hwidth (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂) :=
    physical_gram_width_return (M := M_ceil) hl h₀ hc bey p
      hΦ hΩ h₁ h₂ w l nc hm hvol hg hD_top (effStages hl hc L) (effFactoryMeasure hl c L)
      (fun _ => factoryRaw) hraw
      (fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) hs_meas _ hq_meas hQ
  have hspec := (hwidth ⟨1, 1, 1, 1, 1, fun _ => 0, fun _ => 0⟩ zero_lt_one zero_lt_one
    contDiff_const contDiff_const).2.2.2
  refine ⟨ξ_b, v_star, hcont, hξ_meas, hξ_hc, hξ_rad, hξb_lim, hdisp,
    fun i hnp => eff_of_not_prefixReady hl c L hnp, prefixReady_eventually hl hc L,
    heq_ev, ⟨M_ceil, hQ_pt⟩, hspec, fun p hΦ hΩ h₁ h₂ => ?_⟩
  obtain ⟨hw1, hw2, hw3, _⟩ := hwidth p hΦ hΩ h₁ h₂
  refine ⟨hw1, hw2, hw3, fun hA₀ => ?_⟩
  have hpost := permChart_physical_gram_width_return hl h₀ hc bey L p hΦ hΩ h₁ h₂ hA₀
    w l nc hm hvol hg hN1 (by decide : 2 ≤ s) hSeq hA hG ξ_coeff hξ_meas hξ_hc hξ_rad
  exact ⟨hpost.2.2.1, hpost.2.2.2⟩

end SixBirdsBH.Replica.Gravitational.WallRoot
