import SixBirdsBH.Replica.Gravitational.WallRootMean

/-!
# M4B.4 Joint Root: Exact Simultaneous Full-Ensemble Mean and Cap Covariance Root

Applies `banach_closed_ball_two_point_root` a second time to the scaled augmented residual
`R_D(v) = D • E[S_X^*(g(X, ξ_v(X)) - m_D)] - (0, a^Y)` on `WithLp 2 (Fin (h + 1) → HsHead s h)`
with preconditioner `I_{h+1} ⊗ DF_D(ξ_b)` and NO second joint-integral differentiation:
- linear error controlled by the exported growing-head whitened operator decorrelation;
- nonlinear error controlled fiberwise via `fderiv_and_two_point_of_hess_le` and the
  exported two-regime conditional Hessian ceiling `B_D(X)`, giving `ε_nl = D^{-1+o(1)}`;
- `‖R_D(0)‖ = D^{o(1)}` via centered sensitivity at arbitrary small `δ ∈ (0, 1/2)`;
- radius `r_D = 32 I_s (1 + ‖R_D(0)‖)` gives uniform `sup_X ‖ξ_v(X) - ξ_b‖ ≤ D^{-7/8+o(1)}`;
- exact invertibility of `whiteningMat` (`W * Σ_D * W = 1`) pulls back the whitened
  covariance equations `a^Y = W a` to the exact original `centeredClippedMode` covariances.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallRoot

open Classical Metric Filter Set Real MeasureTheory MeasureTheory.Measure Matrix
open SixBirdsBH.Replica.Gravitational SixBirdsBH.Replica.Gravitational.WallChart
open SixBirdsBH.Replica.Gravitational.WallInverse WallFactory WallCoarse
open BohrBeyRigidity
open scoped BigOperators Topology

set_option maxHeartbeats 800000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩

/-- Augmented `ℓ²`-product of `h + 1` copies of `HsHead s h`. -/
abbrev AugHead (s h : ℕ) := WithLp 2 (Fin (h + 1) → HsHead s h)

/-- Coordinate insertion continuous linear map into `WithLp 2 (Fin n → E)`. -/
def lpSingleCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (a : Fin n) : E →L[ℝ] WithLp 2 (Fin n → E) :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun b => if b = a then u else 0)
      map_add' := fun u v => by ext b; by_cases h : b = a <;> simp [h]
      map_smul' := fun c u => by ext b; by_cases h : b = a <;> simp [h] }
    1 fun u => by
      rw [PiLp.norm_eq_of_L2, one_mul]
      have h : ∑ b : Fin n, ‖if b = a then u else (0 : E)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h, Real.sqrt_sq (norm_nonneg u)]

theorem lp_integrable_of_coords {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (u : Ω → Fin n → E) (hu : ∀ a : Fin n, Integrable (fun ω => u ω a) μ) :
    Integrable (fun ω => WithLp.toLp 2 (u ω)) μ ∧
    (∀ a : Fin n, (∫ ω, WithLp.toLp 2 (u ω) ∂μ).ofLp a = ∫ ω, u ω a ∂μ) ∧
    ‖(WithLp.toLp 2 (fun a : Fin n => ∫ ω, u ω a ∂μ) : WithLp 2 (Fin n → E))‖ ≤
      ∫ ω, ‖WithLp.toLp 2 (u ω)‖ ∂μ := by
  have heq : (fun ω => WithLp.toLp 2 (u ω)) = fun ω => ∑ a : Fin n, lpSingleCLM (E := E) n a (u ω a) := by
    funext ω; ext b
    simp only [WithLp.ofLp_sum, lpSingleCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hint : Integrable (fun ω => WithLp.toLp 2 (u ω)) μ := by
    rw [heq]
    exact integrable_finset_sum _ fun a _ => (lpSingleCLM (E := E) n a).integrable_comp (hu a)
  have hcoord : ∀ a : Fin n, (∫ ω, WithLp.toLp 2 (u ω) ∂μ).ofLp a = ∫ ω, u ω a ∂μ := fun a =>
    ((lpCoordCLM n a).integral_comp_comm hint).symm
  refine ⟨hint, hcoord, ?_⟩
  have hvec : WithLp.toLp 2 (fun a : Fin n => ∫ ω, u ω a ∂μ) = ∫ ω, WithLp.toLp 2 (u ω) ∂μ := by
    ext a; exact (hcoord a).symm
  rw [hvec]
  exact norm_integral_le_integral_norm _

/-- Real matrix operator bound lifts verbatim to `HsHead s h`-valued vectors via real/imaginary
coordinates in `hsNormSq`. -/
theorem mat_mul_hsHead_sq_sum_le {s h : ℕ} (W : Matrix (Fin h) (Fin h) ℝ) {K : ℝ}
    (hW : ∀ v : Fin h → ℝ, ∑ k : Fin h, (∑ m : Fin h, W k m * v m) ^ 2 ≤ K * ∑ m : Fin h, (v m) ^ 2)
    (a : Fin h → HsHead s h) :
    ∑ k : Fin h, ‖∑ m : Fin h, W k m • a m‖ ^ 2 ≤ K * ∑ m : Fin h, ‖a m‖ ^ 2 := by
  have hsq : ∀ u : HsHead s h, ‖u‖ ^ 2 =
      ∑ idx : HeadIdx4 h, (stdWeight s idx.val) ^ 2 *
        ((u.toSub.val idx).re ^ 2 + (u.toSub.val idx).im ^ 2) := fun u => by
    rw [HsHead.norm_def, hsNorm, Real.sq_sqrt (hsNormSq_nonneg s _), hsNormSq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hcoord_re : ∀ (k : Fin h) (idx : HeadIdx4 h),
      ((∑ m : Fin h, W k m • a m).toSub.val idx).re =
        ∑ m : Fin h, W k m * ((a m).toSub.val idx).re := fun k idx => by
    have hv : (∑ m : Fin h, W k m • a m).toSub = ∑ m : Fin h, W k m • (a m).toSub :=
      map_sum (HsHead.toSubEquiv s h) _ _
    rw [hv, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Complex.real_smul]
  have hcoord_im : ∀ (k : Fin h) (idx : HeadIdx4 h),
      ((∑ m : Fin h, W k m • a m).toSub.val idx).im =
        ∑ m : Fin h, W k m * ((a m).toSub.val idx).im := fun k idx => by
    have hv : (∑ m : Fin h, W k m • a m).toSub = ∑ m : Fin h, W k m • (a m).toSub :=
      map_sum (HsHead.toSubEquiv s h) _ _
    rw [hv, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Complex.im_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Complex.real_smul]
  simp_rw [hsq, hcoord_re, hcoord_im]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_left_comm K, mul_add K]
  refine mul_le_mul_of_nonneg_left (add_le_add (hW _) (hW _)) (sq_nonneg _)

/-- Exact left-cancellation of a matrix `W` satisfying `W * S * W = 1` on any real module. -/
theorem mat_cancel_of_mul_eq_one {h : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W S : Matrix (Fin h) (Fin h) ℝ) (hWSW : W * S * W = 1)
    (x y : Fin h → E) (heq : ∀ k : Fin h, ∑ m : Fin h, W k m • x m = ∑ m : Fin h, W k m • y m)
    (r : Fin h) : x r = y r := by
  have hlinv : (S * W) * W = 1 := by
    rw [mul_eq_one_comm]
    simpa [Matrix.mul_assoc] using hWSW
  have apply_linv : ∀ z : Fin h → E, ∑ k : Fin h, (S * W) r k • ∑ m : Fin h, W k m • z m = z r :=
    fun z => by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoef : ∀ m : Fin h, ∑ k : Fin h, ((S * W) r k * W k m) • z m =
          (if r = m then (1 : ℝ) else 0) • z m := fun m => by
        rw [← Finset.sum_smul]
        congr 1
        have := congrFun (congrFun hlinv r) m
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp_rw [hcoef]
      simp
  rw [← apply_linv x, ← apply_linv y]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (heq k)

/-- Augmented affine evaluation `S_X v = ∑ Z_a(X) v_a`. -/
def augEval {lam : ℝ} {s D h : ℕ} (X : Fin D → ℝ) (v : AugHead s h) : HsHead s h :=
  ∑ a : Fin (h + 1), whitenedAug lam D h X a • v.ofLp a

/-- Exact `a^Y = W a` whitened cap target. -/
def whitenedTarget (lam : ℝ) {s D h : ℕ} (a : Fin h → HsHead s h) (k : Fin h) : HsHead s h :=
  ∑ m : Fin h, whiteningMat lam D h k m • a m

/-- Scaled joint residual `R_D(v) = D • E[S_X^*(g(X, ξ_b + D⁻¹ S_X v) - m_D)] - (0, a^Y)`. -/
def jointResidual {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) {s : ℕ} (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    (c_target : ∀ i, HsHead s (hSeq i)) (a_target : ∀ i, Fin (hSeq i) → HsHead s (hSeq i))
    (ξ_b : ∀ i, HsHead s (hSeq i)) (i : ℕ) (v : AugHead s (hSeq i)) : AugHead s (hSeq i) :=
  let D : ℕ := 2 ^ L.N i
  let m_D := (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
    ((D : ℝ)⁻¹ ^ 2) • c_target i
  let ξv := fun X => ξ_b i + (D : ℝ)⁻¹ • augEval (lam := lam) X v
  WithLp.toLp 2 fun a : Fin (hSeq i + 1) =>
    (D : ℝ) • (∫ X, whitenedAug lam D (hSeq i) X a •
      (condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξv X) - m_D)
      ∂law lam D) -
    Fin.cons (α := fun _ => HsHead s (hSeq i)) 0 (whitenedTarget lam (D := D) (a_target i)) a

private theorem norm_Z_sq_nonneg {lam : ℝ} {D h : ℕ} (X : Fin D → ℝ) :
    0 ≤ ∑ a : Fin (h + 1), (whitenedAug lam D h X a) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem cond_aestronglyMeasurable_rawDep {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D, (Fin D → ℝ) → Fin D → ℝ)
    (L : ComplexLaboratory lam) {s : ℕ} (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    {i : ℕ} (ξ : (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i))
    (hint : Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
      (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w (ξ w.1))
      (effFactoryMeasure hl c L i)) :
    AEStronglyMeasurable
      (fun X => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ X))
      (law lam (2 ^ L.N i)) := by
  haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
  rw [effFactoryMeasure_eq_prod] at hint
  exact hint.integral_prod_left.aestronglyMeasurable

/-- Exponential tail `D^k * ((D^3 * (h+1)^p * R^(4h)) * (2 * D * exp(-D^cRig))) → 0`. -/
private theorem sublog_exp_tail_zero {D h : ℕ → ℕ}
    (hD_top : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    {cRig k R : ℝ} (hcRig : 0 < cRig) (hR : 1 ≤ R) (p : ℕ) :
    Tendsto (fun i => (D i : ℝ) ^ k *
      (((D i : ℝ) ^ 3 * ((h i : ℝ) + 1) ^ p * R ^ (4 * h i)) *
        (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig))))) atTop (𝓝 0) := by
  have hDr : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hD' : Tendsto (fun i => (max 2 (D i) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => le_max_right (2 : ℝ) (D i : ℝ)) hDr
  have ha : Tendsto (fun i => ((h i : ℝ) + 1) ^ p * R ^ (4 * h i) * (D i : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (sublog_exp_mul_rpow_tendsto_zero hD_top hsub (one_le_pow₀ hR) one_pos p).congr fun i => by
      rw [← pow_mul, mul_comm 4]
  have hb := (ward_rank_exponential_tail_tendsto hcRig (k + 5)
    (tendsto_atTop_mono (fun i => le_max_right 2 (D i)) hD_top)).const_mul 2
  refine ((ha.mul hb).mono_right (by simp only [mul_zero]; exact le_rfl)).congr' ?_
  filter_upwards [hD_top.eventually_ge_atTop 2] with i hD2
  have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr (by omega)
  have hmax : max 2 (D i) = D i := max_eq_right hD2
  rw [hmax]
  have hpow : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (k + 5) = (D i : ℝ) ^ k * (D i : ℝ) ^ 3 * (D i : ℝ) := by
    rw [← Real.rpow_add hDp,
      show (-1 : ℝ) + (k + 5) = k + ((3 : ℕ) : ℝ) + 1 by norm_num; ring,
      Real.rpow_add hDp, Real.rpow_add hDp, Real.rpow_natCast, Real.rpow_one]
  calc ((h i : ℝ) + 1) ^ p * R ^ (4 * h i) * (D i : ℝ) ^ (-1 : ℝ) *
        (2 * ((D i : ℝ) ^ (k + 5) * Real.exp (-(D i : ℝ) ^ cRig)))
      = 2 * ((h i : ℝ) + 1) ^ p * R ^ (4 * h i) *
          ((D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (k + 5)) * Real.exp (-(D i : ℝ) ^ cRig) := by ring
    _ = 2 * ((h i : ℝ) + 1) ^ p * R ^ (4 * h i) *
          ((D i : ℝ) ^ k * (D i : ℝ) ^ 3 * (D i : ℝ)) * Real.exp (-(D i : ℝ) ^ cRig) := by rw [hpow]
    _ = _ := by ring

/-- Exact simultaneous full-ensemble mean and clipped-mode covariance root on one common law. -/
theorem full_joint_root_of_package (bey : BeyTheorem24) {lam b₀ c : ℝ}
    (hl : 0 < lam) (h₀ : 0 < b₀) {s : ℕ} (hs : 3 ≤ s)
    (P : ℕ → ℝ → ℝ → ℝ) (wSpec : ∀ D, (Fin D → ℝ) → Fin D → ℝ)
    (hpkg : FullPhysicalResponseProp (c := c) hl h₀ s hs P wSpec)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (c_target : ∀ i, HsHead s (hSeq i))
    (hct_lim : Tendsto (fun i => (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) * ‖c_target i‖) atTop (𝓝 0))
    (a_target : ∀ i, Fin (hSeq i) → HsHead s (hSeq i))
    (ha_sub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (((2 ^ L.N i : ℕ) : ℝ) ^ (-ε)) *
        Real.sqrt (∑ m : Fin (hSeq i), ‖a_target i m‖ ^ 2)) atTop (𝓝 0)) :
    let A_star := effAStar hl (by omega : 2 ≤ s)
    let G_star := effGStar hl (by omega : 2 ≤ s)
    ∃ (ξ_b : ∀ i, HsHead s (hSeq i)) (v_star : ∀ i, AugHead s (hSeq i)),
      let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
        ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
      (∀ i, Continuous (ξ_total i)) ∧
      (∀ i X, ‖ξ_total i X‖ ≤ chartFixedRadius A_star G_star) ∧
      Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ,
        ‖ξ_total i X - ξ_b i‖ ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (-(7 / 8 : ℝ) + ε)) ∧
      (∀ᶠ i in atTop,
        Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w (ξ_total i w.1))
          (effFactoryMeasure hl c L i) ∧
        (∫ w, avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w (ξ_total i w.1)
          ∂effFactoryMeasure hl c L i) =
          (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
            (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
        jointResidual (c := c) hl h₀ P wSpec L hSeq A_star G_star c_target a_target ξ_b i (v_star i) = 0 ∧
        ∀ m : Fin (hSeq i),
          ((2 ^ L.N i : ℕ) : ℝ) •
            (∫ X, centeredClippedMode lam (2 ^ L.N i) m.val X •
              condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)
              ∂law lam (2 ^ L.N i)) = a_target i m) := by
  dsimp only [FullPhysicalResponseProp] at hpkg
  let A_star := effAStar hl (by omega : 2 ≤ s)
  let G_star := effGStar hl (by omega : 2 ≤ s)
  let r0 := chartFixedRadius A_star G_star
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  obtain ⟨r_phys, C_phys, I_s, C_B, hr_pos, hC_pos, hI_pos, hCB_pos, hr_half, hL⟩ := hpkg
  obtain ⟨hreg_ev, hzero, _, hinv0, hhess, hsens_all⟩ := hL L hSeq hsub c_target hct_lim
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hN1_ev : ∀ᶠ i in atTop, 1 ≤ L.N i :=
    (hD_top.eventually_ge_atTop 2).mono fun i hi => by
      by_contra h0; have : L.N i = 0 := by omega
      simp [D, this] at hi
  obtain ⟨ξ_b, hξb_half, hξb_lim, hξb_ev⟩ :=
    full_mean_root_of_package hl h₀ P wSpec hr_pos hC_pos hI_pos A_star G_star hr_half
      L hSeq c_target
      (hreg_ev.mono fun i hi ξ hξ => ⟨(hi.2 ξ hξ).1, (hi.2 ξ hξ).2.1⟩)
      hzero hinv0 hhess
  have hr0_pos : 0 < r0 := by linarith
  have hξb_ball : ∀ i, ξ_b i ∈ ball (0 : HsHead s (hSeq i)) r0 := fun i => by
    rw [mem_ball_zero_iff]; linarith [hξb_half i]
  have hpd_ev := clippedModeCov_posDef_eventually bey hl hD_top hsub
  let B_all : ℕ → ℝ := fun i =>
    C_B * (D i : ℝ) ^ 3 * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * hSeq i)
  let B_good : ℕ → ℝ := fun i =>
    C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * hSeq i)
  have hBall_nn : ∀ i, 0 ≤ B_all i := fun i =>
    mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (chamberChebR_ge_one hl)) _)
  have hBgood_nn : ∀ i, 0 ≤ B_good i := fun i =>
    mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _)
  let R := jointResidual (c := c) hl h₀ P wSpec L hSeq A_star G_star c_target a_target ξ_b
  let normZ : ∀ i, (Fin (D i) → ℝ) → ℝ := fun i X =>
    Real.sqrt (∑ a : Fin (hSeq i + 1), (whitenedAug lam (D i) (hSeq i) X a) ^ 2)
  have hZ_cont : ∀ i, Continuous (normZ i) := fun i =>
    (continuous_finset_sum _ fun a _ => (whitenedAug_cont lam (D i) (hSeq i) a).pow 2).sqrt
  have hZ_abs_le : ∀ i X a, |whitenedAug lam (D i) (hSeq i) X a| ≤ normZ i X := fun i X a => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  -- Helper: `R i 0` is subpower (`D^{-ε} ‖R i 0‖ → 0` for every `ε > 0`)
  have hR0_sub : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (D i : ℝ) ^ (-ε) * ‖R i 0‖) atTop (𝓝 0) := by
    intro ε hε
    let δ : ℝ := min (1 / 4 : ℝ) (ε / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδlt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    obtain ⟨η, hη_nn, _, hη_rate, hsens, _⟩ := hsens_all hδ0 hδlt
    obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt
      (fun i => max 2 (D i)) (fun _ => le_max_left 2 _)
      (tendsto_atTop_mono (fun i => le_max_right 2 (D i)) hD_top)
    have hZ1 := whitenedAug_moment_subpower bey hl hD_top hsub 1 (ε := ε / 4) (by positivity)
    have hZsup := whitenedAug_sup_bound bey hl hD_top hsub (ε := 1 / 8) (by norm_num)
    have htail_lim := (sublog_exp_tail_zero hD_top hsub hcRig (chamberChebR_ge_one hl)
      (4 * s + 8) (k := 5 / 4 - ε)).const_mul (2 * C_B)
    have hηZ_lim : Tendsto (fun i => (D i : ℝ) ^ (-ε) *
        ((D i : ℝ) * η i * ∫ X, normZ i X ∂law lam (D i))) atTop (𝓝 0) := by
      have h1 := hη_rate (ε / 4) (by positivity)
      refine squeeze_zero' ?_ ?_ ((h1.mul hZ1).mono_right (by simp only [mul_zero]; exact le_rfl))
      · refine Eventually.of_forall fun i => mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (hη_nn i))
            (integral_nonneg fun X => Real.sqrt_nonneg _))
      · filter_upwards [hD_top.eventually_ge_atTop 1] with i hD1
        have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
        have h1le : (1 : ℝ) ≤ (hSeq i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (hSeq i)]
        have hZint_nn : 0 ≤ ∫ X, normZ i X ^ 1 ∂law lam (D i) :=
          integral_nonneg fun X => pow_nonneg (Real.sqrt_nonneg _) 1
        have hexp : (D i : ℝ) ^ (-ε) * (D i : ℝ) ≤ (D i : ℝ) ^ (1 - δ - ε / 4) * (D i : ℝ) ^ (-(ε / 4)) := by
          rw [← Real.rpow_add hDp, ← Real.rpow_add_one hDp.ne']
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hD1) (by linarith)
        simp only [pow_one] at hZint_nn ⊢
        calc (D i : ℝ) ^ (-ε) * ((D i : ℝ) * η i * ∫ X, normZ i X ∂law lam (D i))
            = ((D i : ℝ) ^ (-ε) * (D i : ℝ)) * (η i * ∫ X, normZ i X ∂law lam (D i)) := by ring
          _ ≤ ((D i : ℝ) ^ (1 - δ - ε / 4) * (D i : ℝ) ^ (-(ε / 4))) *
                (η i * ∫ X, normZ i X ∂law lam (D i)) :=
              mul_le_mul_of_nonneg_right hexp (mul_nonneg (hη_nn i) hZint_nn)
          _ ≤ (D i : ℝ) ^ (1 - δ - ε / 4) * ((hSeq i : ℝ) + 1) * η i *
                ((D i : ℝ) ^ (-(ε / 4)) * ∫ X, normZ i X ∂law lam (D i)) := by
              have hm := mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (Real.rpow_nonneg hDp.le (1 - δ - ε / 4)) h1le)
                (mul_nonneg (hη_nn i) (mul_nonneg (Real.rpow_nonneg hDp.le (-(ε / 4))) hZint_nn))
              have he1 : (D i : ℝ) ^ (1 - δ - ε / 4) * (D i : ℝ) ^ (-(ε / 4)) * (η i * ∫ X, normZ i X ∂law lam (D i)) =
                  (D i : ℝ) ^ (1 - δ - ε / 4) * (η i * ((D i : ℝ) ^ (-(ε / 4)) * ∫ X, normZ i X ∂law lam (D i))) := by ring
              have he2 : (D i : ℝ) ^ (1 - δ - ε / 4) * ((hSeq i : ℝ) + 1) * η i * ((D i : ℝ) ^ (-(ε / 4)) * ∫ X, normZ i X ∂law lam (D i)) =
                  (D i : ℝ) ^ (1 - δ - ε / 4) * ((hSeq i : ℝ) + 1) * (η i * ((D i : ℝ) ^ (-(ε / 4)) * ∫ X, normZ i X ∂law lam (D i))) := by ring
              linarith
    have ha_lim := (ha_sub ε hε).const_mul (Real.sqrt 8)
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (((hηZ_lim.add htail_lim).add ha_lim).mono_right (by simp only [mul_zero, add_zero]; exact le_rfl))
    filter_upwards [hreg_ev, hξb_ev, hsens, hpd_ev, hZsup, hTail, hN1_ev] with
      i hreg hξe hse ⟨hD2, hpd⟩ hZs htail hN1
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr (by omega)
    let g := fun X ξ => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ
    let μ_g : HsHead s (hSeq i) := ∫ w, avgFullFourCycle hl h₀ P (wSpec (D i))
      (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i)
      (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star
      w (ξ_b i) ∂effFactoryMeasure hl c L i
    have hrc := hreg.2 (ξ_b i) (hξb_ball i)
    have hμ_eq : (∫ X, g X (ξ_b i) ∂law lam (D i)) = μ_g :=
      (avgFullFourCycle_fubini_rawDep hl h₀ P wSpec L s hSeq A_star G_star hN1
        (fun _ => ξ_b i) (hreg.1 (fun _ => ξ_b i) measurable_const
          (fun _ => (mem_ball_zero_iff.mp (hξb_ball i)).le))).symm
    have hμ_bd : ‖μ_g‖ ≤ B_all i := by
      rw [← hμ_eq]
      exact (norm_integral_le_of_norm_le_const ((inside lam (D i)).mono fun X hX =>
        (hrc.2.2.2.2.2.2 X hX).2.2.1)).trans (by rw [probReal_univ, mul_one])
    have hg_int : ∀ a, Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a •
        (g X (ξ_b i) - μ_g)) (law lam (D i)) := fun a =>
      Integrable.of_bound
        ((whitenedAug_cont lam (D i) (hSeq i) a).aestronglyMeasurable.smul
          (hrc.2.2.2.2.2.1.sub aestronglyMeasurable_const))
        ((D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i))
        ((inside lam (D i)).mono fun X hX => by
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |whitenedAug lam (D i) (hSeq i) X a| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) :=
            (hZ_abs_le i X a).trans ((hZs X).trans_eq (by norm_num))
          have h2 : ‖g X (ξ_b i) - μ_g‖ ≤ 2 * B_all i := by
            linarith [norm_sub_le (g X (ξ_b i)) μ_g, (hrc.2.2.2.2.2.2 X hX).2.2.1, hμ_bd]
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    have hR0_coord : ∀ a : Fin (hSeq i + 1), (R i 0).ofLp a =
        (D i : ℝ) • (∫ X, (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
          (g X (ξ_b i) - μ_g) ∂law lam (D i)) -
        Fin.cons (α := fun _ => HsHead s (hSeq i)) 0 (whitenedTarget lam (D := D i) (a_target i)) a := fun a => by
      dsimp only [R, jointResidual]
      simp only [augEval, WithLp.ofLp_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
      let m_D := (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
        ((D i : ℝ)⁻¹ ^ 2) • c_target i
      refine Fin.cases ?_ (fun k => ?_) a
      · simp only [whitenedAug, Fin.cons_zero, one_smul, ↓reduceIte, zero_smul, integral_zero,
          smul_zero, sub_zero]
        have hg_i : Integrable (fun X => g X (ξ_b i)) (law lam (D i)) :=
          Integrable.of_bound hrc.2.2.2.2.2.1 (B_all i)
            ((inside lam (D i)).mono fun X hX => (hrc.2.2.2.2.2.2 X hX).2.2.1)
        rw [integral_sub hg_i (integrable_const _), integral_const, probReal_univ, one_smul]
        have hF0 : (∫ X, g X (ξ_b i) ∂law lam (D i)) - m_D = 0 := by
          have := hξe.2.1; rw [hrc.2.2.2.2.1] at this
          dsimp only [m_D]; rwa [sub_add_eq_sub_sub]
        rw [hF0, smul_zero]
      · simp only [Fin.succ_ne_zero, ↓reduceIte]
        congr 1; congr 1
        have hsplit : ∀ X, whitenedAug lam (D i) (hSeq i) X k.succ • (g X (ξ_b i) - m_D) =
            whitenedAug lam (D i) (hSeq i) X k.succ • (g X (ξ_b i) - μ_g) +
            whitenedAug lam (D i) (hSeq i) X k.succ • (μ_g - m_D) := fun X => by
          rw [← smul_add]; congr 1; abel
        have hci : Integrable (fun X => whitenedAug lam (D i) (hSeq i) X k.succ • (μ_g - m_D))
            (law lam (D i)) :=
          (wall_int hl hD2 (whitenedAug_cont lam (D i) (hSeq i) k.succ)).smul_const _
        rw [integral_congr_ae (ae_of_all _ hsplit), integral_add (hg_int k.succ) hci, integral_smul_const]
        have hzm : (∫ X, whitenedAug lam (D i) (hSeq i) X k.succ ∂law lam (D i)) = 0 :=
          whitenedMode_mean_zero hl hD2 (hSeq i) k
        rw [hzm, zero_smul, add_zero]
    let uX : (Fin (D i) → ℝ) → AugHead s (hSeq i) := fun X =>
      WithLp.toLp 2 fun a => (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
        (g X (ξ_b i) - μ_g)
    have hu_int : ∀ a, Integrable (fun X => (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
        (g X (ξ_b i) - μ_g)) (law lam (D i)) := fun a => by
      by_cases ha : a = 0 <;> simp [ha, hg_int a]
    have hterm1 : ‖(WithLp.toLp 2 fun a =>
        (D i : ℝ) • ∫ X, (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
          (g X (ξ_b i) - μ_g) ∂law lam (D i))‖ ≤
        (D i : ℝ) * ∫ X, ‖uX X‖ ∂law lam (D i) := by
      have : (WithLp.toLp 2 fun a => (D i : ℝ) • ∫ X,
          (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
            (g X (ξ_b i) - μ_g) ∂law lam (D i)) =
          (D i : ℝ) • WithLp.toLp 2 fun a => ∫ X,
            (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
              (g X (ξ_b i) - μ_g) ∂law lam (D i) := by ext a; rfl
      rw [this, norm_smul, Real.norm_of_nonneg hDp.le]
      exact mul_le_mul_of_nonneg_left (lp_integrable_of_coords _ hu_int).2.2 hDp.le
    have hu_le : ∀ X, ‖uX X‖ ≤ normZ i X * ‖g X (ξ_b i) - μ_g‖ := fun X => by
      have : ‖uX X‖ ≤ ‖(WithLp.toLp 2 fun a => whitenedAug lam (D i) (hSeq i) X a •
          (g X (ξ_b i) - μ_g) : AugHead s (hSeq i))‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
        by_cases ha : a = 0 <;> simp [uX, ha]
      exact this.trans_eq (norm_toLp_smul_eq _ _)
    let E := rareParam hl δ (D i)
    have hE_m : MeasurableSet E := measurable_rareParam hl δ (D i)
    have hE_pr : (law lam (D i)).real E ≤ 2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig)) := by
      have heq : max 2 (D i) = D i := max_eq_right hD2
      generalize max 2 (D i) = m at htail heq; subst heq; exact htail
    have hu_int_norm : Integrable (fun X => ‖uX X‖) (law lam (D i)) :=
      (lp_integrable_of_coords _ hu_int).1.norm
    have hsplit_int : ∫ X, ‖uX X‖ ∂law lam (D i) ≤
        η i * (∫ X, normZ i X ∂law lam (D i)) +
          ((D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i)) * (law lam (D i)).real E := by
      have hZi : Integrable (normZ i) (law lam (D i)) := wall_int hl hD2 (hZ_cont i)
      let f_dom : (Fin (D i) → ℝ) → ℝ := fun X =>
        η i * normZ i X + E.indicator (fun _ => (D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i)) X
      have hdom_i : Integrable f_dom (law lam (D i)) :=
        (hZi.const_mul _).add ((integrable_const _).indicator hE_m)
      have hae_le : ∀ᵐ X ∂law lam (D i), ‖uX X‖ ≤ f_dom X := (inside lam (D i)).mono fun X hX => by
        dsimp only [f_dom]
        by_cases hXE : X ∈ E
        · rw [Set.indicator_of_mem hXE]
          have h1 : ‖uX X‖ ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i) :=
            (hu_le X).trans (mul_le_mul ((hZs X).trans_eq (by norm_num))
              (by linarith [norm_sub_le (g X (ξ_b i)) μ_g, (hrc.2.2.2.2.2.2 X hX).2.2.1, hμ_bd])
              (norm_nonneg _) (by positivity))
          linarith [mul_nonneg (hη_nn i) (Real.sqrt_nonneg (∑ a, (whitenedAug lam (D i) (hSeq i) X a) ^ 2))]
        · rw [Set.indicator_of_notMem hXE, add_zero]
          have hξr : ‖ξ_b i‖ ≤ r_phys := (hξb_half i).trans (by linarith)
          exact ((hu_le X).trans (mul_le_mul_of_nonneg_left
            (hse (ξ_b i) hξr X hX hXE).1 (Real.sqrt_nonneg _))).trans_eq (mul_comm _ _)
      calc ∫ X, ‖uX X‖ ∂law lam (D i) ≤ ∫ X, f_dom X ∂law lam (D i) :=
            integral_mono_ae hu_int_norm hdom_i hae_le
        _ = η i * (∫ X, normZ i X ∂law lam (D i)) +
              ((D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i)) * (law lam (D i)).real E := by
            dsimp only [f_dom]
            rw [integral_add (hZi.const_mul _) ((integrable_const _).indicator hE_m),
              integral_const_mul, integral_indicator_const _ hE_m, smul_eq_mul,
              mul_comm ((law lam (D i)).real E) _]
    have haY_norm : ‖(WithLp.toLp 2 (Fin.cons 0 (whitenedTarget lam (D := D i) (a_target i))) :
        AugHead s (hSeq i))‖ ≤ Real.sqrt 8 * Real.sqrt (∑ m : Fin (hSeq i), ‖a_target i m‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, Fin.cons_succ]
      have hspec := (whiteningMat_spec (by norm_num : (0 : ℝ) < 1 / 8) (D i) (hSeq i) hpd).2
      rw [show (1 / 8 : ℝ)⁻¹ = 8 by norm_num] at hspec
      calc Real.sqrt (∑ k, ‖whitenedTarget lam (D := D i) (a_target i) k‖ ^ 2)
          ≤ Real.sqrt (8 * ∑ m, ‖a_target i m‖ ^ 2) :=
            Real.sqrt_le_sqrt (mat_mul_hsHead_sq_sum_le _ hspec _)
        _ = Real.sqrt 8 * Real.sqrt (∑ m, ‖a_target i m‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    have hR0_tri : ‖R i 0‖ ≤
        (D i : ℝ) * ∫ X, ‖uX X‖ ∂law lam (D i) +
        Real.sqrt 8 * Real.sqrt (∑ m : Fin (hSeq i), ‖a_target i m‖ ^ 2) := by
      have hvec : R i 0 = (WithLp.toLp 2 fun a => (D i : ℝ) • ∫ X,
            (if a = 0 then (0 : ℝ) else whitenedAug lam (D i) (hSeq i) X a) •
              (g X (ξ_b i) - μ_g) ∂law lam (D i)) -
          WithLp.toLp 2 (Fin.cons 0 (whitenedTarget lam (D := D i) (a_target i))) := by
        refine WithLp.ofLp_injective 2 (funext fun a => ?_)
        simpa [WithLp.ofLp_sub] using hR0_coord a
      rw [hvec]; exact (norm_sub_le _ _).trans (add_le_add hterm1 haY_norm)
    have htail_rw : (D i : ℝ) ^ (-ε) * ((D i : ℝ) * ((D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i) *
        (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig))))) =
        2 * ((D i : ℝ) ^ (5 / 4 - ε) * (B_all i * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig))))) := by
      have hp : (D i : ℝ) ^ (-ε) * (D i : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ) = (D i : ℝ) ^ (5 / 4 - ε) := by
        rw [← Real.rpow_add_one hDp.ne', ← Real.rpow_add hDp]; congr 1; ring
      calc _ = 2 * ((D i : ℝ) ^ (-ε) * (D i : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ)) *
              (B_all i * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig)))) := by ring
        _ = _ := by rw [hp]; ring
    have hmid := mul_le_mul_of_nonneg_left hE_pr (by have := hBall_nn i; positivity :
      0 ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (2 * B_all i))
    have hmul := mul_le_mul_of_nonneg_left (hR0_tri.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hsplit_int.trans (add_le_add_right hmid _)) hDp.le) _))
      (Real.rpow_nonneg hDp.le (-ε))
    dsimp only [B_all, D] at hmul htail_rw ⊢
    linarith [hmul, htail_rw]
  -- Radius `r_D i = 32 I_s (1 + ‖R i 0‖)` and uniform subpower rate
  let r_D : ℕ → ℝ := fun i => 32 * I_s * (1 + ‖R i 0‖)
  have hrD_pos : ∀ i, 0 < r_D i := fun i => by dsimp only [r_D]; positivity
  have hrD_sub : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => (D i : ℝ) ^ (-ε) * r_D i) atTop (𝓝 0) := by
    intro ε hε
    have h1 := ((tendsto_rpow_neg_atTop hε).comp hDr_top).const_mul (32 * I_s)
    have h2 := (hR0_sub ε hε).const_mul (32 * I_s)
    exact ((h1.add h2).mono_right (by simp only [mul_zero, add_zero]; exact le_rfl)).congr fun i => by
      dsimp only [r_D, Function.comp_apply]; ring
  -- Linear & nonlinear contraction rates
  obtain ⟨η_lin, _, _, _, _, hdecor⟩ := hsens_all (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hlin_lim := hdecor ξ_b (Eventually.of_forall fun i => (hξb_half i).trans (by linarith))
  obtain ⟨cRig4, hcRig4, hTail4⟩ := ranked_tail_param bey hl (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (fun i => max 2 (D i)) (fun _ => le_max_left 2 _)
    (tendsto_atTop_mono (fun i => le_max_right 2 (D i)) hD_top)
  let B_D : ∀ i, (Fin (D i) → ℝ) → ℝ := fun i X =>
    if X ∈ rareParam hl (1 / 4) (D i) then B_all i else B_good i
  let ε_lin : ℕ → ℝ := fun i => Real.sqrt (∑ a : Fin (hSeq i + 1), ∑ b : Fin (hSeq i + 1),
    ‖(∫ X, (whitenedAug lam (D i) (hSeq i) X a * whitenedAug lam (D i) (hSeq i) X b) •
        condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_b i) ∂law lam (D i)) -
      (if a = b then physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξ_b i) else 0)‖ ^ 2)
  let ε_nl : ℕ → ℝ := fun i => r_D i / (D i : ℝ) *
    (B_good i * (∫ X, normZ i X ^ 3 ∂law lam (D i)) +
      (D i : ℝ) ^ (3 / 4 : ℝ) * B_all i * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4))))
  have hεnl_lim : Tendsto ε_nl atTop (𝓝 0) := by
    have hr1 := hrD_sub (1 / 4) (by norm_num)
    have hbg := (sublog_exp_mul_rpow_tendsto_zero hD_top hsub
      (one_le_pow₀ (polyWallR_ge_one hl) (n := 4)) (by norm_num : (0 : ℝ) < 1 / 4) (4 * s + 8)).const_mul C_B
    have hz3 := whitenedAug_moment_subpower bey hl hD_top hsub 3 (ε := 1 / 4) (by norm_num)
    have hgood_lim : Tendsto (fun i => r_D i / (D i : ℝ) *
        (B_good i * ∫ X, normZ i X ^ 3 ∂law lam (D i))) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (((hr1.mul hbg).mul hz3).mono_right (by simp only [mul_zero]; exact le_rfl))
      · refine Eventually.of_forall fun i =>
          mul_nonneg (div_nonneg (hrD_pos i).le (Nat.cast_nonneg _))
            (mul_nonneg (hBgood_nn i) (integral_nonneg fun X => pow_nonneg (Real.sqrt_nonneg _) 3))
      · filter_upwards [hD_top.eventually_ge_atTop 1] with i hD1
        have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
        have hexp : (D i : ℝ)⁻¹ ≤ (D i : ℝ) ^ (-(1 / 4 : ℝ)) * (D i : ℝ) ^ (-(1 / 4 : ℝ)) *
            (D i : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hDp, ← Real.rpow_add hDp]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hD1) (by norm_num)
        have hrest_nn : 0 ≤ r_D i * (B_good i * ∫ X, normZ i X ^ 3 ∂law lam (D i)) :=
          mul_nonneg (hrD_pos i).le
            (mul_nonneg (hBgood_nn i) (integral_nonneg fun X => pow_nonneg (Real.sqrt_nonneg _) 3))
        have hpw : (polyWallR lam ^ 4) ^ hSeq i = polyWallR lam ^ (4 * hSeq i) := (pow_mul _ _ _).symm
        dsimp only [B_good] at hrest_nn ⊢; rw [hpw, div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_right hexp hrest_nn
        linarith
    have hbad_lim : Tendsto (fun i => r_D i / (D i : ℝ) *
        ((D i : ℝ) ^ (3 / 4 : ℝ) * B_all i * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4))))) atTop (𝓝 0) := by
      have ht := (sublog_exp_tail_zero hD_top hsub hcRig4 (chamberChebR_ge_one hl) (4 * s + 8) (k := 0)).const_mul C_B
      refine ((hr1.mul ht).mono_right (by simp only [mul_zero]; exact le_rfl)).congr' ?_
      filter_upwards [hD_top.eventually_ge_atTop 1] with i hD1
      have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
      have hexp : (D i : ℝ) ^ (-(1 / 4 : ℝ)) = (D i : ℝ)⁻¹ * (D i : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hDp]; congr 1; norm_num
      simp only [Real.rpow_zero, one_mul, B_all]
      rw [hexp]; ring
    exact ((hgood_lim.add hbad_lim).mono_right (by simp only [add_zero]; exact le_rfl)).congr fun i => by
      dsimp only [ε_nl]; ring
  -- Uniform displacement bound on `closedBall 0 (r_D i)`
  have hdisp_ev : ∀ᶠ i in atTop, ∀ X : Fin (D i) → ℝ,
      (D i : ℝ)⁻¹ * normZ i X * r_D i ≤ r_phys / 2 := by
    have hZs := whitenedAug_sup_bound bey hl hD_top hsub (ε := 1 / 8) (by norm_num)
    have hr := hrD_sub (1 / 4) (by norm_num)
    have hd := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hDr_top
    filter_upwards [hD_top.eventually_ge_atTop 1, hZs,
      hr.eventually (Iic_mem_nhds zero_lt_one),
      hd.eventually (Iic_mem_nhds (half_pos hr_pos))] with i hD1 hZ hrl hdl X
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
    have h1 : normZ i X * r_D i ≤ (D i : ℝ) ^ (1 / 2 : ℝ) := by
      have hrle : r_D i ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrl (Real.rpow_nonneg hDp.le (1 / 4))
        rw [mul_one, ← mul_assoc, ← Real.rpow_add hDp, add_neg_cancel, Real.rpow_zero, one_mul] at this
        exact this
      calc normZ i X * r_D i ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul ((hZ X).trans_eq (by norm_num)) hrle (hrD_pos i).le (by positivity)
        _ = (D i : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hDp]; congr 1; norm_num
    calc (D i : ℝ)⁻¹ * normZ i X * r_D i = (D i : ℝ)⁻¹ * (normZ i X * r_D i) := by ring
      _ ≤ (D i : ℝ)⁻¹ * (D i : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (D i : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hDp]; congr 1; norm_num
      _ ≤ r_phys / 2 := hdl
  -- Apply `banach_closed_ball_two_point_root` eventually
  let GoodJ (i : ℕ) : Prop :=
    ∃ v : AugHead s (hSeq i),
      ‖v‖ ≤ r_D i ∧
      (∀ X : Fin (D i) → ℝ, ‖ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X v‖ < r0) ∧
      R i v = 0
  have hgoodJ_ev : ∀ᶠ i in atTop, GoodJ i := by
    filter_upwards [hreg_ev, hξb_ev, hdisp_ev, hpd_ev, hN1_ev, hTail4,
      whitenedAug_sup_bound bey hl hD_top hsub (ε := 1 / 8) (by norm_num),
      (hlin_lim.add hεnl_lim).eventually
        (Iic_mem_nhds (by simp only [add_zero]; exact show (0 : ℝ) < (16 * I_s)⁻¹ by positivity))] with
      i hreg ⟨_, _, _, e_b, heb_eq, heb_inv⟩ hdisp ⟨hD2, _⟩ hN1 htail4 hZs hcon_bd
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr (by omega)
    let A := blockDiagEquiv (hSeq i + 1) e_b
    have hA_inv : ‖A.symm.toContinuousLinearMap‖ ≤ 8 * I_s :=
      (blockDiagEquiv_symm_opNorm_le _ e_b).trans heb_inv
    let g := fun X ξ => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ
    let g' := fun X ξ => condFullFourCycleDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ
    let g'' := fun X ξ => condFullFourCycleDeriv2 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X ξ
    have hξv_cont : ∀ v : AugHead s (hSeq i),
        Continuous (fun X : Fin (D i) → ℝ => ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X v) :=
      fun v => continuous_const.add (continuous_const.smul (continuous_finset_sum _ fun a _ =>
        (whitenedAug_cont lam (D i) (hSeq i) a).smul continuous_const))
    have hξv_rad : ∀ v : AugHead s (hSeq i), ‖v‖ ≤ r_D i → ∀ X,
        ‖(D i : ℝ)⁻¹ • augEval (lam := lam) X v‖ ≤ r_phys / 2 := fun v hv X => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDp.le)]
      calc (D i : ℝ)⁻¹ * ‖augEval (lam := lam) X v‖
          ≤ (D i : ℝ)⁻¹ * (normZ i X * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_sum_smul_le_l2 _ v) (by positivity)
        _ ≤ (D i : ℝ)⁻¹ * (normZ i X * r_D i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ r_phys / 2 := by rw [← mul_assoc]; exact hdisp X
    have hξv_r0 : ∀ v : AugHead s (hSeq i), ‖v‖ ≤ r_D i → ∀ X,
        ‖ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X v‖ < r0 := fun v hv X =>
      (norm_add_le _ _).trans_lt (by linarith [hξb_half i, hξv_rad v hv X, hr_half])
    have hrc_b := hreg.2 (ξ_b i) (hξb_ball i)
    have hZg'_int : ∀ a b : Fin (hSeq i + 1),
        Integrable (fun X => (whitenedAug lam (D i) (hSeq i) X a * whitenedAug lam (D i) (hSeq i) X b) •
          g' X (ξ_b i)) (law lam (D i)) := fun a b =>
      Integrable.of_bound
        (((whitenedAug_cont lam (D i) (hSeq i) a).mul (whitenedAug_cont lam (D i) (hSeq i) b)).aestronglyMeasurable.smul
          hrc_b.2.2.2.1)
        ((D i : ℝ) ^ (1 / 2 : ℝ) * B_all i)
        ((inside lam (D i)).mono fun X hX => by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have ha : |whitenedAug lam (D i) (hSeq i) X a| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) :=
            (hZ_abs_le i X a).trans ((hZs X).trans_eq (by norm_num))
          have hb : |whitenedAug lam (D i) (hSeq i) X b| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) :=
            (hZ_abs_le i X b).trans ((hZs X).trans_eq (by norm_num))
          have hab : |whitenedAug lam (D i) (hSeq i) X a| * |whitenedAug lam (D i) (hSeq i) X b| ≤
              (D i : ℝ) ^ (1 / 2 : ℝ) :=
            (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq
              (by rw [← Real.rpow_add hDp]; congr 1; norm_num)
          exact mul_le_mul hab (hrc_b.2.2.2.2.2.2 X hX).2.2.2.1 (norm_nonneg _) (by positivity))
    have hZg_int : ∀ v : AugHead s (hSeq i), ‖v‖ ≤ r_D i → ∀ a : Fin (hSeq i + 1),
        Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a •
          g X (ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X v)) (law lam (D i)) := fun v hv a => by
      let ξf : (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) :=
        fun X => ξ_b i + ((2 ^ L.N i : ℕ) : ℝ)⁻¹ • augEval (lam := lam) X v
      have hfm : Measurable ξf := (hξv_cont v).measurable
      have hfr : ∀ X, ‖ξf X‖ ≤ r0 := fun X => (hξv_r0 v hv X).le
      have havg : Integrable (fun w => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i)
          A_star G_star w (ξf w.1)) (effFactoryMeasure hl c L i) :=
        hreg.1 ξf hfm hfr
      have hcm := cond_aestronglyMeasurable_rawDep (c := c) hl h₀ P wSpec L hSeq A_star G_star ξf havg
      exact Integrable.of_bound
        ((whitenedAug_cont lam (D i) (hSeq i) a).aestronglyMeasurable.smul hcm)
        ((D i : ℝ) ^ (1 / 4 : ℝ) * B_all i)
        ((inside lam (D i)).mono fun X hX => by
          rw [norm_smul, Real.norm_eq_abs]
          have ha : |whitenedAug lam (D i) (hSeq i) X a| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) :=
            (hZ_abs_le i X a).trans ((hZs X).trans_eq (by norm_num))
          have hgb := ((hreg.2 _ (mem_ball_zero_iff.mpr (hξv_r0 v hv X))).2.2.2.2.2.2 X hX).2.2.1
          exact mul_le_mul ha hgb (norm_nonneg _) (by positivity))
    have hZ_const_int : ∀ a : Fin (hSeq i + 1), ∀ u : HsHead s (hSeq i),
        Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a • u) (law lam (D i)) := fun a u =>
      (wall_int hl hD2 (whitenedAug_cont lam (D i) (hSeq i) a)).smul_const u
    have hlip : ∀ v ∈ closedBall (0 : AugHead s (hSeq i)) (r_D i),
        ∀ w ∈ closedBall (0 : AugHead s (hSeq i)) (r_D i),
        ‖R i v - R i w - A (v - w)‖ ≤ (ε_lin i + ε_nl i) * ‖v - w‖ := by
      intro v hv w hw
      rw [mem_closedBall_zero_iff] at hv hw
      let ξv : (Fin (D i) → ℝ) → HsHead s (hSeq i) := fun X => ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X v
      let ξw : (Fin (D i) → ℝ) → HsHead s (hSeq i) := fun X => ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X w
      let rem := fun X => g X (ξv X) - g X (ξw X) - g' X (ξ_b i) (ξv X - ξw X)
      let M_lin : Fin (hSeq i + 1) → Fin (hSeq i + 1) → HsOp s (hSeq i) := fun a b =>
        (∫ X, (whitenedAug lam (D i) (hSeq i) X a * whitenedAug lam (D i) (hSeq i) X b) •
          g' X (ξ_b i) ∂law lam (D i)) -
        (if a = b then physFullMeanMapDeriv1 (c := c) hl h₀ P wSpec L s hSeq A_star G_star i (ξ_b i) else 0)
      have hlin_pt : ∀ a : Fin (hSeq i + 1), ∀ X : Fin (D i) → ℝ,
          whitenedAug lam (D i) (hSeq i) X a • g' X (ξ_b i) (ξv X - ξw X) =
            (D i : ℝ)⁻¹ • ∑ b : Fin (hSeq i + 1),
              ((whitenedAug lam (D i) (hSeq i) X a * whitenedAug lam (D i) (hSeq i) X b) •
                g' X (ξ_b i)) ((v - w).ofLp b) := fun a X => by
        have hξd : ξv X - ξw X = (D i : ℝ)⁻¹ • ∑ b, whitenedAug lam (D i) (hSeq i) X b • (v - w).ofLp b := by
          dsimp only [ξv, ξw, augEval]
          rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
        rw [hξd, map_smul, _root_.map_sum, smul_comm, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => ?_; rw [map_smul, smul_smul]; rfl
      have hlin_int : ∀ a : Fin (hSeq i + 1), Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a •
          g' X (ξ_b i) (ξv X - ξw X)) (law lam (D i)) := fun a => by
        simp_rw [hlin_pt a]
        exact Integrable.smul ((D i : ℝ)⁻¹) (integrable_finset_sum _ fun b _ =>
          (ContinuousLinearMap.apply ℝ (HsHead s (hSeq i)) ((v - w).ofLp b)).integrable_comp
            (hZg'_int a b))
      have hrem_i : ∀ a : Fin (hSeq i + 1), Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a • rem X)
          (law lam (D i)) := fun a => by
        have : (fun X => whitenedAug lam (D i) (hSeq i) X a • rem X) =
            fun X => whitenedAug lam (D i) (hSeq i) X a • g X (ξv X) -
              whitenedAug lam (D i) (hSeq i) X a • g X (ξw X) -
              whitenedAug lam (D i) (hSeq i) X a • g' X (ξ_b i) (ξv X - ξw X) := by
          funext X; dsimp only [rem]; simp only [smul_sub]
        rw [this]; exact ((hZg_int v hv a).sub (hZg_int w hw a)).sub (hlin_int a)
      have hcoord : ∀ a : Fin (hSeq i + 1), (R i v - R i w - A (v - w)).ofLp a =
          (∑ b : Fin (hSeq i + 1), M_lin a b ((v - w).ofLp b)) +
          (D i : ℝ) • ∫ X, whitenedAug lam (D i) (hSeq i) X a • rem X ∂law lam (D i) := by
        intro a
        simp only [WithLp.ofLp_sub, Pi.sub_apply, A, blockDiagEquiv_apply, R, jointResidual,
          sub_sub_sub_cancel_right]
        let m_D := (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
          ((D i : ℝ)⁻¹ ^ 2) • c_target i
        have hsub_i : (∫ X, whitenedAug lam (D i) (hSeq i) X a • (g X (ξv X) - m_D) ∂law lam (D i)) -
            (∫ X, whitenedAug lam (D i) (hSeq i) X a • (g X (ξw X) - m_D) ∂law lam (D i)) =
            ∫ X, whitenedAug lam (D i) (hSeq i) X a • (g X (ξv X) - g X (ξw X)) ∂law lam (D i) := by
          have iv : Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a • (g X (ξv X) - m_D))
              (law lam (D i)) := by
            simp_rw [smul_sub]; exact (hZg_int v hv a).sub (hZ_const_int a m_D)
          have iw : Integrable (fun X => whitenedAug lam (D i) (hSeq i) X a • (g X (ξw X) - m_D))
              (law lam (D i)) := by
            simp_rw [smul_sub]; exact (hZg_int w hw a).sub (hZ_const_int a m_D)
          rw [← integral_sub iv iw]
          refine integral_congr_ae (ae_of_all _ fun X => ?_)
          dsimp only; rw [← smul_sub, sub_sub_sub_cancel_right]
        rw [← smul_sub, hsub_i]
        have hgd_eq : (fun X => whitenedAug lam (D i) (hSeq i) X a • (g X (ξv X) - g X (ξw X))) =
            fun X => whitenedAug lam (D i) (hSeq i) X a • g' X (ξ_b i) (ξv X - ξw X) +
              whitenedAug lam (D i) (hSeq i) X a • rem X := by
          funext X; dsimp only [rem]; rw [← smul_add]; congr 1; abel
        rw [hgd_eq, integral_add (hlin_int a) (hrem_i a), smul_add]
        simp_rw [hlin_pt a]
        have hti : ∀ b : Fin (hSeq i + 1), Integrable (fun X =>
            ((whitenedAug lam (D i) (hSeq i) X a * whitenedAug lam (D i) (hSeq i) X b) •
              g' X (ξ_b i)) ((v - w).ofLp b)) (law lam (D i)) := fun b =>
          (ContinuousLinearMap.apply ℝ (HsHead s (hSeq i)) ((v - w).ofLp b)).integrable_comp (hZg'_int a b)
        rw [integral_smul, integral_finset_sum Finset.univ fun b _ => hti b,
          show ((2 ^ L.N i : ℕ) : ℝ) = (D i : ℝ) from rfl, smul_inv_smul₀ hDp.ne']
        simp_rw [← ContinuousLinearMap.integral_apply (hZg'_int a _)]
        have hsum_M : ∑ b : Fin (hSeq i + 1), M_lin a b ((v - w).ofLp b) =
            (∑ b : Fin (hSeq i + 1), (∫ X, (whitenedAug lam (D i) (hSeq i) X a *
                whitenedAug lam (D i) (hSeq i) X b) • g' X (ξ_b i) ∂law lam (D i)) ((v - w).ofLp b)) -
            e_b ((v - w).ofLp a) := by
          simp only [M_lin, ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, ← heb_eq]; rfl
          · intro b _ hba; simp [hba.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp only [WithLp.ofLp_sub, Pi.sub_apply] at hsum_M ⊢; rw [hsum_M]; abel
      have hvec_eq : R i v - R i w - A (v - w) =
          WithLp.toLp 2 (fun a => ∑ b, M_lin a b ((v - w).ofLp b)) +
          (D i : ℝ) • WithLp.toLp 2 (fun a => ∫ X, whitenedAug lam (D i) (hSeq i) X a • rem X ∂law lam (D i)) := by
        refine WithLp.ofLp_injective 2 (funext fun a => ?_)
        simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using hcoord a
      rw [hvec_eq]
      have hlin_bd : ‖(WithLp.toLp 2 fun a => ∑ b, M_lin a b ((v - w).ofLp b) : AugHead s (hSeq i))‖ ≤
          ε_lin i * ‖v - w‖ := norm_blockOp_le_hs M_lin (v - w)
      let rX := fun X => (D i : ℝ)⁻¹ * normZ i X * r_D i
      have hrem_pt : ∀ X, order lam X →
          ‖rem X‖ ≤ (D i : ℝ)⁻¹ ^ 2 * r_D i * B_D i X * normZ i X ^ 2 * ‖v - w‖ := fun X hX => by
        have hrX_le : rX X ≤ r_phys / 2 := hdisp X
        have hsub_b : ∀ z ∈ closedBall (ξ_b i) (rX X), z ∈ ball 0 r0 := fun z hz => by
          rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hz
          have := norm_le_insert' z (ξ_b i); linarith [hξb_half i, hr_half]
        have hBD_nn : 0 ≤ B_D i X := by dsimp only [B_D]; split_ifs <;> [exact hBall_nn i; exact hBgood_nn i]
        have hmv := (fderiv_and_two_point_of_hess_le (g X) (g' X) (g'' X) hBD_nn
          (fun z hz => ((hreg.2 z (hsub_b z hz)).2.2.2.2.2.2 X hX).1)
          (fun z hz => ((hreg.2 z (hsub_b z hz)).2.2.2.2.2.2 X hX).2.1)
          (fun z hz => by
            dsimp only [B_D]; split_ifs with hXE
            · exact ((hreg.2 z (hsub_b z hz)).2.2.2.2.2.2 X hX).2.2.2.2.1
            · exact ((hreg.2 z (hsub_b z hz)).2.2.2.2.2.2 X hX).2.2.2.2.2 hXE)).2
          (ξv X) (by
            rw [mem_closedBall, dist_eq_norm]; dsimp only [ξv, rX]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
            calc (D i : ℝ)⁻¹ * ‖augEval (lam := lam) X v‖ ≤ (D i : ℝ)⁻¹ * (normZ i X * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (norm_sum_smul_le_l2 _ v) (by positivity)
              _ ≤ (D i : ℝ)⁻¹ * normZ i X * r_D i := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (by positivity))
          (ξw X) (by
            rw [mem_closedBall, dist_eq_norm]; dsimp only [ξw, rX]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
            calc (D i : ℝ)⁻¹ * ‖augEval (lam := lam) X w‖ ≤ (D i : ℝ)⁻¹ * (normZ i X * ‖w‖) :=
                  mul_le_mul_of_nonneg_left (norm_sum_smul_le_l2 _ w) (by positivity)
              _ ≤ (D i : ℝ)⁻¹ * normZ i X * r_D i := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)) (by positivity))
        have hdiff_le : ‖ξv X - ξw X‖ ≤ (D i : ℝ)⁻¹ * normZ i X * ‖v - w‖ := by
          have : ξv X - ξw X = (D i : ℝ)⁻¹ • augEval (lam := lam) X (v - w) := by
            dsimp only [ξv, ξw, augEval]
            rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
          rw [this, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left (norm_sum_smul_le_l2 _ (v - w)) (by positivity)
        have hrX_nn : 0 ≤ rX X := by dsimp only [rX]; positivity
        calc ‖rem X‖ ≤ (B_D i X * rX X) * ‖ξv X - ξw X‖ := hmv
          _ ≤ (B_D i X * rX X) * ((D i : ℝ)⁻¹ * normZ i X * ‖v - w‖) :=
              mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hBD_nn hrX_nn)
          _ = _ := by dsimp only [rX]; ring
      let E4 := rareParam hl (1 / 4) (D i)
      have hE4_m : MeasurableSet E4 := measurable_rareParam hl (1 / 4) (D i)
      have hE4_pr : (law lam (D i)).real E4 ≤ 2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4)) := by
        have heq : max 2 (D i) = D i := max_eq_right hD2
        generalize max 2 (D i) = m at htail4 heq; subst heq; exact htail4
      have hZ3i : Integrable (fun X => normZ i X ^ 3) (law lam (D i)) :=
        wall_int hl hD2 ((hZ_cont i).pow 3)
      let dom : (Fin (D i) → ℝ) → ℝ := fun X =>
        ((D i : ℝ)⁻¹ ^ 2 * r_D i * ‖v - w‖) *
          (B_good i * normZ i X ^ 3 + E4.indicator (fun _ => (D i : ℝ) ^ (3 / 4 : ℝ) * B_all i) X)
      have hdom_i : Integrable dom (law lam (D i)) :=
        ((hZ3i.const_mul _).add ((integrable_const _).indicator hE4_m)).const_mul _
      have hnl_bd : ‖(D i : ℝ) • WithLp.toLp 2 (fun a => ∫ X, whitenedAug lam (D i) (hSeq i) X a • rem X ∂law lam (D i))‖ ≤
          ε_nl i * ‖v - w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hDp.le]
        have h1 := (lp_integrable_of_coords _ hrem_i).2.2
        have h2 : ∫ X, ‖(WithLp.toLp 2 fun a => whitenedAug lam (D i) (hSeq i) X a • rem X : AugHead s (hSeq i))‖ ∂law lam (D i) ≤
            ∫ X, dom X ∂law lam (D i) := by
          refine integral_mono_ae (lp_integrable_of_coords _ hrem_i).1.norm hdom_i
            ((inside lam (D i)).mono fun X hX => ?_)
          dsimp only; rw [norm_toLp_smul_eq]
          have hpt : normZ i X * ‖rem X‖ ≤
              normZ i X * ((D i : ℝ)⁻¹ ^ 2 * r_D i * B_D i X * normZ i X ^ 2 * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left (hrem_pt X hX) (Real.sqrt_nonneg _)
          have hcoef_nn : 0 ≤ (D i : ℝ)⁻¹ ^ 2 * r_D i * ‖v - w‖ := by positivity
          dsimp only [dom, B_D] at hpt ⊢
          by_cases hXE : X ∈ E4
          · rw [if_pos hXE] at hpt; rw [Set.indicator_of_mem hXE]
            have hz3 : normZ i X ^ 3 ≤ (D i : ℝ) ^ (3 / 4 : ℝ) := by
              calc normZ i X ^ 3 ≤ ((D i : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
                    pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hZs X).trans_eq (by norm_num)) 3
                _ = (D i : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDp.le]; norm_num
            have hbd1 : normZ i X * ((D i : ℝ)⁻¹ ^ 2 * r_D i * B_all i * normZ i X ^ 2 * ‖v - w‖) ≤
                ((D i : ℝ)⁻¹ ^ 2 * r_D i * ‖v - w‖) * ((D i : ℝ) ^ (3 / 4 : ℝ) * B_all i) := by
              have hrw : normZ i X * ((D i : ℝ)⁻¹ ^ 2 * r_D i * B_all i * normZ i X ^ 2 * ‖v - w‖) =
                  ((D i : ℝ)⁻¹ ^ 2 * r_D i * ‖v - w‖) * (normZ i X ^ 3 * B_all i) := by ring
              rw [hrw]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz3 (hBall_nn i)) hcoef_nn
            have hgnn : 0 ≤ B_good i * normZ i X ^ 3 :=
              mul_nonneg (hBgood_nn i) (pow_nonneg (Real.sqrt_nonneg _) 3)
            exact (hpt.trans hbd1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgnn) hcoef_nn)
          · rw [if_neg hXE] at hpt; rw [Set.indicator_of_notMem hXE, add_zero]
            exact hpt.trans_eq (by ring)
        have h3 : ∫ X, dom X ∂law lam (D i) ≤ ((D i : ℝ)⁻¹ ^ 2 * r_D i * ‖v - w‖) *
            (B_good i * (∫ X, normZ i X ^ 3 ∂law lam (D i)) +
              (D i : ℝ) ^ (3 / 4 : ℝ) * B_all i * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig4)))) := by
          dsimp only [dom]
          rw [integral_const_mul, integral_add (hZ3i.const_mul _) ((integrable_const _).indicator hE4_m),
            integral_const_mul, integral_indicator_const _ hE4_m, smul_eq_mul, mul_comm ((law lam (D i)).real E4)]
          exact mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left hE4_pr (mul_nonneg (by positivity) (hBall_nn i))) _) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hDp.le
        dsimp only [ε_nl]
        calc (D i : ℝ) * ‖WithLp.toLp 2 fun a => ∫ X, whitenedAug lam (D i) (hSeq i) X a • rem X ∂law lam (D i)‖
            ≤ _ := h4
          _ = _ := by field_simp [hDp.ne']
      exact (norm_add_le _ _).trans (by linarith [hlin_bd, hnl_bd])
    have hε_nn : 0 ≤ ε_lin i + ε_nl i := add_nonneg (Real.sqrt_nonneg _) (by
      dsimp only [ε_nl]; exact mul_nonneg (div_nonneg (hrD_pos i).le hDp.le)
        (add_nonneg (mul_nonneg (hBgood_nn i) (integral_nonneg fun X => pow_nonneg (Real.sqrt_nonneg _) 3))
          (mul_nonneg (mul_nonneg (by positivity) (hBall_nn i)) (by positivity))))
    have hcon : (8 * I_s) * (ε_lin i + ε_nl i) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hcon_bd (by positivity : 0 ≤ 8 * I_s)
      have heq : (8 * I_s) * (16 * I_s)⁻¹ = 1 / 2 := by field_simp [hI_pos.ne']; ring
      linarith
    have hr0_c : ‖A.symm (R i 0)‖ ≤ r_D i / 2 := by
      calc ‖A.symm (R i 0)‖ ≤ (8 * I_s) * ‖R i 0‖ :=
            (A.symm.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hA_inv (norm_nonneg _))
        _ ≤ r_D i / 2 := by dsimp only [r_D]; nlinarith [hI_pos, norm_nonneg (R i 0)]
    obtain ⟨v, hv_mem, hvR, _, _⟩ :=
      banach_closed_ball_two_point_root (R i) A (B := 8 * I_s) (ε := ε_lin i + ε_nl i) (r := r_D i)
        (by positivity) hε_nn (hrD_pos i).le hA_inv hlip hcon hr0_c
    rw [mem_closedBall_zero_iff] at hv_mem
    exact ⟨v, hv_mem, hξv_r0 v hv_mem, hvR⟩
  -- Total deterministic choice (0 off `GoodJ i`)
  let v_star : ∀ i, AugHead s (hSeq i) := fun i => if h : GoodJ i then Classical.choose h else 0
  let ξ_total : ∀ i, (Fin (D i) → ℝ) → HsHead s (hSeq i) := fun i X =>
    ξ_b i + (D i : ℝ)⁻¹ • augEval (lam := lam) X (v_star i)
  refine ⟨ξ_b, v_star, ?_, ?_, hξb_lim, ?_, ?_⟩
  · intro i
    exact continuous_const.add (continuous_const.smul (continuous_finset_sum _ fun a _ =>
      (whitenedAug_cont lam (D i) (hSeq i) a).smul continuous_const))
  · intro i X
    dsimp only [ξ_total, v_star]
    split_ifs with h
    · exact ((Classical.choose_spec h).2.1 X).le
    · simp only [augEval, WithLp.ofLp_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
      linarith [hξb_half i, hr_half]
  · intro ε hε
    filter_upwards [hgoodJ_ev, hD_top.eventually_ge_atTop 1,
      whitenedAug_sup_bound bey hl hD_top hsub (ε := ε / 2) (by positivity),
      (hrD_sub (ε / 2) (by positivity)).eventually (Iic_mem_nhds zero_lt_one)] with
      i hJ hD1 hZs hrl X
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr hD1
    have hv_le : ‖v_star i‖ ≤ r_D i := by
      dsimp only [v_star]; rw [dif_pos hJ]; exact (Classical.choose_spec hJ).1
    have hrle : r_D i ≤ (D i : ℝ) ^ (ε / 2) := by
      have := mul_le_mul_of_nonneg_left hrl (Real.rpow_nonneg hDp.le (ε / 2))
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hDp, add_neg_cancel, Real.rpow_zero, one_mul] at this
      exact this
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (D i : ℝ)⁻¹ * ‖augEval (lam := lam) X (v_star i)‖
        ≤ (D i : ℝ)⁻¹ * (normZ i X * r_D i) :=
          mul_le_mul_of_nonneg_left ((norm_sum_smul_le_l2 _ _).trans
            (mul_le_mul_of_nonneg_left hv_le (Real.sqrt_nonneg _))) (by positivity)
      _ ≤ (D i : ℝ)⁻¹ * ((D i : ℝ) ^ ((1 / 8 : ℝ) + ε / 2) * (D i : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hZs X) hrle (hrD_pos i).le (by positivity)) (by positivity)
      _ = (D i : ℝ) ^ (-(7 / 8 : ℝ) + ε) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hDp, ← Real.rpow_add hDp]; congr 1; ring
  · filter_upwards [hgoodJ_ev, hreg_ev, hpd_ev, hN1_ev] with i hJ hreg ⟨hD2, hpd⟩ hN1
    haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
    have hDp : (0 : ℝ) < D i := Nat.cast_pos.mpr (by omega)
    have hspec := Classical.choose_spec hJ
    have hv_eq : v_star i = Classical.choose hJ := by dsimp only [v_star]; rw [dif_pos hJ]
    have hξ_ball_i : ∀ X, ξ_total i X ∈ ball 0 r0 := fun X => by
      rw [mem_ball_zero_iff]; dsimp only [ξ_total]; rw [hv_eq]; exact hspec.2.1 X
    have hξ_rad : ∀ X, ‖ξ_total i X‖ ≤ r0 := fun X => (mem_ball_zero_iff.mp (hξ_ball_i X)).le
    have hRv : R i (v_star i) = 0 := by rw [hv_eq]; exact hspec.2.2
    have havg_int := hreg.1 (ξ_total i) (continuous_const.add (continuous_const.smul
      (continuous_finset_sum _ fun a _ =>
        (whitenedAug_cont lam (D i) (hSeq i) a).smul continuous_const))).measurable hξ_rad
    let m_D := (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
      ((D i : ℝ)⁻¹ ^ 2) • c_target i
    have hg_i : Integrable (fun X => condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star
        i X (ξ_total i X)) (law lam (D i)) :=
      Integrable.of_bound
        (cond_aestronglyMeasurable_rawDep hl h₀ P wSpec L hSeq A_star G_star _ havg_int)
        (B_all i)
        ((inside lam (D i)).mono fun X hX =>
          ((hreg.2 _ (hξ_ball_i X)).2.2.2.2.2.2 X hX).2.2.1)
    have hmean : (∫ w, avgFullFourCycle hl h₀ P (wSpec (D i))
        (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star
        w (ξ_total i w.1) ∂effFactoryMeasure hl c L i) = m_D := by
      have h0 := congrArg (fun u => u.ofLp 0) hRv
      dsimp only [R, jointResidual] at h0
      simp only [WithLp.ofLp_zero, Pi.zero_apply, whitenedAug, Fin.cons_zero, one_smul, sub_zero,
        smul_eq_zero, hDp.ne', false_or] at h0
      rw [integral_sub hg_i (integrable_const _), integral_const, probReal_univ, one_smul] at h0
      rw [avgFullFourCycle_fubini_rawDep hl h₀ P wSpec L s hSeq A_star G_star hN1 _ havg_int]
      exact sub_eq_zero.mp (h0.resolve_left (show ((2 ^ L.N i : ℕ) : ℝ) ≠ 0 from hDp.ne'))
    refine ⟨havg_int, hmean, hRv, fun m => ?_⟩
    have hWSW := (whiteningMat_spec (by norm_num : (0 : ℝ) < 1 / 8) (D i) (hSeq i) hpd).1
    have hUg_int : ∀ r : Fin (hSeq i), Integrable (fun X =>
        centeredClippedMode lam (D i) r.val X •
          condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X))
        (law lam (D i)) := fun r =>
      have hMU := centeredClippedMode_abs_le hl hD2 r.val
      Integrable.of_bound
        ((centeredClippedMode_cont lam (D i) r.val).aestronglyMeasurable.smul hg_i.aestronglyMeasurable)
        (2 * threshold lam (D i) r.val * B_all i)
        ((inside lam (D i)).mono fun X hX => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hMU X)
            (((hreg.2 _ (hξ_ball_i X)).2.2.2.2.2.2 X hX).2.2.1) (norm_nonneg _)
            (le_trans (abs_nonneg _) (hMU X)))
    have hpull : ∀ k : Fin (hSeq i),
        ∑ r : Fin (hSeq i), whiteningMat lam (D i) (hSeq i) k r •
          ((D i : ℝ) • ∫ X, centeredClippedMode lam (D i) r.val X •
            condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)
            ∂law lam (D i)) =
        ∑ r : Fin (hSeq i), whiteningMat lam (D i) (hSeq i) k r • a_target i r := fun k => by
      have hk := congrArg (fun u => u.ofLp k.succ) hRv
      dsimp only [R, jointResidual] at hk
      simp only [WithLp.ofLp_zero, Pi.zero_apply, whitenedAug, Fin.cons_succ] at hk
      have hk' := sub_eq_zero.mp hk
      have hYk_eq : (fun X => whitenedMode lam (D i) (hSeq i) X k •
          condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)) =
          fun X => ∑ r, whiteningMat lam (D i) (hSeq i) k r •
            (centeredClippedMode lam (D i) r.val X •
              condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)) := by
        funext X; unfold whitenedMode; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun r _ => (smul_smul _ _ _).symm
      have hWUg_int : ∀ r : Fin (hSeq i), Integrable (fun X =>
          whiteningMat lam (D i) (hSeq i) k r •
            (centeredClippedMode lam (D i) r.val X •
              condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)))
          (law lam (D i)) := fun r =>
        (hUg_int r).smul (whiteningMat lam (D i) (hSeq i) k r)
      have hYk_int : Integrable (fun X => whitenedMode lam (D i) (hSeq i) X k •
          condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X))
          (law lam (D i)) := by
        rw [hYk_eq]; exact integrable_finset_sum Finset.univ fun r _ => hWUg_int r
      have hYc_int : Integrable (fun X => whitenedMode lam (D i) (hSeq i) X k • m_D) (law lam (D i)) :=
        (wall_int hl hD2 (whitenedMode_cont lam (D i) (hSeq i) k)).smul_const _
      simp_rw [smul_sub] at hk'
      rw [integral_sub hYk_int hYc_int, integral_smul_const, whitenedMode_mean_zero hl hD2 (hSeq i) k,
        zero_smul, sub_zero] at hk'
      change _ = whitenedTarget lam (D := D i) (a_target i) k
      rw [← hk', Finset.sum_congr rfl (fun r _ => smul_comm (whiteningMat lam (D i) (hSeq i) k r) (D i : ℝ) _),
        ← Finset.smul_sum]
      congr 1
      rw [hYk_eq, integral_finset_sum Finset.univ fun r _ => hWUg_int r]
      exact Finset.sum_congr rfl fun r _ => (integral_smul _ _).symm
    exact mat_cancel_of_mul_eq_one _ _ hWSW _ _ hpull m

end SixBirdsBH.Replica.Gravitational.WallRoot
