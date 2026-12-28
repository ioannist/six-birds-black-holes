import SixBirdsBH.Replica.Gravitational.WallChartTransfer
import SixBirdsBH.Replica.Gravitational.WallChartConnected

/-!
# M4B.3b File 3: Fast Value-Level Comparison and Uniform Cell Hessian (`physMeanMap_uniform_hessian`)

This module closes the uniform Hessian estimate for the cell-evaluated physical response map
`physMeanMap` on the selected dyadic schedule with explicit fixed radius `r_cell > 0` and uniform
constant `C_cell > 0` independent of `D`, `h`, `J₀`, `J`, `θ`, the laboratory `L`, and the
sublogarithmic head schedule `hSeq`.

## Mathematical Architecture
1. **1D Symmetric Second-Difference Transfer (`norm_deriv2_le_of_symm_diff2`):**
   For any `C²` curve `f : ℝ → E` with `sup_{|s| ≤ t} ‖f s‖ ≤ ε` and `‖f'' s - f'' 0‖ ≤ B |s|`,
   two applications of the mean value theorem give `‖f'' 0‖ ≤ 4 ε / t² + 2 B t` — avoiding any
   third-order Bochner differentiation.
2. **D^{o(1)} Second-Derivative Lipschitz Ceilings:**
   Pointwise entrywise Lipschitz bounds on `chartBlocksMat`, `chartBlocksDeriv1`, `chartBlocksDeriv2`
   and on 1D scalar products in `modelFourCycleFlat` yield explicit `D^{o(1)}` Lipschitz bounds for
   the second derivatives of both `physMeanMap` and `modelFourCycleFlat` along unit lines.
3. **Fast Value-Level Transfer (`physMeanMap_sub_modelFourCycleFlat_fast`):**
   On `goodAdmitted ∧ chartEventE ∧ pureCellConcEvent`, `measA_and_measGamma_calib_diff_le` and
   `meas_raw_sub_model_schur_le` replace random `(Q_base, measAlpha, measBeta)` by deterministic
   `(Y_mat, symAlpha_PM, symBeta_PM)` at cost `D^{-1/8 + o(1)}`. Expanding `cellFourCycleObs4`
   on `M_det` gives an exact 16-term linear combination of length-`≤ 12` `wordTrace`s, whose
   `effFactoryMeasure` mean matches `modelFourCycleFlat` to `D^{-1/8 + o(1)}` via
   `wordTrace_mean_sub_geodesic_le`, `geodesicWordMean_sub_nBar_le`, `eff_deltaPM_le_rpow_eventually`,
   `cumulantProd_sub_flat_le`, and `coarseBlockCalibrated_cumulant1_and_2`.
4. **Master Endpoint (`physMeanMap_uniform_hessian`):**
   Combining `modelFourCycleFlatPM_uniform_hessian` with `norm_deriv2_le_of_symm_diff2` at step
   `t = D^{-1/24}` and real polarization (`norm_fderiv2_le_of_diag_jet2`) gives
   `‖physMeanMapDeriv2 ... i ξ‖ ≤ C_cell` uniformly on `‖ξ‖ ≤ r_cell`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1600000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩
private abbrev instContinuousENormHsOp2 {s h : ℕ} :
    ContinuousENorm (HsHead s h →L[ℝ] HsOp s h) :=
  @SeminormedAddGroup.toContinuousENorm (HsHead s h →L[ℝ] HsOp s h) _
attribute [local instance] instContinuousENormHsOp2

/-! ### Section 1: 1D Symmetric Second-Difference Lemma & Elementary Tools -/

section ElemTools

/-- **1D Symmetric Second-Difference Bound (Zero Order-3 Differentiation):**
If `f : ℝ → E` has first derivative `f'` and second derivative `f''` on `[-t, t]` (`t > 0`),
with `‖f s‖ ≤ ε` and `‖f'' s - f'' 0‖ ≤ B * |s|` on `[-t, t]`, then
`‖f'' 0‖ ≤ 4 * ε / t ^ 2 + 2 * B * t`. -/
theorem norm_deriv2_le_of_symm_diff2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {t ε B : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hf' : ∀ s ∈ Set.Icc (-t) t, HasDerivAt f (f' s) s)
    (hf'' : ∀ s ∈ Set.Icc (-t) t, HasDerivAt f' (f'' s) s)
    (hfb : ∀ s ∈ Set.Icc (-t) t, ‖f s‖ ≤ ε)
    (hlip : ∀ s ∈ Set.Icc (-t) t, ‖f'' s - f'' 0‖ ≤ B * |s|) :
    ‖f'' 0‖ ≤ 4 * ε / t ^ 2 + 2 * B * t := by
  let g : ℝ → E := fun s => f s + f (-s) - (2 : ℝ) • f 0 - (s ^ 2) • f'' 0
  let g' : ℝ → E := fun s => f' s - f' (-s) - (2 * s) • f'' 0
  let g'' : ℝ → E := fun s => (f'' s - f'' 0) + (f'' (-s) - f'' 0)
  have hg0 : g 0 = 0 := by simp [g, two_smul]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hmem_neg : ∀ {s : ℝ}, s ∈ Set.Icc 0 t → -s ∈ Set.Icc (-t) t := fun {s} hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmem_pos : ∀ {s : ℝ}, s ∈ Set.Icc 0 t → s ∈ Set.Icc (-t) t := fun {s} hs =>
    ⟨by linarith [hs.1], hs.2⟩
  have hdg : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s := fun s hs => by
    have h1 := hf' s (hmem_pos hs)
    have h2 : HasDerivAt (fun u => f (-u)) (-f' (-s)) s := by
      have hc := (hf' (-s) (hmem_neg hs)).scomp s (hasDerivAt_neg s)
      simpa [neg_smul, one_smul] using hc
    have h3 : HasDerivAt (fun u => (u ^ 2) • f'' 0) ((2 * s) • f'' 0) s := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      exact hp.smul_const (f'' 0)
    have h4 := ((h1.add h2).sub (hasDerivAt_const s ((2 : ℝ) • f 0))).sub h3
    refine h4.congr_deriv ?_
    dsimp only [g']; abel
  have hdg' : ∀ s ∈ Set.Icc 0 t, HasDerivAt g' (g'' s) s := fun s hs => by
    have h1 := hf'' s (hmem_pos hs)
    have h2 : HasDerivAt (fun u => f' (-u)) (-f'' (-s)) s := by
      have hc := (hf'' (-s) (hmem_neg hs)).scomp s (hasDerivAt_neg s)
      simpa [neg_smul, one_smul] using hc
    have h3 : HasDerivAt (fun u => (2 * u) • f'' 0) ((2 : ℝ) • f'' 0) s := by
      have hp : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact hp.smul_const (f'' 0)
    have h4 := (h1.sub h2).sub h3
    refine h4.congr_deriv ?_
    dsimp only [g'']; rw [two_smul]; abel
  have hg''_bd : ∀ s ∈ Set.Icc 0 t, ‖g'' s‖ ≤ 2 * B * t := fun s hs => by
    have h1 := hlip s (hmem_pos hs)
    have h2 := hlip (-s) (hmem_neg hs)
    rw [abs_of_nonneg hs.1] at h1
    rw [abs_neg, abs_of_nonneg hs.1] at h2
    calc ‖g'' s‖ ≤ ‖f'' s - f'' 0‖ + ‖f'' (-s) - f'' 0‖ := norm_add_le _ _
      _ ≤ B * s + B * s := add_le_add h1 h2
      _ ≤ 2 * B * t := by nlinarith [hs.2, hB]
  have hg'_bd : ∀ s ∈ Set.Icc 0 t, ‖g' s‖ ≤ 2 * B * t ^ 2 := fun s hs => by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := g'') (s := Set.Icc 0 t) (x := 0) (y := s) (C := 2 * B * t)
      (fun u hu => (hdg' u hu).hasDerivWithinAt)
      (fun u hu => hg''_bd u hu)
      (convex_Icc 0 t) ⟨le_rfl, ht.le⟩ hs
    rw [hg'0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmv
    calc ‖g' s‖ ≤ 2 * B * t * s := hmv
      _ ≤ 2 * B * t * t := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = 2 * B * t ^ 2 := by ring
  have hg_bd : ‖g t‖ ≤ 2 * B * t ^ 3 := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g') (s := Set.Icc 0 t) (x := 0) (y := t) (C := 2 * B * t ^ 2)
      (fun u hu => (hdg u hu).hasDerivWithinAt)
      (fun u hu => hg'_bd u hu)
      (convex_Icc 0 t) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.le] at hmv
    linarith [show 2 * B * t ^ 2 * t = 2 * B * t ^ 3 by ring]
  have hdecomp : (t ^ 2) • f'' 0 = (f t + f (-t) - (2 : ℝ) • f 0) - g t := by
    dsimp only [g]; abel
  have hnorm_t2 : t ^ 2 * ‖f'' 0‖ ≤ 4 * ε + 2 * B * t ^ 3 := by
    have h1 : ‖(t ^ 2) • f'' 0‖ = t ^ 2 * ‖f'' 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    rw [← h1, hdecomp]
    have hft := hfb t ⟨by linarith, le_rfl⟩
    have hfnt := hfb (-t) ⟨le_rfl, by linarith⟩
    have hf0 := hfb 0 ⟨by linarith, ht.le⟩
    have htri1 : ‖f t + f (-t) - (2 : ℝ) • f 0‖ ≤ 4 * ε := by
      calc ‖f t + f (-t) - (2 : ℝ) • f 0‖
          ≤ ‖f t + f (-t)‖ + ‖(2 : ℝ) • f 0‖ := norm_sub_le _ _
        _ ≤ (‖f t‖ + ‖f (-t)‖) + 2 * ‖f 0‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (ε + ε) + 2 * ε := by linarith
        _ = 4 * ε := by ring
    exact (norm_sub_le _ _).trans (add_le_add htri1 hg_bd)
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hdiv : ‖f'' 0‖ ≤ (4 * ε + 2 * B * t ^ 3) / t ^ 2 :=
    (le_div_iff₀' ht2).mpr hnorm_t2
  have hrew : (4 * ε + 2 * B * t ^ 3) / t ^ 2 = 4 * ε / t ^ 2 + 2 * B * t := by
    field_simp [ht.ne']
  linarith

/-- Elementary Lipschitz bound for `x ↦ (√(1 + x))⁻¹` on `[-1/2, ∞)`. -/
theorem invSqrt_one_add_sub_le {x y : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) (hy : -(1 / 2 : ℝ) ≤ y) :
    |(Real.sqrt (1 + x))⁻¹ - (Real.sqrt (1 + y))⁻¹| ≤ 2 * |x - y| := by
  have hx1 : (1 / 2 : ℝ) ≤ 1 + x := by linarith
  have hy1 : (1 / 2 : ℝ) ≤ 1 + y := by linarith
  have hsqx : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  have hsqy : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
  have hdiff : (Real.sqrt (1 + x))⁻¹ - (Real.sqrt (1 + y))⁻¹ =
      (y - x) / (Real.sqrt (1 + x) * Real.sqrt (1 + y) * (Real.sqrt (1 + x) + Real.sqrt (1 + y))) := by
    have hmul : (Real.sqrt (1 + y) - Real.sqrt (1 + x)) * (Real.sqrt (1 + x) + Real.sqrt (1 + y)) = y - x := by
      have h1 : Real.sqrt (1 + y) * Real.sqrt (1 + y) = 1 + y := Real.mul_self_sqrt (by linarith)
      have h2 : Real.sqrt (1 + x) * Real.sqrt (1 + x) = 1 + x := Real.mul_self_sqrt (by linarith)
      linarith
    have hne : Real.sqrt (1 + x) + Real.sqrt (1 + y) ≠ 0 := by positivity
    field_simp [hsqx.ne', hsqy.ne', hne]
    linarith
  have hden_pos : 0 < Real.sqrt (1 + x) * Real.sqrt (1 + y) * (Real.sqrt (1 + x) + Real.sqrt (1 + y)) := by positivity
  rw [hdiff, abs_div, abs_sub_comm, abs_of_pos hden_pos]
  have hden : (1 / 2 : ℝ) ≤ Real.sqrt (1 + x) * Real.sqrt (1 + y) * (Real.sqrt (1 + x) + Real.sqrt (1 + y)) := by
    have hsq_half : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt hx1
    have hsq_half' : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 + y) := Real.sqrt_le_sqrt hy1
    have hprod : (1 / 2 : ℝ) ≤ Real.sqrt (1 + x) * Real.sqrt (1 + y) := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) := (Real.mul_self_sqrt (by norm_num)).symm
        _ ≤ Real.sqrt (1 + x) * Real.sqrt (1 + y) := mul_le_mul hsq_half hsq_half' (Real.sqrt_nonneg _) hsqx.le
    have hsum : (1 : ℝ) ≤ Real.sqrt (1 + x) + Real.sqrt (1 + y) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    nlinarith
  calc |x - y| / (Real.sqrt (1 + x) * Real.sqrt (1 + y) * (Real.sqrt (1 + x) + Real.sqrt (1 + y)))
      ≤ |x - y| / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
    _ = 2 * |x - y| := by ring

/-- Crude `K²` operator-norm ceiling on `schurMulCLM`: `‖schurMulCLM c‖ ≤ K² * max_{u,v} ‖c u v‖`,
requiring the entrywise bound only on nonempty fibre pairs `(u, v)`. -/
theorem schurMulCLM_opNorm_le_card_sq {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ u v, Nonempty (E u) → Nonempty (E v) → ‖c u v‖ ≤ B) :
    ‖schurMulCLM (E := E) c‖ ≤ (Fintype.card C : ℝ) ^ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
  have hdecomp : schurMulCLM (E := E) c A =
      ∑ u : C, ∑ v : C, c u v •
        (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) * A *
         Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0)) := by
    ext p q
    simp only [schurMulCLM_apply, schurMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single q.1]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hdiag_le : ∀ u : C,
      ‖(Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) :
        Matrix (Σ a, E a) (Σ a, E a) ℂ)‖ ≤ 1 := fun u => by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
        LinearMap.toContinuousLinearMap
        (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0))) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
          LinearMap.toContinuousLinearMap
          (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0))) x‖ ^ 2 =
          ∑ p : Σ a, E a, ‖if p.1 = u then x p else 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ => ?_
        change ‖(Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) *ᵥ fun q => x q) p‖ ^ 2 = _
        rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
      rw [hlhs, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ => by split_ifs <;> simp [sq_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hdecomp]
  calc ‖∑ u : C, ∑ v : C, c u v •
          (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) * A *
           Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0))‖
      ≤ ∑ u : C, ∑ v : C, ‖c u v •
          (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) * A *
           Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ ∑ _u : C, ∑ _v : C, B * ‖A‖ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
        by_cases hu : Nonempty (E u)
        · by_cases hv : Nonempty (E v)
          · rw [norm_smul]
            have hm : ‖Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) * A *
                Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0)‖ ≤ ‖A‖ := by
              calc _ ≤ ‖Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) * A‖ *
                      ‖Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0)‖ :=
                    Matrix.l2_opNorm_mul _ _
                _ ≤ (‖Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0)‖ * ‖A‖) * 1 :=
                    mul_le_mul (Matrix.l2_opNorm_mul _ _) (hdiag_le v) (norm_nonneg _) (by positivity)
                _ ≤ (1 * ‖A‖) * 1 := by gcongr; exact hdiag_le u
                _ = ‖A‖ := by ring
            exact mul_le_mul (hc u v hu hv) hm (norm_nonneg _) hB
          · have hdz : (Matrix.diagonal (fun p : Σ a, E a => if p.1 = v then (1 : ℂ) else 0) :
                Matrix (Σ a, E a) (Σ a, E a) ℂ) = 0 := by
              ext p q; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
              split_ifs with h1 h2
              · exfalso; exact hv ⟨h2 ▸ p.2⟩
              · rfl
              · rfl
            rw [hdz, Matrix.mul_zero, smul_zero, norm_zero]
            exact mul_nonneg hB (norm_nonneg A)
        · have hdz : (Matrix.diagonal (fun p : Σ a, E a => if p.1 = u then (1 : ℂ) else 0) :
              Matrix (Σ a, E a) (Σ a, E a) ℂ) = 0 := by
            ext p q; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
            split_ifs with h1 h2
            · exfalso; exact hu ⟨h2 ▸ p.2⟩
            · rfl
            · rfl
          rw [hdz, Matrix.zero_mul, Matrix.zero_mul, smul_zero, norm_zero]
          exact mul_nonneg hB (norm_nonneg A)
    _ = (Fintype.card C : ℝ) ^ 2 * B * ‖A‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]; ring

/-- Good/bad event Bochner integral splitting on a probability space without set measurability. -/
private theorem norm_integral_le_good_bad_u {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → F} (hf : Integrable f μ) (G : Set Ω) {B_good B_bad : ℝ}
    (hBg_nn : 0 ≤ B_good)
    (hgood : ∀ w ∈ G, ‖f w‖ ≤ B_good) (hbad : ∀ w, ‖f w‖ ≤ B_bad) :
    ‖∫ w, f w ∂μ‖ ≤ B_good + B_bad * (μ Gᶜ).toReal := by
  let Gm : Set Ω := toMeasurable μ Gᶜ
  have hGm_meas : MeasurableSet Gm := measurableSet_toMeasurable μ Gᶜ
  have hsub : Gᶜ ⊆ Gm := subset_toMeasurable μ Gᶜ
  have hmeas_eq : μ Gm = μ Gᶜ := measure_toMeasurable Gᶜ
  have hdom : ∀ w, ‖f w‖ ≤ B_good + Gm.indicator (fun _ => B_bad) w := fun w => by
    by_cases hw : w ∈ Gm
    · rw [Set.indicator_of_mem hw]; exact (hbad w).trans (le_add_of_nonneg_left hBg_nn)
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hwG : w ∈ G := by by_contra hnot; exact hw (hsub hnot)
      exact hgood w hwG
  have hint_dom : Integrable (fun w => B_good + Gm.indicator (fun _ => B_bad) w) μ :=
    (integrable_const B_good).add ((integrable_const B_bad).indicator hGm_meas)
  calc ‖∫ w, f w ∂μ‖
      ≤ ∫ w, ‖f w‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ w, (B_good + Gm.indicator (fun _ => B_bad) w) ∂μ := integral_mono hf.norm hint_dom hdom
    _ = B_good + B_bad * (μ Gm).toReal := by
        rw [integral_add (integrable_const B_good) ((integrable_const B_bad).indicator hGm_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hGm_meas,
          setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ = B_good + B_bad * (μ Gᶜ).toReal := by rw [hmeas_eq]

/-- 4-linear difference bound for `cellFourCycleObs4`. -/
theorem norm_cellFourCycleObs4_sub_le {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Matrix (Fin D) (Fin D) ℂ) :
    let C4 := (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ (4 * s + 8)
    ‖cellFourCycleObs4 hl hJ₀ hJ perm s h A₁ A₂ A₃ A₄ -
      cellFourCycleObs4 hl hJ₀ hJ perm s h B₁ B₂ B₃ B₄‖ ≤
      C4 * (‖A₁ - B₁‖ * ‖A₂‖ * ‖A₃‖ * ‖A₄‖ +
            ‖B₁‖ * ‖A₂ - B₂‖ * ‖A₃‖ * ‖A₄‖ +
            ‖B₁‖ * ‖B₂‖ * ‖A₃ - B₃‖ * ‖A₄‖ +
            ‖B₁‖ * ‖B₂‖ * ‖B₃‖ * ‖A₄ - B₄‖) := by
  intro C4
  let F4 := cellFourCycleObs4 hl hJ₀ hJ perm s h
  have hsub : ∀ X Y Z W₁ W₂ : Matrix (Fin D) (Fin D) ℂ,
      (F4 (W₁ - W₂) X Y Z = F4 W₁ X Y Z - F4 W₂ X Y Z) ∧
      (F4 X (W₁ - W₂) Y Z = F4 X W₁ Y Z - F4 X W₂ Y Z) ∧
      (F4 X Y (W₁ - W₂) Z = F4 X Y W₁ Z - F4 X Y W₂ Z) ∧
      (F4 X Y Z (W₁ - W₂) = F4 X Y Z W₁ - F4 X Y Z W₂) := fun X Y Z W₁ W₂ => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      ext1; ext1; change hermCyclicProj h _ = hermCyclicProj h _ - hermCyclicProj h _
      rw [← map_sub]; congr 1; funext m
      simp only [cellFourCycleCoord4, Pi.sub_apply, Matrix.sub_apply]
      rw [← mul_sub]; congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring)
  have htelesc : F4 A₁ A₂ A₃ A₄ - F4 B₁ B₂ B₃ B₄ =
      F4 (A₁ - B₁) A₂ A₃ A₄ + F4 B₁ (A₂ - B₂) A₃ A₄ +
      F4 B₁ B₂ (A₃ - B₃) A₄ + F4 B₁ B₂ B₃ (A₄ - B₄) := by
    rw [(hsub A₂ A₃ A₄ A₁ B₁).1, (hsub B₁ A₃ A₄ A₂ B₂).2.1,
      (hsub B₁ B₂ A₄ A₃ B₃).2.2.1, (hsub B₁ B₂ B₃ A₄ B₄).2.2.2]
    abel
  rw [htelesc]
  have h1 := norm_cellFourCycleObs4_le hl hD hJ₀ hJ perm s h (A₁ - B₁) A₂ A₃ A₄
  have h2 := norm_cellFourCycleObs4_le hl hD hJ₀ hJ perm s h B₁ (A₂ - B₂) A₃ A₄
  have h3 := norm_cellFourCycleObs4_le hl hD hJ₀ hJ perm s h B₁ B₂ (A₃ - B₃) A₄
  have h4 := norm_cellFourCycleObs4_le hl hD hJ₀ hJ perm s h B₁ B₂ B₃ (A₄ - B₄)
  have htri : ‖F4 (A₁ - B₁) A₂ A₃ A₄ + F4 B₁ (A₂ - B₂) A₃ A₄ +
      F4 B₁ B₂ (A₃ - B₃) A₄ + F4 B₁ B₂ B₃ (A₄ - B₄)‖ ≤
      ‖F4 (A₁ - B₁) A₂ A₃ A₄‖ + ‖F4 B₁ (A₂ - B₂) A₃ A₄‖ +
      ‖F4 B₁ B₂ (A₃ - B₃) A₄‖ + ‖F4 B₁ B₂ B₃ (A₄ - B₄)‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine htri.trans ?_
  dsimp only [F4, C4] at h1 h2 h3 h4 ⊢
  linarith

end ElemTools

/-! ### Section 2: `D^{o(1)}` Second-Derivative Lipschitz Ceilings for `physMeanMap` and `modelFourCycleFlat` -/

section Deriv2Lipschitz

/-- Explicit constant for the `K²`-scaled `C²` Lipschitz bound on `chartBlocksMat`, `Deriv1`, `Deriv2`. -/
def chartBlocksLipConst (M₀ A_star G_star Z_star : ℝ) : ℝ :=
  let r := chartFixedRadius A_star G_star
  let K_C := G_star + A_star ^ 2
  let L_g := 4 * K_C * r
  let L_g1 := 3 * L_g * K_C * r + K_C
  let L_g2 := 15 * L_g * K_C ^ 2 * r ^ 2 + 6 * K_C ^ 2 * r + 3 * L_g * K_C
  let M_g1 := K_C * r
  let M_g2 := 3 * K_C ^ 2 * r ^ 2 + K_C
  let L_α := L_g * (1 + A_star * r) + A_star
  let L_α1 := L_g1 * (1 + A_star * r) + M_g1 * A_star + L_g * A_star
  let L_α2 := L_g2 * (1 + A_star * r) + M_g2 * A_star + 2 * L_g1 * A_star
  (L_α * M₀ + L_g * Z_star * r + Z_star) +
  (L_α1 * M₀ + L_g1 * Z_star * r + (M_g1 + L_g) * Z_star) +
  (L_α2 * M₀ + L_g2 * Z_star * r + (M_g2 + 2 * L_g1) * Z_star)

theorem chartBlocksLipConst_nonneg {M₀ A_star G_star Z_star : ℝ}
    (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hZ : 0 ≤ Z_star) :
    0 ≤ chartBlocksLipConst M₀ A_star G_star Z_star := by
  have hr := (chartFixedRadius_pos A_star G_star).le
  unfold chartBlocksLipConst; dsimp only; positivity

set_option maxHeartbeats 3000000 in
/-- Pointwise `K²`-scaled Lipschitz bounds for `chartBlocksMat`, `chartBlocksDeriv1`, and
`chartBlocksDeriv2` on `‖ξ‖ ≤ chartFixedRadius A_star G_star`. -/
theorem chartBlocks_c2_lipschitz {C : Type*} [Fintype C] [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) {s h : ℕ} {M₀ A_star G_star Z_star : ℝ}
    (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hZ : 0 ≤ Z_star)
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D (M₀ ^ 2)) (hQnorm : ‖Q‖ ≤ M₀)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (hZ_norm : ∀ ξ, ‖Z ξ‖ ≤ Z_star * ‖ξ‖)
    (hA_norm : ∀ ξ, ‖schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v ξ)‖ ≤ A_star * ‖ξ‖)
    (hG_norm : ∀ ξ, ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v ξ ξ : ℂ))‖ ≤ G_star * ‖ξ‖ ^ 2)
    {ξ₁ ξ₂ : HsHead s h}
    (h1 : ‖ξ₁‖ ≤ chartFixedRadius A_star G_star)
    (h2 : ‖ξ₂‖ ≤ chartFixedRadius A_star G_star) :
    let K : ℝ := (Fintype.card C : ℝ)
    let L_blk := chartBlocksLipConst M₀ A_star G_star Z_star
    ‖chartBlocksMat E D Q Z ξ₁ - chartBlocksMat E D Q Z ξ₂‖ ≤
      L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ ∧
    (∀ η, ‖chartBlocksDeriv1 E D Q Z ξ₁ η - chartBlocksDeriv1 E D Q Z ξ₂ η‖ ≤
      L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η‖) ∧
    (∀ η₁ η₂, ‖chartBlocksDeriv2 E D Q Z ξ₁ η₁ η₂ - chartBlocksDeriv2 E D Q Z ξ₂ η₁ η₂‖ ≤
      L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) := by
  let r : ℝ := chartFixedRadius A_star G_star
  have hr_pos : 0 < r := chartFixedRadius_pos A_star G_star
  let K_C : ℝ := G_star + A_star ^ 2
  have hKC_nn : 0 ≤ K_C := by positivity
  -- Entrywise bounds on `A` and `C` (valid on every nonempty pair `(u, v)`)
  have hA_pt : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ x, ‖chartALin E D Q Z u v x‖ ≤ A_star * ‖x‖ :=
    fun u v hu hv x =>
      (norm_entry_le_schurMulCLM (E := E) (fun a b => chartALin E D Q Z a b x) hu hv).trans (hA_norm x)
  let Γlin : HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] (C → C → ℝ) :=
    { toFun := fun x =>
        { toFun := fun y u v => chartGBilin E D Z u v x y
          map_add' := fun y₁ y₂ => by funext u v; simp
          map_smul' := fun c y => by funext u v; simp }
      map_add' := fun x₁ x₂ => by ext y u v; simp
      map_smul' := fun c x => by ext y u v; simp }
  have hG_bilin : ∀ x y, ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v x y : ℂ))‖ ≤
      G_star * ‖x‖ * ‖y‖ := fun x y =>
    schurMulCLM_symmBilin_le E hG Γlin (fun a b u v => chartGBilin_symm E D Z u v a b) hG_norm x y
  have hC_pt : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ x y,
      |chartCBilin E D Q Z u v x y| ≤ K_C * ‖x‖ * ‖y‖ := fun u v hu hv x y => by
    have hGpt : |chartGBilin E D Z u v x y| ≤ G_star * ‖x‖ * ‖y‖ := by
      have h1 := (norm_entry_le_schurMulCLM (E := E) (fun a b => (chartGBilin E D Z a b x y : ℂ)) hu hv).trans
        (hG_bilin x y)
      simpa only [Complex.norm_real, Real.norm_eq_abs] using h1
    have hApt : |(star (chartALin E D Q Z u v x) * chartALin E D Q Z u v y).re| ≤ A_star ^ 2 * ‖x‖ * ‖y‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hA_pt u v hu hv x) (hA_pt u v hu hv y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    change |chartGBilin E D Z u v x y - (star (chartALin E D Q Z u v x) * chartALin E D Q Z u v y).re| ≤ _
    exact (abs_sub _ _).trans ((add_le_add hGpt hApt).trans_eq (by dsimp only [K_C]; ring))
  -- Nonnegativity & ≤ 1 of `g = chartInvSqrt`
  have hg_bounds : ∀ u v x, 0 ≤ chartInvSqrt E D Q Z u v x ∧ chartInvSqrt E D Q Z u v x ≤ 1 := fun u v x => by
    have hnn := chartCBilin_diag_nonneg E D hQ Z u v x
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + chartCBilin E D Q Z u v x x) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ h1⟩
  obtain ⟨L_g, hLg_def⟩ : ∃ x : ℝ, x = 4 * K_C * r := ⟨_, rfl⟩
  have hLg_nn : 0 ≤ L_g := by rw [hLg_def]; positivity
  -- Entrywise Lipschitz of `g`, `g^3`, `g^5` on nonempty pairs `(u, v)`
  have hg_lip : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ {ξ₁ ξ₂ : HsHead s h}, ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
      |chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂| ≤ L_g * ‖ξ₁ - ξ₂‖ := fun u v hu hv {ξ₁ ξ₂} h1 h2 => by
    have hnn1 := chartCBilin_diag_nonneg E D hQ Z u v ξ₁
    have hnn2 := chartCBilin_diag_nonneg E D hQ Z u v ξ₂
    have hinv := invSqrt_one_add_sub_le (x := chartCBilin E D Q Z u v ξ₁ ξ₁) (y := chartCBilin E D Q Z u v ξ₂ ξ₂)
      (by linarith) (by linarith)
    have hCdiff : |chartCBilin E D Q Z u v ξ₁ ξ₁ - chartCBilin E D Q Z u v ξ₂ ξ₂| ≤ 2 * K_C * r * ‖ξ₁ - ξ₂‖ := by
      have hsp : chartCBilin E D Q Z u v ξ₁ ξ₁ - chartCBilin E D Q Z u v ξ₂ ξ₂ =
          chartCBilin E D Q Z u v (ξ₁ - ξ₂) ξ₁ + chartCBilin E D Q Z u v ξ₂ (ξ₁ - ξ₂) := by
        rw [map_sub, LinearMap.sub_apply, map_sub, chartCBilin_symm E D Q Z u v ξ₂ ξ₁]; ring
      rw [hsp]
      have hb1 := hC_pt u v hu hv (ξ₁ - ξ₂) ξ₁
      have hb2 := hC_pt u v hu hv ξ₂ (ξ₁ - ξ₂)
      calc |chartCBilin E D Q Z u v (ξ₁ - ξ₂) ξ₁ + chartCBilin E D Q Z u v ξ₂ (ξ₁ - ξ₂)|
          ≤ |chartCBilin E D Q Z u v (ξ₁ - ξ₂) ξ₁| + |chartCBilin E D Q Z u v ξ₂ (ξ₁ - ξ₂)| := abs_add_le _ _
        _ ≤ K_C * ‖ξ₁ - ξ₂‖ * ‖ξ₁‖ + K_C * ‖ξ₂‖ * ‖ξ₁ - ξ₂‖ := add_le_add hb1 hb2
        _ ≤ K_C * ‖ξ₁ - ξ₂‖ * r + K_C * r * ‖ξ₁ - ξ₂‖ := by gcongr
        _ = 2 * K_C * r * ‖ξ₁ - ξ₂‖ := by ring
    exact hinv.trans (by rw [hLg_def]; linarith)
  have hg3_lip : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ {ξ₁ ξ₂ : HsHead s h}, ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
      |(chartInvSqrt E D Q Z u v ξ₁) ^ 3 - (chartInvSqrt E D Q Z u v ξ₂) ^ 3| ≤ 3 * L_g * ‖ξ₁ - ξ₂‖ :=
    fun u v hu hv {ξ₁ ξ₂} h1 h2 => by
      obtain ⟨g1_0, g1_1⟩ := hg_bounds u v ξ₁
      obtain ⟨g2_0, g2_1⟩ := hg_bounds u v ξ₂
      have hfac : (chartInvSqrt E D Q Z u v ξ₁) ^ 3 - (chartInvSqrt E D Q Z u v ξ₂) ^ 3 =
          (chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂) *
          (chartInvSqrt E D Q Z u v ξ₁ ^ 2 + chartInvSqrt E D Q Z u v ξ₁ * chartInvSqrt E D Q Z u v ξ₂ +
            chartInvSqrt E D Q Z u v ξ₂ ^ 2) := by ring
      rw [hfac, abs_mul]
      have hq : |chartInvSqrt E D Q Z u v ξ₁ ^ 2 + chartInvSqrt E D Q Z u v ξ₁ * chartInvSqrt E D Q Z u v ξ₂ +
          chartInvSqrt E D Q Z u v ξ₂ ^ 2| ≤ 3 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith only [g1_0, g1_1, g2_0, g2_1]
      exact (mul_le_mul (hg_lip u v hu hv h1 h2) hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hg5_lip : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ {ξ₁ ξ₂ : HsHead s h}, ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
      |(chartInvSqrt E D Q Z u v ξ₁) ^ 5 - (chartInvSqrt E D Q Z u v ξ₂) ^ 5| ≤ 5 * L_g * ‖ξ₁ - ξ₂‖ :=
    fun u v hu hv {ξ₁ ξ₂} h1 h2 => by
      obtain ⟨g1_0, g1_1⟩ := hg_bounds u v ξ₁
      obtain ⟨g2_0, g2_1⟩ := hg_bounds u v ξ₂
      have hfac : (chartInvSqrt E D Q Z u v ξ₁) ^ 5 - (chartInvSqrt E D Q Z u v ξ₂) ^ 5 =
          (chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂) *
          (chartInvSqrt E D Q Z u v ξ₁ ^ 4 + chartInvSqrt E D Q Z u v ξ₁ ^ 3 * chartInvSqrt E D Q Z u v ξ₂ +
            chartInvSqrt E D Q Z u v ξ₁ ^ 2 * chartInvSqrt E D Q Z u v ξ₂ ^ 2 +
            chartInvSqrt E D Q Z u v ξ₁ * chartInvSqrt E D Q Z u v ξ₂ ^ 3 +
            chartInvSqrt E D Q Z u v ξ₂ ^ 4) := by ring
      rw [hfac, abs_mul]
      have hq : |chartInvSqrt E D Q Z u v ξ₁ ^ 4 + chartInvSqrt E D Q Z u v ξ₁ ^ 3 * chartInvSqrt E D Q Z u v ξ₂ +
          chartInvSqrt E D Q Z u v ξ₁ ^ 2 * chartInvSqrt E D Q Z u v ξ₂ ^ 2 +
          chartInvSqrt E D Q Z u v ξ₁ * chartInvSqrt E D Q Z u v ξ₂ ^ 3 +
          chartInvSqrt E D Q Z u v ξ₂ ^ 4| ≤ 5 := by
        rw [abs_of_nonneg (by positivity)]
        have h12 : chartInvSqrt E D Q Z u v ξ₁ ^ 2 ≤ 1 := pow_le_one₀ g1_0 g1_1
        have h22 : chartInvSqrt E D Q Z u v ξ₂ ^ 2 ≤ 1 := pow_le_one₀ g2_0 g2_1
        have h13 : chartInvSqrt E D Q Z u v ξ₁ ^ 3 ≤ 1 := pow_le_one₀ g1_0 g1_1
        have h23 : chartInvSqrt E D Q Z u v ξ₂ ^ 3 ≤ 1 := pow_le_one₀ g2_0 g2_1
        have h14 : chartInvSqrt E D Q Z u v ξ₁ ^ 4 ≤ 1 := pow_le_one₀ g1_0 g1_1
        have h24 : chartInvSqrt E D Q Z u v ξ₂ ^ 4 ≤ 1 := pow_le_one₀ g2_0 g2_1
        have h31 : chartInvSqrt E D Q Z u v ξ₁ ^ 3 * chartInvSqrt E D Q Z u v ξ₂ ≤ 1 := mul_le_one₀ h13 g2_0 g2_1
        have h22' : chartInvSqrt E D Q Z u v ξ₁ ^ 2 * chartInvSqrt E D Q Z u v ξ₂ ^ 2 ≤ 1 := mul_le_one₀ h12 (sq_nonneg _) h22
        have h13' : chartInvSqrt E D Q Z u v ξ₁ * chartInvSqrt E D Q Z u v ξ₂ ^ 3 ≤ 1 := mul_le_one₀ g1_1 (pow_nonneg g2_0 3) h23
        linarith only [h14, h31, h22', h13', h24]
      exact (mul_le_mul (hg_lip u v hu hv h1 h2) hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- Concrete Lipschitz constants for `g'`, `g''`, `α`, `β`, `α'`, `β'`, `α''`, `β''` (opaque so `positivity`/`ring` never unfold!)
  obtain ⟨L_g1, hLg1_def⟩ : ∃ x : ℝ, x = 3 * L_g * K_C * r + K_C := ⟨_, rfl⟩
  obtain ⟨L_g2, hLg2_def⟩ : ∃ x : ℝ, x = 15 * L_g * K_C ^ 2 * r ^ 2 + 6 * K_C ^ 2 * r + 3 * L_g * K_C := ⟨_, rfl⟩
  obtain ⟨M_g1, hMg1_def⟩ : ∃ x : ℝ, x = K_C * r := ⟨_, rfl⟩
  obtain ⟨M_g2, hMg2_def⟩ : ∃ x : ℝ, x = 3 * K_C ^ 2 * r ^ 2 + K_C := ⟨_, rfl⟩
  obtain ⟨L_α, hLα_def⟩ : ∃ x : ℝ, x = L_g * (1 + A_star * r) + A_star := ⟨_, rfl⟩
  obtain ⟨L_α1, hLα1_def⟩ : ∃ x : ℝ, x = L_g1 * (1 + A_star * r) + M_g1 * A_star + L_g * A_star := ⟨_, rfl⟩
  obtain ⟨L_α2, hLα2_def⟩ : ∃ x : ℝ, x = L_g2 * (1 + A_star * r) + M_g2 * A_star + 2 * L_g1 * A_star := ⟨_, rfl⟩
  obtain ⟨L_0, hL0_def⟩ : ∃ x : ℝ, x = L_α * M₀ + L_g * Z_star * r + Z_star := ⟨_, rfl⟩
  obtain ⟨L_1, hL1_def⟩ : ∃ x : ℝ, x = L_α1 * M₀ + L_g1 * Z_star * r + (M_g1 + L_g) * Z_star := ⟨_, rfl⟩
  obtain ⟨L_2, hL2_def⟩ : ∃ x : ℝ, x = L_α2 * M₀ + L_g2 * Z_star * r + (M_g2 + 2 * L_g1) * Z_star := ⟨_, rfl⟩
  let L_blk : ℝ := chartBlocksLipConst M₀ A_star G_star Z_star
  have hLblk_eq : L_blk = L_0 + L_1 + L_2 := by
    rw [hL0_def, hL1_def, hL2_def, hLα_def, hLα1_def, hLα2_def, hLg1_def, hLg2_def, hMg1_def, hMg2_def, hLg_def]
    rfl
  have hLg1_nn : 0 ≤ L_g1 := by rw [hLg1_def]; positivity
  have hMg1_nn : 0 ≤ M_g1 := by rw [hMg1_def]; positivity
  have hMg2_nn : 0 ≤ M_g2 := by rw [hMg2_def]; positivity
  have hLg2_nn : 0 ≤ L_g2 := by rw [hLg2_def]; positivity
  have h1Ar_nn : 0 ≤ 1 + A_star * r := by linarith only [mul_nonneg hA hr_pos.le]
  have hLα_nn : 0 ≤ L_α := by rw [hLα_def]; positivity
  have hLα1_nn : 0 ≤ L_α1 := by rw [hLα1_def]; positivity
  have hLα2_nn : 0 ≤ L_α2 := by rw [hLα2_def]; positivity
  have hL0_nn : 0 ≤ L_0 := by rw [hL0_def]; positivity
  have hL1_nn : 0 ≤ L_1 := by rw [hL1_def]; positivity
  have hL2_nn : 0 ≤ L_2 := by rw [hL2_def]; positivity
  have hL_nn : 0 ≤ L_0 ∧ 0 ≤ L_1 ∧ 0 ≤ L_2 ∧ 0 ≤ L_α ∧ 0 ≤ L_α1 ∧ 0 ≤ L_α2 ∧
      0 ≤ L_g1 ∧ 0 ≤ L_g2 ∧ 0 ≤ M_g1 ∧ 0 ≤ M_g2 :=
    ⟨hL0_nn, hL1_nn, hL2_nn, hLα_nn, hLα1_nn, hLα2_nn, hLg1_nn, hLg2_nn, hMg1_nn, hMg2_nn⟩
  -- Helper: `g'`, `g''` magnitude and Lipschitz bounds
  have hg1_bd : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ {x : HsHead s h}, ‖x‖ ≤ r → ∀ η,
      |chartInvSqrtDeriv1 E D Q Z u v x η| ≤ M_g1 * ‖η‖ := fun u v hu hv {x} hx η => by
    change |(-(chartInvSqrt E D Q Z u v x) ^ 3) * chartCBilin E D Q Z u v x η| ≤ _
    rw [abs_mul, abs_neg, abs_pow]
    obtain ⟨g0, g1⟩ := hg_bounds u v x
    have hg3 : |chartInvSqrt E D Q Z u v x| ^ 3 ≤ 1 := by
      rw [abs_of_nonneg g0]; exact pow_le_one₀ g0 g1
    have hC := (hC_pt u v hu hv x η).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hKC_nn) (norm_nonneg η))
    exact (mul_le_mul hg3 hC (abs_nonneg _) zero_le_one).trans_eq (by rw [hMg1_def]; ring)
  have hg1_lip : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ η,
      |chartInvSqrtDeriv1 E D Q Z u v ξ₁ η - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η| ≤
        L_g1 * ‖ξ₁ - ξ₂‖ * ‖η‖ := fun u v hu hv η => by
    change |-(chartInvSqrt E D Q Z u v ξ₁) ^ 3 * chartCBilin E D Q Z u v ξ₁ η -
        (-(chartInvSqrt E D Q Z u v ξ₂) ^ 3 * chartCBilin E D Q Z u v ξ₂ η)| ≤ _
    have hsp : -(chartInvSqrt E D Q Z u v ξ₁) ^ 3 * chartCBilin E D Q Z u v ξ₁ η -
        (-(chartInvSqrt E D Q Z u v ξ₂) ^ 3 * chartCBilin E D Q Z u v ξ₂ η) =
        -((chartInvSqrt E D Q Z u v ξ₁) ^ 3 - (chartInvSqrt E D Q Z u v ξ₂) ^ 3) *
          chartCBilin E D Q Z u v ξ₁ η -
        (chartInvSqrt E D Q Z u v ξ₂) ^ 3 * chartCBilin E D Q Z u v (ξ₁ - ξ₂) η := by
      rw [map_sub, LinearMap.sub_apply]; ring
    rw [hsp]
    obtain ⟨g2_0, g2_1⟩ := hg_bounds u v ξ₂
    have hg23 : |(chartInvSqrt E D Q Z u v ξ₂) ^ 3| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg g2_0 3)]; exact pow_le_one₀ g2_0 g2_1
    have ht1 : |-((chartInvSqrt E D Q Z u v ξ₁) ^ 3 - (chartInvSqrt E D Q Z u v ξ₂) ^ 3) *
        chartCBilin E D Q Z u v ξ₁ η| ≤ 3 * L_g * K_C * r * ‖ξ₁ - ξ₂‖ * ‖η‖ := by
      rw [abs_mul, abs_neg]
      have hC := (hC_pt u v hu hv ξ₁ η).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 hKC_nn) (norm_nonneg η))
      exact (mul_le_mul (hg3_lip u v hu hv h1 h2) hC (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(chartInvSqrt E D Q Z u v ξ₂) ^ 3 * chartCBilin E D Q Z u v (ξ₁ - ξ₂) η| ≤
        K_C * ‖ξ₁ - ξ₂‖ * ‖η‖ := by
      rw [abs_mul]
      exact (mul_le_mul hg23 (hC_pt u v hu hv (ξ₁ - ξ₂) η) (abs_nonneg _) zero_le_one).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [hLg1_def]; ring))
  have hg2_bd : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ {x : HsHead s h}, ‖x‖ ≤ r → ∀ η₁ η₂,
      |chartInvSqrtDeriv2 E D Q Z u v x η₁ η₂| ≤ M_g2 * ‖η₁‖ * ‖η₂‖ := fun u v hu hv {x} hx η₁ η₂ => by
    change |3 * (chartInvSqrt E D Q Z u v x) ^ 5 * chartCBilin E D Q Z u v x η₁ * chartCBilin E D Q Z u v x η₂ -
        (chartInvSqrt E D Q Z u v x) ^ 3 * chartCBilin E D Q Z u v η₁ η₂| ≤ _
    obtain ⟨g0, g1⟩ := hg_bounds u v x
    have hg5 : |(chartInvSqrt E D Q Z u v x) ^ 5| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg g0 5)]; exact pow_le_one₀ g0 g1
    have hg3 : |(chartInvSqrt E D Q Z u v x) ^ 3| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg g0 3)]; exact pow_le_one₀ g0 g1
    have hC1 := (hC_pt u v hu hv x η₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hKC_nn) (norm_nonneg η₁))
    have hC2 := (hC_pt u v hu hv x η₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hKC_nn) (norm_nonneg η₂))
    have ht1 : |3 * (chartInvSqrt E D Q Z u v x) ^ 5 * chartCBilin E D Q Z u v x η₁ * chartCBilin E D Q Z u v x η₂| ≤
        3 * K_C ^ 2 * r ^ 2 * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h12 : |chartCBilin E D Q Z u v x η₁| * |chartCBilin E D Q Z u v x η₂| ≤
          (K_C * r * ‖η₁‖) * (K_C * r * ‖η₂‖) := mul_le_mul hC1 hC2 (abs_nonneg _) (by positivity)
      have h3g : 3 * |(chartInvSqrt E D Q Z u v x) ^ 5| ≤ 3 := by linarith
      exact (mul_le_mul (mul_le_mul h3g hC1 (abs_nonneg _) (by norm_num)) hC2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(chartInvSqrt E D Q Z u v x) ^ 3 * chartCBilin E D Q Z u v η₁ η₂| ≤
        K_C * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul]
      exact (mul_le_mul hg3 (hC_pt u v hu hv η₁ η₂) (abs_nonneg _) zero_le_one).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [hMg2_def]; ring))
  have hg2_lip : ∀ u v, Nonempty (E u) → Nonempty (E v) → ∀ η₁ η₂,
      |chartInvSqrtDeriv2 E D Q Z u v ξ₁ η₁ η₂ - chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂| ≤
        L_g2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := fun u v hu hv η₁ η₂ => by
    let g1 := chartInvSqrt E D Q Z u v ξ₁
    let g2 := chartInvSqrt E D Q Z u v ξ₂
    let C := chartCBilin E D Q Z u v
    change |3 * g1 ^ 5 * C ξ₁ η₁ * C ξ₁ η₂ - g1 ^ 3 * C η₁ η₂ -
        (3 * g2 ^ 5 * C ξ₂ η₁ * C ξ₂ η₂ - g2 ^ 3 * C η₁ η₂)| ≤ _
    have hsp : 3 * g1 ^ 5 * C ξ₁ η₁ * C ξ₁ η₂ - g1 ^ 3 * C η₁ η₂ -
        (3 * g2 ^ 5 * C ξ₂ η₁ * C ξ₂ η₂ - g2 ^ 3 * C η₁ η₂) =
        3 * (g1 ^ 5 - g2 ^ 5) * C ξ₁ η₁ * C ξ₁ η₂ +
        3 * g2 ^ 5 * C (ξ₁ - ξ₂) η₁ * C ξ₁ η₂ +
        3 * g2 ^ 5 * C ξ₂ η₁ * C (ξ₁ - ξ₂) η₂ -
        (g1 ^ 3 - g2 ^ 3) * C η₁ η₂ := by
      have h1' : C (ξ₁ - ξ₂) η₁ = C ξ₁ η₁ - C ξ₂ η₁ := by rw [map_sub, LinearMap.sub_apply]
      have h2' : C (ξ₁ - ξ₂) η₂ = C ξ₁ η₂ - C ξ₂ η₂ := by rw [map_sub, LinearMap.sub_apply]
      rw [h1', h2']; ring
    rw [hsp]
    obtain ⟨g2_0, g2_1⟩ := hg_bounds u v ξ₂
    have hg25 : |g2 ^ 5| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg g2_0 5)]; exact pow_le_one₀ g2_0 g2_1
    have hC11 := (hC_pt u v hu hv ξ₁ η₁).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hKC_nn) (norm_nonneg η₁))
    have hC12 := (hC_pt u v hu hv ξ₁ η₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hKC_nn) (norm_nonneg η₂))
    have hC21 := (hC_pt u v hu hv ξ₂ η₁).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hKC_nn) (norm_nonneg η₁))
    have ht1 : |3 * (g1 ^ 5 - g2 ^ 5) * C ξ₁ η₁ * C ξ₁ η₂| ≤ 15 * L_g * K_C ^ 2 * r ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hg5' := hg5_lip u v hu hv h1 h2
      have h3g : 3 * |g1 ^ 5 - g2 ^ 5| ≤ 15 * L_g * ‖ξ₁ - ξ₂‖ := by linarith
      exact (mul_le_mul (mul_le_mul h3g hC11 (abs_nonneg _) (by positivity)) hC12 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |3 * g2 ^ 5 * C (ξ₁ - ξ₂) η₁ * C ξ₁ η₂| ≤ 3 * K_C ^ 2 * r * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h3g : 3 * |g2 ^ 5| ≤ 3 := by linarith
      exact (mul_le_mul (mul_le_mul h3g (hC_pt u v hu hv (ξ₁ - ξ₂) η₁) (abs_nonneg _) (by norm_num)) hC12 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : |3 * g2 ^ 5 * C ξ₂ η₁ * C (ξ₁ - ξ₂) η₂| ≤ 3 * K_C ^ 2 * r * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h3g : 3 * |g2 ^ 5| ≤ 3 := by linarith
      exact (mul_le_mul (mul_le_mul h3g hC21 (abs_nonneg _) (by norm_num)) (hC_pt u v hu hv (ξ₁ - ξ₂) η₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht4 : |(g1 ^ 3 - g2 ^ 3) * C η₁ η₂| ≤ 3 * L_g * K_C * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hg3_lip u v hu hv h1 h2) (hC_pt u v hu hv η₁ η₂) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    exact (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by rw [hLg2_def]; ring)
  -- Helper: Schur difference `schurMul c₁ A - schurMul c₂ A = schurMul (c₁ - c₂) A`
  have hschur_sub : ∀ (c₁ c₂ : C → C → ℂ) (A : Matrix (Σ u, E u) (Σ u, E u) ℂ),
      schurMul c₁ A - schurMul c₂ A = schurMulCLM (E := E) (fun u v => c₁ u v - c₂ u v) A := fun c₁ c₂ A => by
    ext p q; simp [schurMulCLM_apply, schurMul, sub_mul]
  have hschur_lin : ∀ (c : C → C → ℂ) (A₁ A₂ : Matrix (Σ u, E u) (Σ u, E u) ℂ),
      schurMul c A₁ - schurMul c A₂ = schurMulCLM (E := E) c (A₁ - A₂) := fun c A₁ A₂ => by
    ext p q; simp [schurMulCLM_apply, schurMul, mul_sub]
  have hZ_sub : ‖Z ξ₁ - Z ξ₂‖ ≤ Z_star * ‖ξ₁ - ξ₂‖ := by rw [← map_sub]; exact hZ_norm (ξ₁ - ξ₂)
  have hZ1_bd : ‖Z ξ₁‖ ≤ Z_star * r := (hZ_norm ξ₁).trans (mul_le_mul_of_nonneg_left h1 hZ)
  refine ⟨?_, fun η => ?_, fun η₁ η₂ => ?_⟩
  · -- 1. `chartBlocksMat ξ₁ - chartBlocksMat ξ₂`
    have hsp : chartBlocksMat E D Q Z ξ₁ - chartBlocksMat E D Q Z ξ₂ =
        schurMulCLM (E := E) (fun u v => chartAlpha E D Q (Z ξ₁) u v - chartAlpha E D Q (Z ξ₂) u v) Q +
        schurMulCLM (E := E) (fun u v => chartBeta E D Q (Z ξ₁) u v - chartBeta E D Q (Z ξ₂) u v) (Z ξ₁) +
        schurMulCLM (E := E) (fun u v => chartBeta E D Q (Z ξ₂) u v) (Z ξ₁ - Z ξ₂) := by
      ext p q
      simp only [chartBlocksMat, Matrix.sub_apply, Matrix.add_apply, schurMulCLM_apply, schurMul,
        Matrix.of_apply, chartBlocks_apply_decomp]
      ring
    rw [hsp]
    have hα_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartAlpha E D Q (Z ξ₁) u v - chartAlpha E D Q (Z ξ₂) u v‖ ≤ L_α * ‖ξ₁ - ξ₂‖ := fun u v hu hv => by
      unfold chartAlpha; split_ifs with hc
      · rw [← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₁, ← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₂]
        have hrew : ((chartInvSqrt E D Q Z u v ξ₁ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
            ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₂) =
            ((chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
            ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂) := by
          rw [map_sub, Complex.ofReal_sub]; ring
        change ‖((chartInvSqrt E D Q Z u v ξ₁ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
            ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₂)‖ ≤ _
        rw [hrew]
        have h1A : ‖(1 : ℂ) - chartALin E D Q Z u v ξ₁‖ ≤ 1 + A_star * r := by
          calc _ ≤ ‖(1 : ℂ)‖ + ‖chartALin E D Q Z u v ξ₁‖ := norm_sub_le _ _
            _ ≤ 1 + A_star * ‖ξ₁‖ := by rw [norm_one]; linarith [hA_pt u v hu hv ξ₁]
            _ ≤ 1 + A_star * r := by gcongr
        obtain ⟨g2_0, g2_1⟩ := hg_bounds u v ξ₂
        have ht1 : ‖((chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) *
            (1 - chartALin E D Q Z u v ξ₁)‖ ≤ L_g * (1 + A_star * r) * ‖ξ₁ - ξ₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg_lip u v hu hv h1 h2) h1A (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have ht2 : ‖((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂)‖ ≤
            A_star * ‖ξ₁ - ξ₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g2_0]
          exact (mul_le_mul g2_1 (hA_pt u v hu hv (ξ₁ - ξ₂)) (norm_nonneg _) zero_le_one).trans_eq (by ring)
        exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [hLα_def]; ring))
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg hL_nn.2.2.2.1 (norm_nonneg _)
    have hβ_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBeta E D Q (Z ξ₁) u v - chartBeta E D Q (Z ξ₂) u v‖ ≤ L_g * ‖ξ₁ - ξ₂‖ := fun u v hu hv => by
      unfold chartBeta; split_ifs with hc
      · rw [← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₁, ← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₂]
        change ‖((chartInvSqrt E D Q Z u v ξ₁ : ℝ) : ℂ) - ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ)‖ ≤ _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hg_lip u v hu hv h1 h2
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg hLg_nn (norm_nonneg _)
    have hβ2_bd : ∀ u v, Nonempty (E u) → Nonempty (E v) → ‖chartBeta E D Q (Z ξ₂) u v‖ ≤ 1 := fun u v _ _ => by
      unfold chartBeta; split_ifs
      · rw [← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₂]
        change ‖((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (hg_bounds u v ξ₂).1]; exact (hg_bounds u v ξ₂).2
      · simp
    have hs1 := ((schurMulCLM (E := E) _).le_opNorm Q).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (mul_nonneg hL_nn.2.2.2.1 (norm_nonneg _)) hα_diff) hQnorm (norm_nonneg _) (by positivity))
    have hs2 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (mul_nonneg hLg_nn (norm_nonneg _)) hβ_diff) hZ1_bd (norm_nonneg _) (by positivity))
    have hs3 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁ - Z ξ₂)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ zero_le_one hβ2_bd) hZ_sub (norm_nonneg _) (by positivity))
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have hL0_le : L_0 ≤ L_blk := by rw [hLblk_eq]; linarith [hL_nn.2.1, hL_nn.2.2.1]
    have hK2 : 0 ≤ (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ := by positivity
    calc _ ≤ L_0 * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ :=
          (add_le_add (add_le_add hs1 hs2) hs3).trans_eq (by rw [hL0_def]; ring)
      _ ≤ L_blk * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ := by gcongr
  · -- 2. `chartBlocksDeriv1 ξ₁ η - chartBlocksDeriv1 ξ₂ η`
    have hsp : chartBlocksDeriv1 E D Q Z ξ₁ η - chartBlocksDeriv1 E D Q Z ξ₂ η =
        schurMulCLM (E := E) (fun u v => chartAlphaDeriv1 E D Q Z ξ₁ η u v - chartAlphaDeriv1 E D Q Z ξ₂ η u v) Q +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv1 E D Q Z ξ₁ η u v - chartBetaDeriv1 E D Q Z ξ₂ η u v) (Z ξ₁) +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv1 E D Q Z ξ₂ η u v) (Z ξ₁ - Z ξ₂) +
        schurMulCLM (E := E) (fun u v => chartBeta E D Q (Z ξ₁) u v - chartBeta E D Q (Z ξ₂) u v) (Z η) := by
      unfold chartBlocksDeriv1
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, schurMulCLM_apply, schurMul, Matrix.of_apply]; ring
    rw [hsp]
    have hα1_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartAlphaDeriv1 E D Q Z ξ₁ η u v - chartAlphaDeriv1 E D Q Z ξ₂ η u v‖ ≤ L_α1 * ‖ξ₁ - ξ₂‖ * ‖η‖ := fun u v hu hv => by
      unfold chartAlphaDeriv1; split_ifs with hc
      · have hrew : (((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
              ((chartInvSqrt E D Q Z u v ξ₁ : ℝ) : ℂ) * chartALin E D Q Z u v η) -
            (((chartInvSqrtDeriv1 E D Q Z u v ξ₂ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₂) -
              ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * chartALin E D Q Z u v η) =
            ((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
            ((chartInvSqrtDeriv1 E D Q Z u v ξ₂ η : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂) -
            ((chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * chartALin E D Q Z u v η := by
          rw [map_sub, Complex.ofReal_sub, Complex.ofReal_sub]; ring
        rw [hrew]
        have h1A : ‖(1 : ℂ) - chartALin E D Q Z u v ξ₁‖ ≤ 1 + A_star * r := by
          calc _ ≤ 1 + ‖chartALin E D Q Z u v ξ₁‖ := by simpa using norm_sub_le (1 : ℂ) (chartALin E D Q Z u v ξ₁)
            _ ≤ 1 + A_star * ‖ξ₁‖ := by linarith [hA_pt u v hu hv ξ₁]
            _ ≤ 1 + A_star * r := by gcongr
        have ht1 : ‖((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η : ℝ) : ℂ) *
            (1 - chartALin E D Q Z u v ξ₁)‖ ≤ L_g1 * (1 + A_star * r) * ‖ξ₁ - ξ₂‖ * ‖η‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg1_lip u v hu hv η) h1A (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have ht2 : ‖((chartInvSqrtDeriv1 E D Q Z u v ξ₂ η : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂)‖ ≤
            M_g1 * A_star * ‖ξ₁ - ξ₂‖ * ‖η‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg1_bd u v hu hv h2 η) (hA_pt u v hu hv (ξ₁ - ξ₂)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have ht3 : ‖((chartInvSqrt E D Q Z u v ξ₁ - chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ) * chartALin E D Q Z u v η‖ ≤
            L_g * A_star * ‖ξ₁ - ξ₂‖ * ‖η‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg_lip u v hu hv h1 h2) (hA_pt u v hu hv η) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by rw [hLα1_def]; ring))
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hL_nn.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)
    have hβ1_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv1 E D Q Z ξ₁ η u v - chartBetaDeriv1 E D Q Z ξ₂ η u v‖ ≤ L_g1 * ‖ξ₁ - ξ₂‖ * ‖η‖ := fun u v hu hv => by
      unfold chartBetaDeriv1; split_ifs
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hg1_lip u v hu hv η
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)
    have hβ1_bd : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv1 E D Q Z ξ₂ η u v‖ ≤ M_g1 * ‖η‖ := fun u v hu hv => by
      unfold chartBetaDeriv1; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1_bd u v hu hv h2 η
      · rw [norm_zero]; exact mul_nonneg hL_nn.2.2.2.2.2.2.2.2.1 (norm_nonneg _)
    have hβ_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBeta E D Q (Z ξ₁) u v - chartBeta E D Q (Z ξ₂) u v‖ ≤ L_g * ‖ξ₁ - ξ₂‖ := fun u v hu hv => by
      unfold chartBeta; split_ifs
      · rw [← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₁, ← chartCBilin_diag_eq_projCurve E D hQ Z u v ξ₂]
        change ‖((chartInvSqrt E D Q Z u v ξ₁ : ℝ) : ℂ) - ((chartInvSqrt E D Q Z u v ξ₂ : ℝ) : ℂ)‖ ≤ _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hg_lip u v hu hv h1 h2
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg hLg_nn (norm_nonneg _)
    have hs1 := ((schurMulCLM (E := E) _).le_opNorm Q).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.1; positivity) hα1_diff) hQnorm (norm_nonneg _) (by have := hL_nn.2.2.2.2.1; positivity))
    have hs2 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.1; positivity) hβ1_diff) hZ1_bd (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.1; positivity))
    have hs3 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁ - Z ξ₂)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.2.2.1; positivity) hβ1_bd) hZ_sub (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.2.2.1; positivity))
    have hs4 := ((schurMulCLM (E := E) _).le_opNorm (Z η)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by positivity) hβ_diff) (hZ_norm η) (norm_nonneg _) (by positivity))
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    have hL1_le : L_1 ≤ L_blk := by rw [hLblk_eq]; linarith [hL_nn.1, hL_nn.2.2.1]
    have hK2 : 0 ≤ (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η‖ := by positivity
    calc _ ≤ L_1 * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η‖ :=
          (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4).trans_eq (by rw [hL1_def]; ring)
      _ ≤ L_blk * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η‖ := by gcongr
  · -- 3. `chartBlocksDeriv2 ξ₁ η₁ η₂ - chartBlocksDeriv2 ξ₂ η₁ η₂`
    have hsp : chartBlocksDeriv2 E D Q Z ξ₁ η₁ η₂ - chartBlocksDeriv2 E D Q Z ξ₂ η₁ η₂ =
        schurMulCLM (E := E) (fun u v => chartAlphaDeriv2 E D Q Z ξ₁ η₁ η₂ u v - chartAlphaDeriv2 E D Q Z ξ₂ η₁ η₂ u v) Q +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv2 E D Q Z ξ₁ η₁ η₂ u v - chartBetaDeriv2 E D Q Z ξ₂ η₁ η₂ u v) (Z ξ₁) +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv2 E D Q Z ξ₂ η₁ η₂ u v) (Z ξ₁ - Z ξ₂) +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv1 E D Q Z ξ₁ η₁ u v - chartBetaDeriv1 E D Q Z ξ₂ η₁ u v) (Z η₂) +
        schurMulCLM (E := E) (fun u v => chartBetaDeriv1 E D Q Z ξ₁ η₂ u v - chartBetaDeriv1 E D Q Z ξ₂ η₂ u v) (Z η₁) := by
      unfold chartBlocksDeriv2
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, schurMulCLM_apply, schurMul, Matrix.of_apply]; ring
    rw [hsp]
    have hα2_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartAlphaDeriv2 E D Q Z ξ₁ η₁ η₂ u v - chartAlphaDeriv2 E D Q Z ξ₂ η₁ η₂ u v‖ ≤
          L_α2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := fun u v hu hv => by
      unfold chartAlphaDeriv2; split_ifs with hc
      · have hrew : (((chartInvSqrtDeriv2 E D Q Z u v ξ₁ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
              ((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
              ((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁) -
            (((chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₂) -
              ((chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
              ((chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁) =
            ((chartInvSqrtDeriv2 E D Q Z u v ξ₁ η₁ η₂ - chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ₁) -
            ((chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂) -
            ((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₁ - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
            ((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₂ - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁ := by
          rw [map_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub]; ring
        rw [hrew]
        have h1A : ‖(1 : ℂ) - chartALin E D Q Z u v ξ₁‖ ≤ 1 + A_star * r := by
          calc _ ≤ 1 + ‖chartALin E D Q Z u v ξ₁‖ := by simpa using norm_sub_le (1 : ℂ) (chartALin E D Q Z u v ξ₁)
            _ ≤ 1 + A_star * ‖ξ₁‖ := by linarith [hA_pt u v hu hv ξ₁]
            _ ≤ 1 + A_star * r := by gcongr
        have ht1 : ‖((chartInvSqrtDeriv2 E D Q Z u v ξ₁ η₁ η₂ - chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂ : ℝ) : ℂ) *
            (1 - chartALin E D Q Z u v ξ₁)‖ ≤ L_g2 * (1 + A_star * r) * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg2_lip u v hu hv η₁ η₂) h1A (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.2.1; positivity)).trans_eq (by ring)
        have ht2 : ‖((chartInvSqrtDeriv2 E D Q Z u v ξ₂ η₁ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v (ξ₁ - ξ₂)‖ ≤
            M_g2 * A_star * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg2_bd u v hu hv h2 η₁ η₂) (hA_pt u v hu hv (ξ₁ - ξ₂)) (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.2.2.2; positivity)).trans_eq (by ring)
        have ht3 : ‖((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₁ - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂‖ ≤
            L_g1 * A_star * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg1_lip u v hu hv η₁) (hA_pt u v hu hv η₂) (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.1; positivity)).trans_eq (by ring)
        have ht4 : ‖((chartInvSqrtDeriv1 E D Q Z u v ξ₁ η₂ - chartInvSqrtDeriv1 E D Q Z u v ξ₂ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁‖ ≤
            L_g1 * A_star * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul (hg1_lip u v hu hv η₂) (hA_pt u v hu hv η₁) (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.1; positivity)).trans_eq (by ring)
        refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
        exact (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by rw [hLα2_def]; ring)
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    have hβ2_diff : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv2 E D Q Z ξ₁ η₁ η₂ u v - chartBetaDeriv2 E D Q Z ξ₂ η₁ η₂ u v‖ ≤ L_g2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := fun u v hu hv => by
      unfold chartBetaDeriv2; split_ifs
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hg2_lip u v hu hv η₁ η₂
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    have hβ2_bd : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv2 E D Q Z ξ₂ η₁ η₂ u v‖ ≤ M_g2 * ‖η₁‖ * ‖η₂‖ := fun u v hu hv => by
      unfold chartBetaDeriv2; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact hg2_bd u v hu hv h2 η₁ η₂
      · rw [norm_zero]; exact mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.2.2.2.2 (norm_nonneg _)) (norm_nonneg _)
    have hβ1_diff1 : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv1 E D Q Z ξ₁ η₁ u v - chartBetaDeriv1 E D Q Z ξ₂ η₁ u v‖ ≤ L_g1 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ := fun u v hu hv => by
      unfold chartBetaDeriv1; split_ifs
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hg1_lip u v hu hv η₁
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)
    have hβ1_diff2 : ∀ u v, Nonempty (E u) → Nonempty (E v) →
        ‖chartBetaDeriv1 E D Q Z ξ₁ η₂ u v - chartBetaDeriv1 E D Q Z ξ₂ η₂ u v‖ ≤ L_g1 * ‖ξ₁ - ξ₂‖ * ‖η₂‖ := fun u v hu hv => by
      unfold chartBetaDeriv1; split_ifs
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hg1_lip u v hu hv η₂
      · rw [_root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hL_nn.2.2.2.2.2.2.1 (norm_nonneg _)) (norm_nonneg _)
    have hs1 := ((schurMulCLM (E := E) _).le_opNorm Q).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.1; positivity) hα2_diff) hQnorm (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.1; positivity))
    have hs2 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.2.1; positivity) hβ2_diff) hZ1_bd (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.2.1; positivity))
    have hs3 := ((schurMulCLM (E := E) _).le_opNorm (Z ξ₁ - Z ξ₂)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.2.2.2; positivity) hβ2_bd) hZ_sub (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.2.2.2; positivity))
    have hs4 := ((schurMulCLM (E := E) _).le_opNorm (Z η₂)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.1; positivity) hβ1_diff1) (hZ_norm η₂) (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.1; positivity))
    have hs5 := ((schurMulCLM (E := E) _).le_opNorm (Z η₁)).trans
      (mul_le_mul (schurMulCLM_opNorm_le_card_sq _ (by have := hL_nn.2.2.2.2.2.2.1; positivity) hβ1_diff2) (hZ_norm η₁) (norm_nonneg _) (by have := hL_nn.2.2.2.2.2.2.1; positivity))
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
    have hL2_le : L_2 ≤ L_blk := by rw [hLblk_eq]; linarith [hL_nn.1, hL_nn.2.1]
    have hK2 : 0 ≤ (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by positivity
    calc _ ≤ L_2 * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ :=
          (add_le_add (add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4) hs5).trans_eq (by rw [hL2_def]; ring)
      _ ≤ L_blk * (Fintype.card C : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by gcongr

set_option maxHeartbeats 2400000 in
/-- Uniform `D^{o(1)}` Lipschitz ceiling on `sampleFourCycleDeriv2` valid for ALL `w : FactorySpace (2^d) J₀`. -/
theorem sampleFourCycleDeriv2_lipschitz {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    {Mbar A_star G_star : ℝ} (hMbar : 0 ≤ Mbar) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {d : ℕ} (_hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
        (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
        (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
        (h : ℕ) (w : FactorySpace (2 ^ d) J₀) {ξ₁ ξ₂ : HsHead s h},
        ‖ξ₁‖ ≤ chartFixedRadius A_star G_star →
        ‖ξ₂‖ ≤ chartFixedRadius A_star G_star →
        ‖sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₁ -
          sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₂‖ ≤
          C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ‖ξ₁ - ξ₂‖ := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let r := chartFixedRadius A_star G_star
  have hr_nn : 0 ≤ r := (chartFixedRadius_pos A_star G_star).le
  let M₀ : ℝ := max (Mbar + 1) 3
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  let Z_star : ℝ := C_Z * M₀ ^ 3
  have hZ_nn : 0 ≤ Z_star := by dsimp only [Z_star]; positivity
  let K_C : ℝ := G_star + A_star ^ 2
  let B₀ : ℝ := (3 / 2 : ℝ) * ((1 + A_star * r) * M₀ + 2 * (Z_star * r))
  let B₁ : ℝ := (27 / 8 : ℝ) * K_C * r * ((1 + A_star * r) * M₀ + Z_star * r) +
    (3 / 2 : ℝ) * (A_star * M₀ + 2 * Z_star)
  let B₂ : ℝ := (729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 8 : ℝ) * K_C * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 4 : ℝ) * K_C * r * (A_star * M₀ + Z_star)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, K_C]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂, K_C]; positivity
  let L_blk : ℝ := chartBlocksLipConst M₀ A_star G_star Z_star
  have hLbl_nn : 0 ≤ L_blk := chartBlocksLipConst_nonneg hM₀_nn hA hG hZ_nn
  let C_G : ℝ := (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4
  have hCG_nn : 0 ≤ C_G :=
    mul_nonneg ((nativeG4_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl])) (by positivity)
  let C_lip : ℝ := C_G * L_blk * (4 * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) + 12 * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀)) + 1
  refine ⟨C_lip, by dsimp only [C_lip]; positivity,
    fun {d} hd {J₀ J} hJ₀ hJ εH εOcc nBar Q₀ h w {ξ₁ ξ₂} h1 h2 => ?_⟩
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    have hQmat_herm : Q_mat.IsHermitian := isHermitian_unblocks sl hQcore.self_adjoint
    have hQmat_norm : ‖Q_mat‖ ≤ M₀ := by rw [l2_opNorm_unblocks]; exact hQnorm
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    have hZ_norm : ∀ x : HsHead s h, ‖Z x‖ ≤ Z_star * ‖x‖ := fun x => by
      dsimp only [Z, chartZLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [l2_opNorm_asBlocks]
      exact ((hCZ hJ₀ hJ w.2.2 x.toSub.property).1 hQmat_herm).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 3) hCZ_pos.le) (Real.sqrt_nonneg _))
    have hA_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x)‖ ≤ A_star * ‖x‖ := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v 0) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE1 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).1
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x) =
            ‖x‖ • schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x₁) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        exact ((ContinuousLinearMap.opNorm_smul_le _ _).trans (by rw [Real.norm_of_nonneg hxp.le]; exact mul_le_mul_of_nonneg_left hE1 hxp.le)).trans_eq (mul_comm _ _)
    have hG_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ))‖ ≤ G_star * ‖x‖ ^ 2 := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v 0 0 : ℂ)) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE2 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).2
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ)) =
            (‖x‖ ^ 2) • schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x₁ x₁ : ℂ)) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        exact ((ContinuousLinearMap.opNorm_smul_le _ _).trans (by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left hE2 (sq_nonneg _))).trans_eq (mul_comm _ _)
    have hbd1 := chartBlocks_c2_opNorm_bounds (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hM₀_nn hA hG hZ_nn hQcore hQnorm Z hZ_norm hA_norm hG_norm h1
    have hbd2 := chartBlocks_c2_opNorm_bounds (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hM₀_nn hA hG hZ_nn hQcore hQnorm Z hZ_norm hA_norm hG_norm h2
    have hlip := chartBlocks_c2_lipschitz (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hM₀_nn hA hG hZ_nn hQcore hQnorm Z hZ_norm hA_norm hG_norm h1 h2
    let M1 := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁)
    let M2 := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂)
    let M1' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁ η)
    let M2' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂ η)
    let M1'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁ η₁ η₂)
    let M2'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂ η₁ η₂)
    let K : ℝ := (J₀ : ℝ) * (J : ℝ)
    have hK_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = K := by simp [K]
    have hM1 : ‖M1‖ ≤ B₀ := by dsimp only [M1]; rw [l2_opNorm_unblocks]; exact hbd1.1
    have hM2 : ‖M2‖ ≤ B₀ := by dsimp only [M2]; rw [l2_opNorm_unblocks]; exact hbd2.1
    have hM1' : ∀ η, ‖M1' η‖ ≤ B₁ * ‖η‖ := fun η => by dsimp only [M1']; rw [l2_opNorm_unblocks]; exact hbd1.2.1 η
    have hM2' : ∀ η, ‖M2' η‖ ≤ B₁ * ‖η‖ := fun η => by dsimp only [M2']; rw [l2_opNorm_unblocks]; exact hbd2.2.1 η
    have hM1'' : ∀ η₁ η₂, ‖M1'' η₁ η₂‖ ≤ B₂ * ‖η₁‖ * ‖η₂‖ := fun η₁ η₂ => by
      dsimp only [M1'']; rw [l2_opNorm_unblocks]; exact hbd1.2.2 η₁ η₂
    have hM2'' : ∀ η₁ η₂, ‖M2'' η₁ η₂‖ ≤ B₂ * ‖η₁‖ * ‖η₂‖ := fun η₁ η₂ => by
      dsimp only [M2'']; rw [l2_opNorm_unblocks]; exact hbd2.2.2 η₁ η₂
    have hM_sub : ‖M1 - M2‖ ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ := by
      have heq : M1 - M2 = unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁ -
          chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂) := by ext i j; rfl
      rw [heq, l2_opNorm_unblocks, ← hK_eq]; exact hlip.1
    have hM'_sub : ∀ η, ‖M1' η - M2' η‖ ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η‖ := fun η => by
      have heq : M1' η - M2' η = unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁ η -
          chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂ η) := by ext i j; rfl
      rw [heq, l2_opNorm_unblocks, ← hK_eq]; exact hlip.2.1 η
    have hM''_sub : ∀ η₁ η₂, ‖M1'' η₁ η₂ - M2'' η₁ η₂‖ ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := fun η₁ η₂ => by
      have heq : M1'' η₁ η₂ - M2'' η₁ η₂ = unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₁ η₁ η₂ -
          chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ₂ η₁ η₂) := by ext i j; rfl
      rw [heq, l2_opNorm_unblocks, ← hK_eq]; exact hlip.2.2 η₁ η₂
    let C4 : ℝ := C_G * ((h : ℝ) + 1) ^ (4 * s + 8)
    have hC4_nn : 0 ≤ C4 := by dsimp only [C4]; positivity
    let F4 := cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
    -- Unified 4-slot Lipschitz helper (avoids repeating 64 `gcongr` branches!)
    have h4sub : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ}
        {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ},
        0 ≤ a₁ → 0 ≤ b₁ → 0 ≤ a₂ → 0 ≤ b₂ → 0 ≤ a₃ → 0 ≤ b₃ → 0 ≤ a₄ → 0 ≤ b₄ →
        ‖X₁‖ ≤ a₁ → ‖X₂‖ ≤ a₁ → ‖X₁ - X₂‖ ≤ b₁ →
        ‖Y₁‖ ≤ a₂ → ‖Y₂‖ ≤ a₂ → ‖Y₁ - Y₂‖ ≤ b₂ →
        ‖Z₁‖ ≤ a₃ → ‖Z₂‖ ≤ a₃ → ‖Z₁ - Z₂‖ ≤ b₃ →
        ‖W₁‖ ≤ a₄ → ‖W₂‖ ≤ a₄ → ‖W₁ - W₂‖ ≤ b₄ →
        ‖F4 X₁ Y₁ Z₁ W₁ - F4 X₂ Y₂ Z₂ W₂‖ ≤
          C4 * (b₁ * a₂ * a₃ * a₄ + a₁ * b₂ * a₃ * a₄ + a₁ * a₂ * b₃ * a₄ + a₁ * a₂ * a₃ * b₄) := by
      intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
        ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 hX1 hX2 hXd hY1 hY2 hYd hZ1 hZ2 hZd hW1 hW2 hWd
      refine (norm_cellFourCycleObs4_sub_le hl hDpos hJ₀ hJ w.2.2 s h X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC4_nn
      have p1 : ‖X₁ - X₂‖ * ‖Y₁‖ * ‖Z₁‖ * ‖W₁‖ ≤ b₁ * a₂ * a₃ * a₄ := by gcongr
      have p2 : ‖X₂‖ * ‖Y₁ - Y₂‖ * ‖Z₁‖ * ‖W₁‖ ≤ a₁ * b₂ * a₃ * a₄ := by gcongr
      have p3 : ‖X₂‖ * ‖Y₂‖ * ‖Z₁ - Z₂‖ * ‖W₁‖ ≤ a₁ * a₂ * b₃ * a₄ := by gcongr
      have p4 : ‖X₂‖ * ‖Y₂‖ * ‖Z₂‖ * ‖W₁ - W₂‖ ≤ a₁ * a₂ * a₃ * b₄ := by gcongr
      linarith
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hLb0 : 0 ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ := by positivity
    have hring2_1 : ∀ c l b0 b2 k d e1 e2 : ℝ,
        c * (l * k ^ 2 * d * e1 * e2 * b0 * b0 * b0 +
             b2 * e1 * e2 * (l * k ^ 2 * d) * b0 * b0 +
             b2 * e1 * e2 * b0 * (l * k ^ 2 * d) * b0 +
             b2 * e1 * e2 * b0 * b0 * (l * k ^ 2 * d)) =
        c * l * (b0 ^ 3 + 3 * b2 * b0 ^ 2) * k ^ 2 * d * e1 * e2 := by intros; ring
    have hring2_2 : ∀ c l b0 b2 k d e1 e2 : ℝ,
        c * (l * k ^ 2 * d * (b2 * e1 * e2) * b0 * b0 +
             b0 * (l * k ^ 2 * d * e1 * e2) * b0 * b0 +
             b0 * (b2 * e1 * e2) * (l * k ^ 2 * d) * b0 +
             b0 * (b2 * e1 * e2) * b0 * (l * k ^ 2 * d)) =
        c * l * (b0 ^ 3 + 3 * b2 * b0 ^ 2) * k ^ 2 * d * e1 * e2 := by intros; ring
    have hring2_3 : ∀ c l b0 b2 k d e1 e2 : ℝ,
        c * (l * k ^ 2 * d * b0 * (b2 * e1 * e2) * b0 +
             b0 * (l * k ^ 2 * d) * (b2 * e1 * e2) * b0 +
             b0 * b0 * (l * k ^ 2 * d * e1 * e2) * b0 +
             b0 * b0 * (b2 * e1 * e2) * (l * k ^ 2 * d)) =
        c * l * (b0 ^ 3 + 3 * b2 * b0 ^ 2) * k ^ 2 * d * e1 * e2 := by intros; ring
    have hring2_4 : ∀ c l b0 b2 k d e1 e2 : ℝ,
        c * (l * k ^ 2 * d * b0 * b0 * (b2 * e1 * e2) +
             b0 * (l * k ^ 2 * d) * b0 * (b2 * e1 * e2) +
             b0 * b0 * (l * k ^ 2 * d) * (b2 * e1 * e2) +
             b0 * b0 * b0 * (l * k ^ 2 * d * e1 * e2)) =
        c * l * (b0 ^ 3 + 3 * b2 * b0 ^ 2) * k ^ 2 * d * e1 * e2 := by intros; ring
    -- Helper: bound for any 1-slot `M''` term (`F4` permutation)
    have hterm_2 : ∀ (η₁ η₂ : HsHead s h),
        (‖F4 (M1'' η₁ η₂) M1 M1 M1 - F4 (M2'' η₁ η₂) M2 M2 M2‖ ≤ C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) ∧
        (‖F4 M1 (M1'' η₁ η₂) M1 M1 - F4 M2 (M2'' η₁ η₂) M2 M2‖ ≤ C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) ∧
        (‖F4 M1 M1 (M1'' η₁ η₂) M1 - F4 M2 M2 (M2'' η₁ η₂) M2‖ ≤ C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) ∧
        (‖F4 M1 M1 M1 (M1'' η₁ η₂) - F4 M2 M2 M2 (M2'' η₁ η₂)‖ ≤ C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) :=
      fun η₁ η₂ => by
        have ha2 : 0 ≤ B₂ * ‖η₁‖ * ‖η₂‖ := by positivity
        have hb2 : 0 ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ := by positivity
        refine ⟨
          (h4sub ha2 hb2 hB₀ hLb0 hB₀ hLb0 hB₀ hLb0 (hM1'' η₁ η₂) (hM2'' η₁ η₂) (hM''_sub η₁ η₂) hM1 hM2 hM_sub hM1 hM2 hM_sub hM1 hM2 hM_sub).trans_eq
            (hring2_1 C4 L_blk B₀ B₂ K ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖),
          (h4sub hB₀ hLb0 ha2 hb2 hB₀ hLb0 hB₀ hLb0 hM1 hM2 hM_sub (hM1'' η₁ η₂) (hM2'' η₁ η₂) (hM''_sub η₁ η₂) hM1 hM2 hM_sub hM1 hM2 hM_sub).trans_eq
            (hring2_2 C4 L_blk B₀ B₂ K ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖),
          (h4sub hB₀ hLb0 hB₀ hLb0 ha2 hb2 hB₀ hLb0 hM1 hM2 hM_sub hM1 hM2 hM_sub (hM1'' η₁ η₂) (hM2'' η₁ η₂) (hM''_sub η₁ η₂) hM1 hM2 hM_sub).trans_eq
            (hring2_3 C4 L_blk B₀ B₂ K ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖),
          (h4sub hB₀ hLb0 hB₀ hLb0 hB₀ hLb0 ha2 hb2 hM1 hM2 hM_sub hM1 hM2 hM_sub hM1 hM2 hM_sub (hM1'' η₁ η₂) (hM2'' η₁ η₂) (hM''_sub η₁ η₂)).trans_eq
            (hring2_4 C4 L_blk B₀ B₂ K ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖)⟩
    have hring11_1 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * ea * (b1 * eb) * b0 * b0 +
             b1 * ea * (l * k ^ 2 * d * eb) * b0 * b0 +
             b1 * ea * (b1 * eb) * (l * k ^ 2 * d) * b0 +
             b1 * ea * (b1 * eb) * b0 * (l * k ^ 2 * d)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    have hring11_2 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * ea * b0 * (b1 * eb) * b0 +
             b1 * ea * (l * k ^ 2 * d) * (b1 * eb) * b0 +
             b1 * ea * b0 * (l * k ^ 2 * d * eb) * b0 +
             b1 * ea * b0 * (b1 * eb) * (l * k ^ 2 * d)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    have hring11_3 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * ea * b0 * b0 * (b1 * eb) +
             b1 * ea * (l * k ^ 2 * d) * b0 * (b1 * eb) +
             b1 * ea * b0 * (l * k ^ 2 * d) * (b1 * eb) +
             b1 * ea * b0 * b0 * (l * k ^ 2 * d * eb)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    have hring11_4 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * (b1 * ea) * (b1 * eb) * b0 +
             b0 * (l * k ^ 2 * d * ea) * (b1 * eb) * b0 +
             b0 * (b1 * ea) * (l * k ^ 2 * d * eb) * b0 +
             b0 * (b1 * ea) * (b1 * eb) * (l * k ^ 2 * d)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    have hring11_5 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * (b1 * ea) * b0 * (b1 * eb) +
             b0 * (l * k ^ 2 * d * ea) * b0 * (b1 * eb) +
             b0 * (b1 * ea) * (l * k ^ 2 * d) * (b1 * eb) +
             b0 * (b1 * ea) * b0 * (l * k ^ 2 * d * eb)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    have hring11_6 : ∀ c l b0 b1 k d ea eb : ℝ,
        c * (l * k ^ 2 * d * b0 * (b1 * ea) * (b1 * eb) +
             b0 * (l * k ^ 2 * d) * (b1 * ea) * (b1 * eb) +
             b0 * b0 * (l * k ^ 2 * d * ea) * (b1 * eb) +
             b0 * b0 * (b1 * ea) * (l * k ^ 2 * d * eb)) =
        c * l * (2 * b1 * b0 ^ 2 + 2 * b1 ^ 2 * b0) * k ^ 2 * d * ea * eb := by intros; ring
    -- Helper: bound for any 2-slot `(M', M')` term
    have hterm_11 : ∀ (a b : HsHead s h),
        (‖F4 (M1' a) (M1' b) M1 M1 - F4 (M2' a) (M2' b) M2 M2‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) ∧
        (‖F4 (M1' a) M1 (M1' b) M1 - F4 (M2' a) M2 (M2' b) M2‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) ∧
        (‖F4 (M1' a) M1 M1 (M1' b) - F4 (M2' a) M2 M2 (M2' b)‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) ∧
        (‖F4 M1 (M1' a) (M1' b) M1 - F4 M2 (M2' a) (M2' b) M2‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) ∧
        (‖F4 M1 (M1' a) M1 (M1' b) - F4 M2 (M2' a) M2 (M2' b)‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) ∧
        (‖F4 M1 M1 (M1' a) (M1' b) - F4 M2 M2 (M2' a) (M2' b)‖ ≤ C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ * ‖b‖) :=
      fun a b => by
        have ha1 : 0 ≤ B₁ * ‖a‖ := by positivity
        have hb1 : 0 ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖a‖ := by positivity
        have ha2 : 0 ≤ B₁ * ‖b‖ := by positivity
        have hb2 : 0 ≤ L_blk * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖b‖ := by positivity
        refine ⟨
          (h4sub ha1 hb1 ha2 hb2 hB₀ hLb0 hB₀ hLb0 (hM1' a) (hM2' a) (hM'_sub a) (hM1' b) (hM2' b) (hM'_sub b) hM1 hM2 hM_sub hM1 hM2 hM_sub).trans_eq
            (hring11_1 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖),
          (h4sub ha1 hb1 hB₀ hLb0 ha2 hb2 hB₀ hLb0 (hM1' a) (hM2' a) (hM'_sub a) hM1 hM2 hM_sub (hM1' b) (hM2' b) (hM'_sub b) hM1 hM2 hM_sub).trans_eq
            (hring11_2 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖),
          (h4sub ha1 hb1 hB₀ hLb0 hB₀ hLb0 ha2 hb2 (hM1' a) (hM2' a) (hM'_sub a) hM1 hM2 hM_sub hM1 hM2 hM_sub (hM1' b) (hM2' b) (hM'_sub b)).trans_eq
            (hring11_3 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖),
          (h4sub hB₀ hLb0 ha1 hb1 ha2 hb2 hB₀ hLb0 hM1 hM2 hM_sub (hM1' a) (hM2' a) (hM'_sub a) (hM1' b) (hM2' b) (hM'_sub b) hM1 hM2 hM_sub).trans_eq
            (hring11_4 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖),
          (h4sub hB₀ hLb0 ha1 hb1 hB₀ hLb0 ha2 hb2 hM1 hM2 hM_sub (hM1' a) (hM2' a) (hM'_sub a) hM1 hM2 hM_sub (hM1' b) (hM2' b) (hM'_sub b)).trans_eq
            (hring11_5 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖),
          (h4sub hB₀ hLb0 hB₀ hLb0 ha1 hb1 ha2 hb2 hM1 hM2 hM_sub hM1 hM2 hM_sub (hM1' a) (hM2' a) (hM'_sub a) (hM1' b) (hM2' b) (hM'_sub b)).trans_eq
            (hring11_6 C4 L_blk B₀ B₁ K ‖ξ₁ - ξ₂‖ ‖a‖ ‖b‖)⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η₂ => ?_
    simp only [ContinuousLinearMap.sub_apply, sampleFourCycleDeriv2, if_pos hcond,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have ht2 := hterm_2 η₁ η₂
    have ht11a := hterm_11 η₁ η₂
    have ht11b := hterm_11 η₂ η₁
    -- Reorder difference of 16-term sums into sum of 16 termwise differences
    have hrew : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ x₁₃ x₁₄ x₁₅ x₁₆
        y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₁₀ y₁₁ y₁₂ y₁₃ y₁₄ y₁₅ y₁₆ : HsHead s h),
        ((x₁ + x₂ + x₃ + x₄) + (x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀ + x₁₁ + x₁₂ + x₁₃ + x₁₄ + x₁₅ + x₁₆)) -
        ((y₁ + y₂ + y₃ + y₄) + (y₅ + y₆ + y₇ + y₈ + y₉ + y₁₀ + y₁₁ + y₁₂ + y₁₃ + y₁₄ + y₁₅ + y₁₆)) =
        ((x₁ - y₁) + (x₂ - y₂) + (x₃ - y₃) + (x₄ - y₄)) +
        ((x₅ - y₅) + (x₆ - y₆) + (x₇ - y₇) + (x₈ - y₈) + (x₉ - y₉) + (x₁₀ - y₁₀) +
         (x₁₁ - y₁₁) + (x₁₂ - y₁₂) + (x₁₃ - y₁₃) + (x₁₄ - y₁₄) + (x₁₅ - y₁₅) + (x₁₆ - y₁₆)) := by
      intros; abel
    have hnorm16 : ∀ (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ z₁₆ : HsHead s h),
        ‖((z₁ + z₂ + z₃ + z₄) + (z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂ + z₁₃ + z₁₄ + z₁₅ + z₁₆))‖ ≤
        ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ + ‖z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by
      intro z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ z₁₆
      have hA : ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      have hB : ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂ + z₁₃ + z₁₄ + z₁₅ + z₁₆‖ ≤
          ‖z₅‖ + ‖z₆‖ + ‖z₇‖ + ‖z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by
        calc _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂ + z₁₃ + z₁₄ + z₁₅‖ + ‖z₁₆‖ := norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂ + z₁₃ + z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂ + z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁ + z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀ + z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉ + z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈ + z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇ + z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆ + z₇‖ + ‖z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅ + z₆‖ + ‖z₇‖ + ‖z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ‖z₅‖ + ‖z₆‖ + ‖z₇‖ + ‖z₈‖ + ‖z₉‖ + ‖z₁₀‖ + ‖z₁₁‖ + ‖z₁₂‖ + ‖z₁₃‖ + ‖z₁₄‖ + ‖z₁₅‖ + ‖z₁₆‖ := by gcongr; exact norm_add_le _ _
      exact (norm_add_le _ _).trans (by linarith)
    rw [hrew]
    refine (hnorm16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    let A_term := C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖
    let B_term := C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖
    have hswap : C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₂‖ * ‖η₁‖ = B_term :=
      (show ∀ x a b : ℝ, x * a * b = x * b * a by intros; ring) _ ‖η₂‖ ‖η₁‖
    have h11b1 := ht11b.1.trans_eq hswap
    have h11b2 := ht11b.2.1.trans_eq hswap
    have h11b3 := ht11b.2.2.1.trans_eq hswap
    have h11b4 := ht11b.2.2.2.1.trans_eq hswap
    have h11b5 := ht11b.2.2.2.2.1.trans_eq hswap
    have h11b6 := ht11b.2.2.2.2.2.trans_eq hswap
    have hcoef : 4 * (C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2)) +
        12 * (C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀)) ≤
        C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) := by
      have hh_nn : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 8) := by positivity
      have heq : C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) =
          4 * (C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2)) +
          12 * (C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀)) +
          ((h : ℝ) + 1) ^ (4 * s + 8) :=
        (show ∀ cg l p q hh : ℝ, (cg * l * (4 * p + 12 * q) + 1) * hh =
          4 * ((cg * hh) * l * p) + 12 * ((cg * hh) * l * q) + hh by intros; ring)
          C_G L_blk (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2) (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀) (((h : ℝ) + 1) ^ (4 * s + 8))
      linarith only [heq, hh_nn]
    have h16_le : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ b₅ b₆ c₁ c₂ c₃ c₄ c₅ c₆ A B : ℝ},
        a₁ ≤ A → a₂ ≤ A → a₃ ≤ A → a₄ ≤ A →
        b₁ ≤ B → b₂ ≤ B → b₃ ≤ B → b₄ ≤ B → b₅ ≤ B → b₆ ≤ B →
        c₁ ≤ B → c₂ ≤ B → c₃ ≤ B → c₄ ≤ B → c₅ ≤ B → c₆ ≤ B →
        a₁ + a₂ + a₃ + a₄ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ ≤
          4 * A + 12 * B := by
      intros; linarith
    calc _ ≤ 4 * A_term + 12 * B_term :=
          h16_le ht2.1 ht2.2.1 ht2.2.2.1 ht2.2.2.2
            ht11a.1 ht11a.2.1 ht11a.2.2.1 h11b1 ht11a.2.2.2.1 ht11a.2.2.2.2.1
            h11b2 h11b4 ht11a.2.2.2.2.2 h11b3 h11b5 h11b6
      _ = (4 * (C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2)) +
           12 * (C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀))) *
          (K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) :=
          (show ∀ a b x1 x2 x3 x4 : ℝ, 4 * (a * x1 * x2 * x3 * x4) + 12 * (b * x1 * x2 * x3 * x4) =
            (4 * a + 12 * b) * (x1 * x2 * x3 * x4) by intros; ring)
            (C4 * L_blk * (B₀ ^ 3 + 3 * B₂ * B₀ ^ 2)) (C4 * L_blk * (2 * B₁ * B₀ ^ 2 + 2 * B₁ ^ 2 * B₀))
            (K ^ 2) ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖
      _ ≤ (C_lip * ((h : ℝ) + 1) ^ (4 * s + 8)) * (K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * K ^ 2 * ‖ξ₁ - ξ₂‖ * ‖η₁‖ * ‖η₂‖ :=
          (show ∀ c hh k d e1 e2 : ℝ, (c * hh) * (k * d * e1 * e2) = c * hh * k * d * e1 * e2 by intros; ring)
            C_lip (((h : ℝ) + 1) ^ (4 * s + 8)) (K ^ 2) ‖ξ₁ - ξ₂‖ ‖η₁‖ ‖η₂‖
  · simp only [sampleFourCycleDeriv2, if_neg hcond]
    rw [_root_.sub_self, ContinuousLinearMap.opNorm_zero]
    have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hClip_nn (by positivity)) (by positivity)) (norm_nonneg _)

set_option maxHeartbeats 3000000 in
/-- Integrated `D^{o(1)}` Lipschitz ceiling for `physMeanMapDeriv2` under `effFactoryMeasure`. -/
theorem physMeanMapDeriv2_lipschitz {lam c : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) {i : ℕ} (_hN1 : 1 ≤ L.N i)
        {ξ₁ ξ₂ : HsHead s (hSeq i)},
        ‖ξ₁‖ ≤ chartFixedRadius A_star G_star →
        ‖ξ₂‖ ≤ chartFixedRadius A_star G_star →
        ‖physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₁ -
          physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₂‖ ≤
          C_lip * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) *
            ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * ‖ξ₁ - ξ₂‖ := by
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨C_lip, hClip_pos, hClip⟩ := sampleFourCycleDeriv2_lipschitz hl hs hMbar_nn hA hG
  obtain ⟨C_B, _, hCB⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_nn hA hG
  refine ⟨C_lip, hClip_pos, fun L hSeq {i} hN1 {ξ₁ ξ₂} h1 h2 => ?_⟩
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    effFactoryMeasure_isProbability hl c L hN1
  let B : ℝ := C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
  let g (ξ : HsHead s (hSeq i)) (w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) :
      HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
    sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
  have hint1 : Integrable (g ξ₁) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))
      (sampleFourCycleDeriv2_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ₁).aestronglyMeasurable
      B (ae_of_all _ fun w => (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w h1).2.2)
  have hint2 : Integrable (g ξ₂) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))
      (sampleFourCycleDeriv2_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ₂).aestronglyMeasurable
      B (ae_of_all _ fun w => (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w h2).2.2)
  have h1eq : physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₁ = ∫ w, g ξ₁ w ∂effFactoryMeasure hl c L i := rfl
  have h2eq : physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₂ = ∫ w, g ξ₂ w ∂effFactoryMeasure hl c L i := rfl
  rw [h1eq, h2eq, ← integral_sub hint1 hint2]
  exact (norm_integral_le_of_norm_le_const
    (C := C_lip * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) *
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * ‖ξ₁ - ξ₂‖)
    (ae_of_all _ fun w =>
      hClip hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w h1 h2)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- Compact 1D `C²` + Lipschitz-2nd-derivative bundle on `[-t, t]` for scalar `ℂ`-valued functions. -/
structure HasDeriv2Lip (t : ℝ) (f : ℝ → ℂ) where
  f' : ℝ → ℂ
  f'' : ℝ → ℂ
  M0 : ℝ
  M1 : ℝ
  M2 : ℝ
  L0 : ℝ
  L1 : ℝ
  L2 : ℝ
  hM0 : 0 ≤ M0
  hM1 : 0 ≤ M1
  hM2 : 0 ≤ M2
  hL0 : 0 ≤ L0
  hL1 : 0 ≤ L1
  hL2 : 0 ≤ L2
  hd1 : ∀ s ∈ Set.Icc (-t) t, HasDerivAt f (f' s) s
  hd2 : ∀ s ∈ Set.Icc (-t) t, HasDerivAt f' (f'' s) s
  hb0 : ∀ s ∈ Set.Icc (-t) t, ‖f s‖ ≤ M0
  hb1 : ∀ s ∈ Set.Icc (-t) t, ‖f' s‖ ≤ M1
  hb2 : ∀ s ∈ Set.Icc (-t) t, ‖f'' s‖ ≤ M2
  hl0 : ∀ s ∈ Set.Icc (-t) t, ‖f s - f 0‖ ≤ L0 * |s|
  hl1 : ∀ s ∈ Set.Icc (-t) t, ‖f' s - f' 0‖ ≤ L1 * |s|
  hl2 : ∀ s ∈ Set.Icc (-t) t, ‖f'' s - f'' 0‖ ≤ L2 * |s|

namespace HasDeriv2Lip

def const (t : ℝ) (c : ℂ) : HasDeriv2Lip t (fun _ => c) where
  f' := fun _ => 0
  f'' := fun _ => 0
  M0 := ‖c‖; M1 := 0; M2 := 0; L0 := 0; L1 := 0; L2 := 0
  hM0 := norm_nonneg c; hM1 := le_rfl; hM2 := le_rfl
  hL0 := le_rfl; hL1 := le_rfl; hL2 := le_rfl
  hd1 := fun s _ => hasDerivAt_const s c
  hd2 := fun s _ => hasDerivAt_const s (0 : ℂ)
  hb0 := fun _ _ => le_rfl
  hb1 := fun _ _ => by simp
  hb2 := fun _ _ => by simp
  hl0 := fun _ _ => by simp
  hl1 := fun _ _ => by simp
  hl2 := fun _ _ => by simp

def affine {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℂ) :
    HasDeriv2Lip t (fun s : ℝ => a + (s : ℂ) * b) where
  f' := fun _ => b
  f'' := fun _ => 0
  M0 := ‖a‖ + ‖b‖; M1 := ‖b‖; M2 := 0; L0 := ‖b‖; L1 := 0; L2 := 0
  hM0 := by positivity
  hM1 := norm_nonneg b; hM2 := le_rfl
  hL0 := norm_nonneg b; hL1 := le_rfl; hL2 := le_rfl
  hd1 := fun s _ => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    simpa only [zero_add, one_mul] using (hasDerivAt_const s a).add (h1.mul_const b)
  hd2 := fun s _ => hasDerivAt_const s b
  hb0 := fun s hs => by
    have habs : |s| ≤ 1 := (abs_le.mpr hs).trans ht1
    calc ‖a + (s : ℂ) * b‖ ≤ ‖a‖ + ‖(s : ℂ) * b‖ := norm_add_le _ _
      _ = ‖a‖ + |s| * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a‖ + 1 * ‖b‖ := by gcongr
      _ = ‖a‖ + ‖b‖ := by ring
  hb1 := fun _ _ => le_rfl
  hb2 := fun _ _ => by simp
  hl0 := fun s _ => by
    have hsub : a + (s : ℂ) * b - (a + ((0 : ℝ) : ℂ) * b) = (s : ℂ) * b := by simp
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  hl1 := fun _ _ => by simp
  hl2 := fun _ _ => by simp

def add {t : ℝ} {f g : ℝ → ℂ} (hf : HasDeriv2Lip t f) (hg : HasDeriv2Lip t g) :
    HasDeriv2Lip t (fun s => f s + g s) where
  f' := fun s => hf.f' s + hg.f' s
  f'' := fun s => hf.f'' s + hg.f'' s
  M0 := hf.M0 + hg.M0; M1 := hf.M1 + hg.M1; M2 := hf.M2 + hg.M2
  L0 := hf.L0 + hg.L0; L1 := hf.L1 + hg.L1; L2 := hf.L2 + hg.L2
  hM0 := add_nonneg hf.hM0 hg.hM0; hM1 := add_nonneg hf.hM1 hg.hM1; hM2 := add_nonneg hf.hM2 hg.hM2
  hL0 := add_nonneg hf.hL0 hg.hL0; hL1 := add_nonneg hf.hL1 hg.hL1; hL2 := add_nonneg hf.hL2 hg.hL2
  hd1 := fun s hs => (hf.hd1 s hs).add (hg.hd1 s hs)
  hd2 := fun s hs => (hf.hd2 s hs).add (hg.hd2 s hs)
  hb0 := fun s hs => (norm_add_le _ _).trans (add_le_add (hf.hb0 s hs) (hg.hb0 s hs))
  hb1 := fun s hs => (norm_add_le _ _).trans (add_le_add (hf.hb1 s hs) (hg.hb1 s hs))
  hb2 := fun s hs => (norm_add_le _ _).trans (add_le_add (hf.hb2 s hs) (hg.hb2 s hs))
  hl0 := fun s hs => by
    have hrew : (f s + g s) - (f 0 + g 0) = (f s - f 0) + (g s - g 0) := by ring
    rw [hrew]; exact (norm_add_le _ _).trans (by linarith [hf.hl0 s hs, hg.hl0 s hs])
  hl1 := fun s hs => by
    have hrew : (hf.f' s + hg.f' s) - (hf.f' 0 + hg.f' 0) = (hf.f' s - hf.f' 0) + (hg.f' s - hg.f' 0) := by ring
    rw [hrew]; exact (norm_add_le _ _).trans (by linarith [hf.hl1 s hs, hg.hl1 s hs])
  hl2 := fun s hs => by
    have hrew : (hf.f'' s + hg.f'' s) - (hf.f'' 0 + hg.f'' 0) = (hf.f'' s - hf.f'' 0) + (hg.f'' s - hg.f'' 0) := by ring
    rw [hrew]; exact (norm_add_le _ _).trans (by linarith [hf.hl2 s hs, hg.hl2 s hs])

def mul {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℂ} (hf : HasDeriv2Lip t f) (hg : HasDeriv2Lip t g) :
    HasDeriv2Lip t (fun s => f s * g s) where
  f' := fun s => hf.f' s * g s + f s * hg.f' s
  f'' := fun s => hf.f'' s * g s + 2 * hf.f' s * hg.f' s + f s * hg.f'' s
  M0 := hf.M0 * hg.M0
  M1 := hf.M1 * hg.M0 + hf.M0 * hg.M1
  M2 := hf.M2 * hg.M0 + 2 * hf.M1 * hg.M1 + hf.M0 * hg.M2
  L0 := hf.L0 * hg.M0 + hf.M0 * hg.L0
  L1 := hf.L1 * hg.M0 + hf.M1 * hg.L0 + hf.L0 * hg.M1 + hf.M0 * hg.L1
  L2 := hf.L2 * hg.M0 + hf.M2 * hg.L0 + 2 * (hf.L1 * hg.M1 + hf.M1 * hg.L1) + hf.L0 * hg.M2 + hf.M0 * hg.L2
  hM0 := mul_nonneg hf.hM0 hg.hM0
  hM1 := add_nonneg (mul_nonneg hf.hM1 hg.hM0) (mul_nonneg hf.hM0 hg.hM1)
  hM2 := by have := hf.hM0; have := hf.hM1; have := hf.hM2; have := hg.hM0; have := hg.hM1; have := hg.hM2; positivity
  hL0 := add_nonneg (mul_nonneg hf.hL0 hg.hM0) (mul_nonneg hf.hM0 hg.hL0)
  hL1 := by have := hf.hM0; have := hf.hM1; have := hf.hL0; have := hf.hL1; have := hg.hM0; have := hg.hM1; have := hg.hL0; have := hg.hL1; positivity
  hL2 := by have := hf.hM0; have := hf.hM1; have := hf.hM2; have := hf.hL0; have := hf.hL1; have := hf.hL2; have := hg.hM0; have := hg.hM1; have := hg.hM2; have := hg.hL0; have := hg.hL1; have := hg.hL2; positivity
  hd1 := fun s hs => (hf.hd1 s hs).mul (hg.hd1 s hs)
  hd2 := fun s hs => by
    have h1 := ((hf.hd2 s hs).mul (hg.hd1 s hs)).add ((hf.hd1 s hs).mul (hg.hd2 s hs))
    refine h1.congr_deriv ?_; ring
  hb0 := fun s hs => by rw [norm_mul]; exact mul_le_mul (hf.hb0 s hs) (hg.hb0 s hs) (norm_nonneg _) hf.hM0
  hb1 := fun s hs => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (hf.hb1 s hs) (hg.hb0 s hs) (norm_nonneg _) hf.hM1
    · rw [norm_mul]; exact mul_le_mul (hf.hb0 s hs) (hg.hb1 s hs) (norm_nonneg _) hf.hM0
  hb2 := fun s hs => by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have h1 : ‖hf.f'' s * g s‖ ≤ hf.M2 * hg.M0 := by rw [norm_mul]; exact mul_le_mul (hf.hb2 s hs) (hg.hb0 s hs) (norm_nonneg _) hf.hM2
    have h2 : ‖2 * hf.f' s * hg.f' s‖ ≤ 2 * hf.M1 * hg.M1 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf.hb1 s hs) (by norm_num)) (hg.hb1 s hs) (norm_nonneg _) (by have := hf.hM1; positivity)).trans_eq (by ring)
    have h3 : ‖f s * hg.f'' s‖ ≤ hf.M0 * hg.M2 := by rw [norm_mul]; exact mul_le_mul (hf.hb0 s hs) (hg.hb2 s hs) (norm_nonneg _) hf.hM0
    linarith
  hl0 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    have hrew : f s * g s - f 0 * g 0 = (f s - f 0) * g s + f 0 * (g s - g 0) := by ring
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(f s - f 0) * g s‖ ≤ hf.L0 * hg.M0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hl0 s hs) (hg.hb0 s hs) (norm_nonneg _) (mul_nonneg hf.hL0 (abs_nonneg _))).trans_eq (by ring)
    have h2 : ‖f 0 * (g s - g 0)‖ ≤ hf.M0 * hg.L0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hb0 0 h0) (hg.hl0 s hs) (norm_nonneg _) hf.hM0).trans_eq (by ring)
    linarith
  hl1 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    have hrew : (hf.f' s * g s + f s * hg.f' s) - (hf.f' 0 * g 0 + f 0 * hg.f' 0) =
        ((hf.f' s - hf.f' 0) * g s + hf.f' 0 * (g s - g 0)) +
        ((f s - f 0) * hg.f' s + f 0 * (hg.f' s - hg.f' 0)) := by ring
    rw [hrew]
    have h1 : ‖(hf.f' s - hf.f' 0) * g s‖ ≤ hf.L1 * hg.M0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hl1 s hs) (hg.hb0 s hs) (norm_nonneg _) (mul_nonneg hf.hL1 (abs_nonneg _))).trans_eq (by ring)
    have h2 : ‖hf.f' 0 * (g s - g 0)‖ ≤ hf.M1 * hg.L0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hb1 0 h0) (hg.hl0 s hs) (norm_nonneg _) hf.hM1).trans_eq (by ring)
    have h3 : ‖(f s - f 0) * hg.f' s‖ ≤ hf.L0 * hg.M1 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hl0 s hs) (hg.hb1 s hs) (norm_nonneg _) (mul_nonneg hf.hL0 (abs_nonneg _))).trans_eq (by ring)
    have h4 : ‖f 0 * (hg.f' s - hg.f' 0)‖ ≤ hf.M0 * hg.L1 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hb0 0 h0) (hg.hl1 s hs) (norm_nonneg _) hf.hM0).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans (by linarith)
  hl2 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    have hrew : (hf.f'' s * g s + 2 * hf.f' s * hg.f' s + f s * hg.f'' s) -
          (hf.f'' 0 * g 0 + 2 * hf.f' 0 * hg.f' 0 + f 0 * hg.f'' 0) =
        ((hf.f'' s - hf.f'' 0) * g s + hf.f'' 0 * (g s - g 0)) +
        (2 * ((hf.f' s - hf.f' 0) * hg.f' s) + 2 * (hf.f' 0 * (hg.f' s - hg.f' 0))) +
        ((f s - f 0) * hg.f'' s + f 0 * (hg.f'' s - hg.f'' 0)) := by ring
    rw [hrew]
    have h1 : ‖(hf.f'' s - hf.f'' 0) * g s‖ ≤ hf.L2 * hg.M0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hl2 s hs) (hg.hb0 s hs) (norm_nonneg _) (mul_nonneg hf.hL2 (abs_nonneg _))).trans_eq (by ring)
    have h2 : ‖hf.f'' 0 * (g s - g 0)‖ ≤ hf.M2 * hg.L0 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hb2 0 h0) (hg.hl0 s hs) (norm_nonneg _) hf.hM2).trans_eq (by ring)
    have h3 : ‖2 * ((hf.f' s - hf.f' 0) * hg.f' s)‖ ≤ 2 * (hf.L1 * hg.M1) * |s| := by
      rw [norm_mul, Complex.norm_ofNat, norm_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hf.hl1 s hs) (hg.hb1 s hs) (norm_nonneg _) (mul_nonneg hf.hL1 (abs_nonneg _))) (by norm_num)).trans_eq (by ring)
    have h4 : ‖2 * (hf.f' 0 * (hg.f' s - hg.f' 0))‖ ≤ 2 * (hf.M1 * hg.L1) * |s| := by
      rw [norm_mul, Complex.norm_ofNat, norm_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hf.hb1 0 h0) (hg.hl1 s hs) (norm_nonneg _) hf.hM1) (by norm_num)).trans_eq (by ring)
    have h5 : ‖(f s - f 0) * hg.f'' s‖ ≤ hf.L0 * hg.M2 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hl0 s hs) (hg.hb2 s hs) (norm_nonneg _) (mul_nonneg hf.hL0 (abs_nonneg _))).trans_eq (by ring)
    have h6 : ‖f 0 * (hg.f'' s - hg.f'' 0)‖ ≤ hf.M0 * hg.L2 * |s| := by
      rw [norm_mul]; exact (mul_le_mul (hf.hb0 0 h0) (hg.hl2 s hs) (norm_nonneg _) hf.hM0).trans_eq (by ring)
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))) (norm_add_le _ _))).trans ?_
    linarith

def weaken {t : ℝ} {f : ℝ → ℂ} (hf : HasDeriv2Lip t f) {C : ℝ} (hC : 0 ≤ C)
    (h0 : hf.M0 ≤ C) (h1 : hf.M1 ≤ C) (h2 : hf.M2 ≤ C)
    (h3 : hf.L0 ≤ C) (h4 : hf.L1 ≤ C) (h5 : hf.L2 ≤ C) : HasDeriv2Lip t f where
  f' := hf.f'
  f'' := hf.f''
  M0 := C; M1 := C; M2 := C; L0 := C; L1 := C; L2 := C
  hM0 := hC; hM1 := hC; hM2 := hC; hL0 := hC; hL1 := hC; hL2 := hC
  hd1 := hf.hd1
  hd2 := hf.hd2
  hb0 := fun s hs => (hf.hb0 s hs).trans h0
  hb1 := fun s hs => (hf.hb1 s hs).trans h1
  hb2 := fun s hs => (hf.hb2 s hs).trans h2
  hl0 := fun s hs => (hf.hl0 s hs).trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  hl1 := fun s hs => (hf.hl1 s hs).trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  hl2 := fun s hs => (hf.hl2 s hs).trans (mul_le_mul_of_nonneg_right h5 (abs_nonneg _))

def mulWeak {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℂ} (hf : HasDeriv2Lip t f) (hg : HasDeriv2Lip t g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f1 : hf.M0 ≤ A) (f2 : hf.M1 ≤ A) (f3 : hf.M2 ≤ A)
    (f4 : hf.L0 ≤ A) (f5 : hf.L1 ≤ A) (f6 : hf.L2 ≤ A)
    (g1 : hg.M0 ≤ B) (g2 : hg.M1 ≤ B) (g3 : hg.M2 ≤ B)
    (g4 : hg.L0 ≤ B) (g5 : hg.L1 ≤ B) (g6 : hg.L2 ≤ B) :
    HasDeriv2Lip t (fun s => f s * g s) :=
  (hf.mul ht hg).weaken (C := 8 * A * B) (by positivity)
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h := mul_le_mul f1 g1 hg.hM0 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h, hAB])
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h1 := mul_le_mul f2 g1 hg.hM0 hA; have h2 := mul_le_mul f1 g2 hg.hM1 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h1, h2, hAB])
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h1 := mul_le_mul f3 g1 hg.hM0 hA; have h2 := mul_le_mul f2 g2 hg.hM1 hA
      have h3 := mul_le_mul f1 g3 hg.hM2 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h1, h2, h3, hAB])
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h1 := mul_le_mul f4 g1 hg.hM0 hA; have h2 := mul_le_mul f1 g4 hg.hL0 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h1, h2, hAB])
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h1 := mul_le_mul f5 g1 hg.hM0 hA; have h2 := mul_le_mul f2 g4 hg.hL0 hA
      have h3 := mul_le_mul f4 g2 hg.hM1 hA; have h4 := mul_le_mul f1 g5 hg.hL1 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h1, h2, h3, h4, hAB])
    (by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have h1 := mul_le_mul f6 g1 hg.hM0 hA; have h2 := mul_le_mul f3 g4 hg.hL0 hA
      have h3 := mul_le_mul f5 g2 hg.hM1 hA; have h4 := mul_le_mul f2 g5 hg.hL1 hA
      have h5 := mul_le_mul f4 g3 hg.hM2 hA; have h6 := mul_le_mul f1 g6 hg.hL2 hA
      dsimp only [HasDeriv2Lip.mul]; linarith only [h1, h2, h3, h4, h5, h6, hAB])

/-- `s ↦ (√(a₀ + 2 b₀ s + c₀ s²))⁻¹` on `[-t, t]` (`0 ≤ t ≤ 1`) when `q(s) ≥ 1/2` and `|b₀|, |c₀| ≤ K`. -/
def invSqrt_quad {t a₀ b₀ c₀ K : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK : 0 ≤ K)
    (hb : |b₀| ≤ K) (hc : |c₀| ≤ K)
    (hq : ∀ s ∈ Set.Icc (-t) t, (1 / 2 : ℝ) ≤ a₀ + 2 * b₀ * s + c₀ * s ^ 2) :
    HasDeriv2Lip t (fun s : ℝ => (((Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ : ℝ) : ℂ)) where
  f' := fun s => (((-(Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * s) : ℝ) : ℂ))
  f'' := fun s => (((3 * (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * s) ^ 2 -
      (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 * c₀ : ℝ) : ℂ))
  M0 := 2
  M1 := 16 * K
  M2 := 384 * K ^ 2 + 8 * K
  L0 := 16 * K
  L1 := 384 * K ^ 2 + 8 * K
  L2 := 15360 * K ^ 3 + 576 * K ^ 2
  hM0 := by norm_num
  hM1 := by positivity
  hM2 := by positivity
  hL0 := by positivity
  hL1 := by positivity
  hL2 := by positivity
  hd1 := fun s hs => by
    have hqs : 0 < a₀ + 2 * b₀ * s + c₀ * s ^ 2 := by linarith [hq s hs]
    have hsq : 0 < Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) := Real.sqrt_pos.mpr hqs
    have hd_q : HasDerivAt (fun x : ℝ => a₀ + 2 * b₀ * x + c₀ * x ^ 2) (2 * b₀ + c₀ * (2 * s)) s := by
      have h1 := (hasDerivAt_const s a₀).add ((hasDerivAt_id s).const_mul (2 * b₀))
      have h2 := (hasDerivAt_pow 2 s).const_mul c₀
      simpa using h1.add h2
    have hd_r : HasDerivAt (fun x : ℝ => (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹)
        (-(Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * s)) s := by
      have hc1 := ((Real.hasDerivAt_sqrt hqs.ne').inv hsq.ne').comp s hd_q
      refine hc1.congr_deriv ?_
      have hsq2 : Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) ^ 2 = a₀ + 2 * b₀ * s + c₀ * s ^ 2 := Real.sq_sqrt hqs.le
      field_simp [hsq.ne']
    exact hd_r.ofReal_comp
  hd2 := fun s hs => by
    have hqs : 0 < a₀ + 2 * b₀ * s + c₀ * s ^ 2 := by linarith [hq s hs]
    have hsq : 0 < Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) := Real.sqrt_pos.mpr hqs
    have hd_q : HasDerivAt (fun x : ℝ => a₀ + 2 * b₀ * x + c₀ * x ^ 2) (2 * b₀ + c₀ * (2 * s)) s := by
      have h1 := (hasDerivAt_const s a₀).add ((hasDerivAt_id s).const_mul (2 * b₀))
      have h2 := (hasDerivAt_pow 2 s).const_mul c₀
      simpa using h1.add h2
    have hd_g : HasDerivAt (fun x : ℝ => (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹)
        (-(Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * s)) s := by
      have hc1 := ((Real.hasDerivAt_sqrt hqs.ne').inv hsq.ne').comp s hd_q
      refine hc1.congr_deriv ?_
      have hsq2 : Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) ^ 2 = a₀ + 2 * b₀ * s + c₀ * s ^ 2 := Real.sq_sqrt hqs.le
      field_simp [hsq.ne']
    have hd_lin : HasDerivAt (fun x : ℝ => b₀ + c₀ * x) c₀ s := by
      simpa only [zero_add, mul_one] using (hasDerivAt_const s b₀).add ((hasDerivAt_id s).const_mul c₀)
    have hd_r : HasDerivAt (fun x : ℝ => -(Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * x))
        (3 * (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * s) ^ 2 -
          (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 * c₀) s := by
      have h1 := ((hasDerivAt_pow 3 _).comp s hd_g).neg.mul hd_lin
      refine h1.congr_deriv ?_; norm_num; ring
    exact hd_r.ofReal_comp
  hb0 := fun s hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith [hq s hs])]; linarith [hq s hs]
    calc (Real.sqrt _)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
      _ = 2 := by norm_num
  hb1 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith [hq s hs])]; linarith [hq s hs]
    have hg : (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ≤ 2 := by
      calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 2 := by norm_num
    have hlin : |b₀ + c₀ * s| ≤ 2 * K := by
      have habs : |s| ≤ 1 := (abs_le.mpr hs).trans ht1
      calc |b₀ + c₀ * s| ≤ |b₀| + |c₀| * |s| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ K + K * 1 := by gcongr
        _ = 2 * K := by ring
    have hg3 : (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 ≤ 8 := by
      calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 3
        _ = 8 := by norm_num
    exact (mul_le_mul hg3 hlin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  hb2 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith [hq s hs])]; linarith [hq s hs]
    have hg : (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ≤ 2 := by
      calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 2 := by norm_num
    have hg3 : (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 3 ≤ 8 := by
      calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 3
        _ = 8 := by norm_num
    have hg5 : (Real.sqrt (a₀ + 2 * b₀ * s + c₀ * s ^ 2))⁻¹ ^ 5 ≤ 32 := by
      calc _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 5
        _ = 32 := by norm_num
    have hlin : |b₀ + c₀ * s| ≤ 2 * K := by
      have habs : |s| ≤ 1 := (abs_le.mpr hs).trans ht1
      calc |b₀ + c₀ * s| ≤ |b₀| + |c₀| * |s| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ K + K * 1 := by gcongr
        _ = 2 * K := by ring
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_pow]
      have hsq_lin : |b₀ + c₀ * s| ^ 2 ≤ 4 * K ^ 2 := by
        calc _ ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlin 2
          _ = 4 * K ^ 2 := by ring
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hg5 (by norm_num)) hsq_lin (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    · rw [abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul hg3 hc (abs_nonneg _) (by norm_num)
  hl0 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => (((Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ : ℝ) : ℂ))
      (f' := fun x : ℝ => (((-(Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * x) : ℝ) : ℂ)))
      (s := Set.Icc (-t) t) (x := 0) (y := s) (C := 16 * K)
      (fun u hu => by
        have hqs : 0 < a₀ + 2 * b₀ * u + c₀ * u ^ 2 := by linarith [hq u hu]
        have hsq : 0 < Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := Real.sqrt_pos.mpr hqs
        have hd_q : HasDerivAt (fun x : ℝ => a₀ + 2 * b₀ * x + c₀ * x ^ 2) (2 * b₀ + c₀ * (2 * u)) u := by
          simpa using ((hasDerivAt_const u a₀).add ((hasDerivAt_id u).const_mul (2 * b₀))).add ((hasDerivAt_pow 2 u).const_mul c₀)
        have hd_r : HasDerivAt (fun x : ℝ => (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹)
            (-(Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * u)) u := by
          have hc1 := ((Real.hasDerivAt_sqrt hqs.ne').inv hsq.ne').comp u hd_q
          refine hc1.congr_deriv ?_
          have hsq2 : Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) ^ 2 = a₀ + 2 * b₀ * u + c₀ * u ^ 2 := Real.sq_sqrt hqs.le
          field_simp [hsq.ne']
        exact hd_r.ofReal_comp.hasDerivWithinAt)
      (fun u hu => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith [hq u hu])]; linarith [hq u hu]
        have hg : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ≤ 2 := by
          calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
            _ = 2 := by norm_num
        have hlin : |b₀ + c₀ * u| ≤ 2 * K := by
          have habs : |u| ≤ 1 := (abs_le.mpr hu).trans ht1
          calc |b₀ + c₀ * u| ≤ |b₀| + |c₀| * |u| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
            _ ≤ K + K * 1 := by gcongr
            _ = 2 * K := by ring
        have hg3 : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 ≤ 8 := by
          calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 3
            _ = 8 := by norm_num
        exact (mul_le_mul hg3 hlin (abs_nonneg _) (by norm_num)).trans_eq (by ring))
      (convex_Icc (-t) t) h0 hs
    simpa [Real.norm_eq_abs] using hmv
  hl1 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => (((-(Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * x) : ℝ) : ℂ)))
      (f' := fun x : ℝ => (((3 * (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * x) ^ 2 -
          (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * c₀ : ℝ) : ℂ)))
      (s := Set.Icc (-t) t) (x := 0) (y := s) (C := 384 * K ^ 2 + 8 * K)
      (fun u hu => by
        have hqs : 0 < a₀ + 2 * b₀ * u + c₀ * u ^ 2 := by linarith [hq u hu]
        have hsq : 0 < Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := Real.sqrt_pos.mpr hqs
        have hd_q : HasDerivAt (fun x : ℝ => a₀ + 2 * b₀ * x + c₀ * x ^ 2) (2 * b₀ + c₀ * (2 * u)) u := by
          simpa using ((hasDerivAt_const u a₀).add ((hasDerivAt_id u).const_mul (2 * b₀))).add ((hasDerivAt_pow 2 u).const_mul c₀)
        have hd_g : HasDerivAt (fun x : ℝ => (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹)
            (-(Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * u)) u := by
          have hc1 := ((Real.hasDerivAt_sqrt hqs.ne').inv hsq.ne').comp u hd_q
          refine hc1.congr_deriv ?_
          have hsq2 : Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) ^ 2 = a₀ + 2 * b₀ * u + c₀ * u ^ 2 := Real.sq_sqrt hqs.le
          field_simp [hsq.ne']
        have hd_lin : HasDerivAt (fun x : ℝ => b₀ + c₀ * x) c₀ u := by
          simpa only [zero_add, mul_one] using (hasDerivAt_const u b₀).add ((hasDerivAt_id u).const_mul c₀)
        have hd_r : HasDerivAt (fun x : ℝ => -(Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * x))
            (3 * (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * u) ^ 2 -
              (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 * c₀) u := by
          exact (((hasDerivAt_pow 3 _).comp u hd_g).neg.mul hd_lin).congr_deriv (by norm_num; ring)
        exact hd_r.ofReal_comp.hasDerivWithinAt)
      (fun u hu => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith [hq u hu])]; linarith [hq u hu]
        have hg : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ≤ 2 := by
          calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
            _ = 2 := by norm_num
        have hg3 : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 ≤ 8 := by
          calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 3
            _ = 8 := by norm_num
        have hg5 : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 5 ≤ 32 := by
          calc _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 5
            _ = 32 := by norm_num
        have hlin : |b₀ + c₀ * u| ≤ 2 * K := by
          have habs : |u| ≤ 1 := (abs_le.mpr hu).trans ht1
          calc |b₀ + c₀ * u| ≤ |b₀| + |c₀| * |u| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
            _ ≤ K + K * 1 := by gcongr
            _ = 2 * K := by ring
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_pow]
          have hsq_lin : |b₀ + c₀ * u| ^ 2 ≤ 4 * K ^ 2 := by
            calc _ ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlin 2
              _ = 4 * K ^ 2 := by ring
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hg5 (by norm_num)) hsq_lin (sq_nonneg _) (by norm_num)).trans_eq (by ring)
        · rw [abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact mul_le_mul hg3 hc (abs_nonneg _) (by norm_num))
      (convex_Icc (-t) t) h0 hs
    simpa [Real.norm_eq_abs] using hmv
  hl2 := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc (-t) t := ⟨by linarith, ht⟩
    -- 3rd derivative of `(q(x))^{-1/2}` is `-15 g^7 (b₀ + c₀ x)^3 + 9 g^5 (b₀ + c₀ x) c₀`, bounded by `15360 K^3 + 1152 K^2`!
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => (((3 * (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * x) ^ 2 -
          (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 3 * c₀ : ℝ) : ℂ)))
      (f' := fun x : ℝ => (((-15 * (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 7 * (b₀ + c₀ * x) ^ 3 +
          9 * (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹ ^ 5 * (b₀ + c₀ * x) * c₀ : ℝ) : ℂ)))
      (s := Set.Icc (-t) t) (x := 0) (y := s) (C := 15360 * K ^ 3 + 576 * K ^ 2)
      (fun u hu => by
        have hqs : 0 < a₀ + 2 * b₀ * u + c₀ * u ^ 2 := by linarith [hq u hu]
        have hsq : 0 < Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := Real.sqrt_pos.mpr hqs
        have hd_q : HasDerivAt (fun x : ℝ => a₀ + 2 * b₀ * x + c₀ * x ^ 2) (2 * b₀ + c₀ * (2 * u)) u := by
          simpa using ((hasDerivAt_const u a₀).add ((hasDerivAt_id u).const_mul (2 * b₀))).add ((hasDerivAt_pow 2 u).const_mul c₀)
        have hd_g : HasDerivAt (fun x : ℝ => (Real.sqrt (a₀ + 2 * b₀ * x + c₀ * x ^ 2))⁻¹)
            (-(Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 3 * (b₀ + c₀ * u)) u := by
          have hc1 := ((Real.hasDerivAt_sqrt hqs.ne').inv hsq.ne').comp u hd_q
          refine hc1.congr_deriv ?_
          have hsq2 : Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) ^ 2 = a₀ + 2 * b₀ * u + c₀ * u ^ 2 := Real.sq_sqrt hqs.le
          field_simp [hsq.ne']
        have hd_lin : HasDerivAt (fun x : ℝ => b₀ + c₀ * x) c₀ u := by
          simpa only [zero_add, mul_one] using (hasDerivAt_const u b₀).add ((hasDerivAt_id u).const_mul c₀)
        have h1 := (((hasDerivAt_pow 5 _).comp u hd_g).const_mul 3).mul ((hasDerivAt_pow 2 _).comp u hd_lin)
        have h2 := ((hasDerivAt_pow 3 _).comp u hd_g).mul_const c₀
        exact ((h1.sub h2).congr_deriv (by norm_num; ring)).ofReal_comp.hasDerivWithinAt)
      (fun u hu => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by linarith [hq u hu])]; linarith [hq u hu]
        have hg : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ≤ 2 := by
          calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
            _ = 2 := by norm_num
        have hg5 : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 5 ≤ 32 := by
          calc _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 5
            _ = 32 := by norm_num
        have hg7 : (Real.sqrt (a₀ + 2 * b₀ * u + c₀ * u ^ 2))⁻¹ ^ 7 ≤ 128 := by
          calc _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hg 7
            _ = 128 := by norm_num
        have hlin : |b₀ + c₀ * u| ≤ 2 * K := by
          have habs : |u| ≤ 1 := (abs_le.mpr hu).trans ht1
          calc |b₀ + c₀ * u| ≤ |b₀| + |c₀| * |u| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
            _ ≤ K + K * 1 := by gcongr
            _ = 2 * K := by ring
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_pow,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_pow]
          have h3 : |b₀ + c₀ * u| ^ 3 ≤ 8 * K ^ 3 := by
            calc _ ≤ (2 * K) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hlin 3
              _ = 8 * K ^ 3 := by ring
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hg7 (by norm_num)) h3 (pow_nonneg (abs_nonneg _) 3) (by norm_num)).trans_eq (by ring)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_pow,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg5 (by norm_num)) hlin (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by positivity)).trans_eq (by ring))
      (convex_Icc (-t) t) h0 hs
    simpa [Real.norm_eq_abs] using hmv

def finsetSum {ι : Type*} (S : Finset ι) {t : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, HasDeriv2Lip t (f i)) :
    HasDeriv2Lip t (fun s => ∑ i ∈ S, f i s) where
  f' := fun s => ∑ i ∈ S.attach, (hf i.1 i.2).f' s
  f'' := fun s => ∑ i ∈ S.attach, (hf i.1 i.2).f'' s
  M0 := ∑ i ∈ S.attach, (hf i.1 i.2).M0
  M1 := ∑ i ∈ S.attach, (hf i.1 i.2).M1
  M2 := ∑ i ∈ S.attach, (hf i.1 i.2).M2
  L0 := ∑ i ∈ S.attach, (hf i.1 i.2).L0
  L1 := ∑ i ∈ S.attach, (hf i.1 i.2).L1
  L2 := ∑ i ∈ S.attach, (hf i.1 i.2).L2
  hM0 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hM0
  hM1 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hM1
  hM2 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hM2
  hL0 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hL0
  hL1 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hL1
  hL2 := Finset.sum_nonneg fun i _ => (hf i.1 i.2).hL2
  hd1 := fun s hs => by
    have hrew : (fun x => ∑ i ∈ S, f i x) = fun x => ∑ i ∈ S.attach, f i.1 x := funext fun x =>
      (Finset.sum_attach S (fun i => f i x)).symm
    rw [hrew]; exact HasDerivAt.fun_sum (u := S.attach) fun i _ => (hf i.1 i.2).hd1 s hs
  hd2 := fun s hs => HasDerivAt.fun_sum (u := S.attach) fun i _ => (hf i.1 i.2).hd2 s hs
  hb0 := fun s hs => by
    rw [← Finset.sum_attach S (fun i => f i s)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hb0 s hs)
  hb1 := fun s hs => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hb1 s hs)
  hb2 := fun s hs => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hb2 s hs)
  hl0 := fun s hs => by
    rw [← Finset.sum_attach S (fun i => f i s), ← Finset.sum_attach S (fun i => f i 0),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hl0 s hs)
  hl1 := fun s hs => by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hl1 s hs)
  hl2 := fun s hs => by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hf i.1 i.2).hl2 s hs)

def congr {t : ℝ} {f g : ℝ → ℂ} (h : f = g) (d : HasDeriv2Lip t f) : HasDeriv2Lip t g where
  f' := d.f'
  f'' := d.f''
  M0 := d.M0; M1 := d.M1; M2 := d.M2
  L0 := d.L0; L1 := d.L1; L2 := d.L2
  hM0 := d.hM0; hM1 := d.hM1; hM2 := d.hM2
  hL0 := d.hL0; hL1 := d.hL1; hL2 := d.hL2
  hd1 := fun s hs => h ▸ d.hd1 s hs
  hd2 := d.hd2
  hb0 := fun s hs => h ▸ d.hb0 s hs
  hb1 := d.hb1
  hb2 := d.hb2
  hl0 := fun s hs => h ▸ d.hl0 s hs
  hl1 := d.hl1
  hl2 := d.hl2

end HasDeriv2Lip

set_option maxHeartbeats 2400000 in
/-- Explicit `D^{o(1)}` 2nd-derivative Lipschitz ceiling along any unit line for `modelFourCycleFlat`. -/
theorem modelFourCycleFlat_deriv2_lipschitz_line {lam : ℝ} (hl : 0 < lam)
    {M_A M_G : ℝ} (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_G) :
    ∃ C_mod : ℝ, 0 ≤ C_mod ∧
      ∀ {J₀ J s h : ℕ} (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
        {M_geo t : ℝ} (_hMgeo : 0 ≤ M_geo) (ht : 0 < t) (ht1 : t ≤ 1)
        (_hA_bd : ∀ u v (x : HsHead s h), ‖flatA hl (s := s) (h := h) hJ p m u v x‖ ≤ M_A * ‖x‖)
        (_hG_bd : ∀ u v (x y : HsHead s h), |flatGammaSymm hl (s := s) (h := h) hJ p m u v x y| ≤ M_G * ‖x‖ * ‖y‖)
        (_hgeo_bd : ∀ (b₁ b₂ b₃ b₄ : Bool) u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄,
          ‖geodesicWordMeanFlatProbPred p m (fun _ => True)
            (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄)‖ ≤ M_geo)
        {ξ v : HsHead s h} (_hξ : ‖ξ‖ ≤ 1) (_hv : ‖v‖ ≤ 1)
        (_hpos_line : ∀ u w, ∀ r ∈ Set.Icc (-t) t,
          (1 / 2 : ℝ) ≤ 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u w (ξ + r • v) (ξ + r • v)),
        ∃ (f' f'' : ℝ → HsHead s h),
          (∀ r ∈ Set.Icc (-t) t,
            HasDerivAt (fun x : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + x • v)) (f' r) r ∧
            HasDerivAt f' (f'' r) r) ∧
          f'' 0 = fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ p m)) ξ v v ∧
          (∀ r ∈ Set.Icc (-t) t,
            ‖f'' r - f'' 0‖ ≤ C_mod * M_geo * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r|) := by
  let K_C : ℝ := M_G + M_A ^ 2
  have hKC : 0 ≤ K_C := by dsimp only [K_C]; positivity
  let C_dr : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
  have hCdr : 0 ≤ C_dr := by dsimp only [C_dr]; positivity
  let B_inv : ℝ := 15360 * K_C ^ 3 + 1152 * K_C ^ 2 + 384 * K_C ^ 2 + 24 * K_C + 2
  have hBinv_nn : 0 ≤ B_inv := by dsimp only [B_inv]; positivity
  let B_wt0 : ℝ := 16 * B_inv * (1 + 2 * M_A + 2 * C_dr) + 1
  have hBwt0_nn : 0 ≤ B_wt0 := by dsimp only [B_wt0]; positivity
  refine ⟨8192 * C_dr * B_wt0 ^ 4, by positivity, ?_⟩
  intro J₀ J s h hJ p m M_geo t hMgeo ht ht1 hA_bd hG_bd hgeo_bd ξ v hξ hv hpos_line
  let sd := flatSymData hl (s := s) (h := h) hJ p m
  have hC_sym : ∀ u w (x y : HsHead s h), |symC sd u w x y| ≤ K_C * ‖x‖ * ‖y‖ := fun u w x y => by
    change |flatGammaSymm hl hJ p m u w x y - (star (flatA hl hJ p m u w x) * flatA hl hJ p m u w y).re| ≤ _
    have h1 := hG_bd u w x y
    have h2 : |(star (flatA hl hJ p m u w x) * flatA hl hJ p m u w y).re| ≤ M_A ^ 2 * ‖x‖ * ‖y‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hA_bd u w x) (hA_bd u w y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [K_C]; ring))
  -- `HasDeriv2Lip` for `r ↦ ((symInvSqrt sd u w (ξ + r • v) : ℝ) : ℂ)` (term-mode via `.congr` so `M0..L2` reduce by `rfl`!)
  have hinv_eq : ∀ u w : Fin J₀ × Fin J,
      (fun r : ℝ => (((Real.sqrt ((1 + symC sd u w ξ ξ) + 2 * (symC sd u w ξ v) * r + (symC sd u w v v) * r ^ 2))⁻¹ : ℝ) : ℂ)) =
      (fun r : ℝ => ((symInvSqrt sd u w (ξ + r • v) : ℝ) : ℂ)) := fun u w => funext fun r => by
    unfold symInvSqrt
    have hq_eq : 1 + symC sd u w (ξ + r • v) (ξ + r • v) =
        (1 + symC sd u w ξ ξ) + 2 * (symC sd u w ξ v) * r + (symC sd u w v v) * r ^ 2 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, symC_symm sd u w v ξ]
      ring
    rw [hq_eq]
  have hb_le : ∀ u w, |symC sd u w ξ v| ≤ K_C := fun u w => (hC_sym u w ξ v).trans (by
    calc K_C * ‖ξ‖ * ‖v‖ ≤ K_C * 1 * 1 := by gcongr
      _ = K_C := by ring)
  have hc_le : ∀ u w, |symC sd u w v v| ≤ K_C := fun u w => (hC_sym u w v v).trans (by
    calc K_C * ‖v‖ * ‖v‖ ≤ K_C * 1 * 1 := by gcongr
      _ = K_C := by ring)
  have hq_lo : ∀ u w, ∀ r ∈ Set.Icc (-t) t,
      (1 / 2 : ℝ) ≤ (1 + symC sd u w ξ ξ) + 2 * (symC sd u w ξ v) * r + (symC sd u w v v) * r ^ 2 := fun u w r hr => by
    have hq_eq : 1 + symC sd u w (ξ + r • v) (ξ + r • v) =
        (1 + symC sd u w ξ ξ) + 2 * (symC sd u w ξ v) * r + (symC sd u w v v) * r ^ 2 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, symC_symm sd u w v ξ]
      ring
    rw [← hq_eq]; exact hpos_line u w r hr
  let hinv_dl (u w : Fin J₀ × Fin J) :
      HasDeriv2Lip t (fun r : ℝ => ((symInvSqrt sd u w (ξ + r • v) : ℝ) : ℂ)) :=
    (HasDeriv2Lip.invSqrt_quad ht.le ht1 hKC (hb_le u w) (hc_le u w) (hq_lo u w)).congr (hinv_eq u w)
  have hα_lin : ∀ u w : Fin J₀ × Fin J,
      (fun r : ℝ => (1 - sd.A u w ξ) + (r : ℂ) * (-sd.A u w v)) =
      (fun r : ℝ => (1 : ℂ) - sd.A u w (ξ + r • v)) := fun u w => funext fun r => by
    rw [map_add, map_smul, Complex.real_smul]; ring
  have hα_pos : ∀ {u w : Fin J₀ × Fin J}, sd.mask u w →
      (fun r : ℝ => ((symInvSqrt sd u w (ξ + r • v) : ℝ) : ℂ) * ((1 : ℂ) - sd.A u w (ξ + r • v))) =
      (fun r : ℝ => symAlpha sd (ξ + r • v) u w) := fun hc => funext fun r => by
    unfold symAlpha; rw [if_pos hc]
  have hα_neg : ∀ {u w : Fin J₀ × Fin J}, ¬ sd.mask u w →
      (fun _ : ℝ => (1 : ℂ)) = (fun r : ℝ => symAlpha sd (ξ + r • v) u w) := fun hc => funext fun r => by
    unfold symAlpha; rw [if_neg hc]
  let hα_dl (u w : Fin J₀ × Fin J) : HasDeriv2Lip t (fun r : ℝ => symAlpha sd (ξ + r • v) u w) :=
    if hc : sd.mask u w then
      ((hinv_dl u w).mul ht.le ((HasDeriv2Lip.affine ht.le ht1 (1 - sd.A u w ξ) (-sd.A u w v)).congr (hα_lin u w))).congr (hα_pos hc)
    else
      (HasDeriv2Lip.const t 1).congr (hα_neg hc)
  have hβ_pos : ∀ {u w : Fin J₀ × Fin J}, sd.mask u w →
      (fun r : ℝ => ((symInvSqrt sd u w (ξ + r • v) : ℝ) : ℂ)) =
      (fun r : ℝ => symBeta sd (ξ + r • v) u w) := fun hc => funext fun r => by
    unfold symBeta; rw [if_pos hc]
  have hβ_neg : ∀ {u w : Fin J₀ × Fin J}, ¬ sd.mask u w →
      (fun _ : ℝ => (0 : ℂ)) = (fun r : ℝ => symBeta sd (ξ + r • v) u w) := fun hc => funext fun r => by
    unfold symBeta; rw [if_neg hc]
  let hβ_dl (u w : Fin J₀ × Fin J) : HasDeriv2Lip t (fun r : ℝ => symBeta sd (ξ + r • v) u w) :=
    if hc : sd.mask u w then
      (hinv_dl u w).congr (hβ_pos hc)
    else
      (HasDeriv2Lip.const t 0).congr (hβ_neg hc)
  have hdr_lin : ∀ (u w : Fin J₀ × Fin J) (aux : (Fin J₀ × Fin J) × (Fin J₀ × Fin J)),
      (fun r : ℝ => cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 w +
        (r : ℂ) * cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w) =
      (fun r : ℝ => cellDressedTensor hl hJ (ξ + r • v).toSub.val u aux.1 aux.2 w) := fun u w aux => funext fun r => by
    rw [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add,
      HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]
  let hwt_dl (b : Bool) (u w : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J) :
      HasDeriv2Lip t (fun r : ℝ => match b with
        | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u w aux
        | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u w aux) :=
    match b with
    | false => (hα_dl u w).congr rfl
    | true =>
      (((HasDeriv2Lip.const t (4 : ℂ)).mul ht.le (hβ_dl u w)).mul ht.le
        ((HasDeriv2Lip.affine ht.le ht1 (cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 w)
          (cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w)).congr (hdr_lin u w aux))).congr
        (funext fun r => by simp [edgeFactorWeight, mul_assoc])
  -- Uniform scalar bounds on `M0, M1, M2, L0, L1, L2` of `hwt_dl` (zero `▸` transport!)
  have hinv_bds : ∀ u w, (hinv_dl u w).M0 ≤ B_inv ∧ (hinv_dl u w).M1 ≤ B_inv ∧ (hinv_dl u w).M2 ≤ B_inv ∧
      (hinv_dl u w).L0 ≤ B_inv ∧ (hinv_dl u w).L1 ≤ B_inv ∧ (hinv_dl u w).L2 ≤ B_inv := fun u w => by
    dsimp only [hinv_dl, HasDeriv2Lip.congr, HasDeriv2Lip.invSqrt_quad, B_inv]
    have hk2 : 0 ≤ K_C ^ 2 := sq_nonneg K_C
    have hk3 : 0 ≤ K_C ^ 3 := pow_nonneg hKC 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hKC, hk2, hk3]
  have hwt_bds : ∀ (b : Bool) u w aux,
      (hwt_dl b u w aux).M0 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 ∧
      (hwt_dl b u w aux).M1 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 ∧
      (hwt_dl b u w aux).M2 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 ∧
      (hwt_dl b u w aux).L0 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 ∧
      (hwt_dl b u w aux).L1 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 ∧
      (hwt_dl b u w aux).L2 ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 := fun b u w aux => by
    have hh8 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ 8 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) h])
    have hi := hinv_bds u w
    cases b with
    | false =>
      dsimp only [hwt_dl, hα_dl]
      by_cases hc : sd.mask u w
      · simp only [dif_pos hc, HasDeriv2Lip.congr, HasDeriv2Lip.mul, HasDeriv2Lip.affine]
        have hAξ : ‖sd.A u w ξ‖ ≤ M_A := (hA_bd u w ξ).trans (mul_le_of_le_one_right hMA hξ)
        have hAv : ‖sd.A u w v‖ ≤ M_A := (hA_bd u w v).trans (mul_le_of_le_one_right hMA hv)
        have h1A : ‖(1 : ℂ) - sd.A u w ξ‖ ≤ 1 + M_A := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hAξ])
        have hm01 : ‖(1 : ℂ) - sd.A u w ξ‖ + ‖-sd.A u w v‖ ≤ 1 + 2 * M_A := by rw [norm_neg]; linarith only [h1A, hAv]
        have hn : ‖-sd.A u w v‖ ≤ M_A := by rw [norm_neg]; exact hAv
        have hnn_S : 0 ≤ B_inv * (1 + 2 * M_A) := by positivity
        have hM01 : ∀ x : ℝ, 0 ≤ x → x ≤ B_inv → x * (‖(1 : ℂ) - sd.A u w ξ‖ + ‖-sd.A u w v‖) ≤ B_inv * (1 + 2 * M_A) :=
          fun x _ hxB => mul_le_mul hxB hm01 (by positivity) hBinv_nn
        have hM1' : ∀ x : ℝ, 0 ≤ x → x ≤ B_inv → x * ‖-sd.A u w v‖ ≤ B_inv * (1 + 2 * M_A) :=
          fun x _ hxB => mul_le_mul hxB (hn.trans (by linarith only [hMA])) (norm_nonneg _) hBinv_nn
        have hBB : 16 * B_inv * (1 + 2 * M_A) ≤ B_wt0 := by
          have hc : 0 ≤ 32 * B_inv * C_dr := by positivity
          have heq : B_wt0 = 16 * B_inv * (1 + 2 * M_A) + 32 * B_inv * C_dr + 1 := by dsimp only [B_wt0]; ring
          linarith only [heq, hc]
        have hb0 := hM01 _ (hinv_dl u w).hM0 hi.1
        have hb1 := hM01 _ (hinv_dl u w).hM1 hi.2.1
        have hb2 := hM01 _ (hinv_dl u w).hM2 hi.2.2.1
        have hb3 := hM01 _ (hinv_dl u w).hL0 hi.2.2.2.1
        have hb4 := hM01 _ (hinv_dl u w).hL1 hi.2.2.2.2.1
        have hb5 := hM01 _ (hinv_dl u w).hL2 hi.2.2.2.2.2
        have hc0 := hM1' _ (hinv_dl u w).hM0 hi.1
        have hc1 := hM1' _ (hinv_dl u w).hM1 hi.2.1
        have hc2 := hM1' _ (hinv_dl u w).hM2 hi.2.2.1
        have hc3 := hM1' _ (hinv_dl u w).hL0 hi.2.2.2.1
        have hc4 := hM1' _ (hinv_dl u w).hL1 hi.2.2.2.2.1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          refine le_trans ?_ (le_mul_of_one_le_right hBwt0_nn hh8) <;>
          linarith only [hb0, hb1, hb2, hb3, hb4, hb5, hc0, hc1, hc2, hc3, hc4, hnn_S, hBB]
      · simp only [dif_neg hc, HasDeriv2Lip.congr, HasDeriv2Lip.const, norm_one]
        have h1B : (1 : ℝ) ≤ B_wt0 := by
          have hnn : 0 ≤ 16 * B_inv * (1 + 2 * M_A + 2 * C_dr) := by positivity
          dsimp only [B_wt0]; linarith only [hnn]
        exact ⟨h1B.trans (le_mul_of_one_le_right hBwt0_nn hh8), by positivity, by positivity,
          by positivity, by positivity, by positivity⟩
    | true =>
      have hξd : ‖cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 w‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 := by
        have h1 := norm_cellDressedTensor_le hl (s := s) hJ ξ.toSub.val u aux.1 aux.2 w
        have h2 : hsNorm s ξ.toSub.val ≤ 1 := hξ
        exact h1.trans (mul_le_of_le_one_right (by positivity) h2)
      have hvd : ‖cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 := by
        have h1 := norm_cellDressedTensor_le hl (s := s) hJ v.toSub.val u aux.1 aux.2 w
        have h2 : hsNorm s v.toSub.val ≤ 1 := hv
        exact h1.trans (mul_le_of_le_one_right (by positivity) h2)
      dsimp only [hwt_dl, hβ_dl]
      by_cases hc : sd.mask u w
      · simp only [dif_pos hc, HasDeriv2Lip.congr, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.affine]
        have h4 : ‖(4 : ℂ)‖ = 4 := Complex.norm_ofNat 4
        rw [h4]
        let S : ℝ := C_dr * ((h : ℝ) + 1) ^ 8
        have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
        have hξ_leS : ‖cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 w‖ ≤ S := hξd
        have hv_leS : ‖cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w‖ ≤ S := hvd
        have hM : ∀ x : ℝ, 0 ≤ x → x ≤ B_inv →
            x * (‖cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 w‖ +
              ‖cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w‖) ≤ 2 * B_inv * S := fun x hx0 hxB => by
          calc _ ≤ B_inv * (2 * S) := mul_le_mul hxB (by linarith only [hξ_leS, hv_leS]) (by positivity) hBinv_nn
            _ = 2 * B_inv * S := by ring
        have hM1 : ∀ x : ℝ, 0 ≤ x → x ≤ B_inv →
            x * ‖cellDressedTensor hl hJ v.toSub.val u aux.1 aux.2 w‖ ≤ B_inv * S := fun x hx0 hxB =>
          mul_le_mul hxB hv_leS (norm_nonneg _) hBinv_nn
        have hBS : 32 * B_inv * S ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 := by
          have h1 : 32 * B_inv * C_dr ≤ B_wt0 := by
            have ha : 0 ≤ 16 * B_inv * (1 + 2 * M_A) := by positivity
            have heq : B_wt0 = 16 * B_inv * (1 + 2 * M_A) + 32 * B_inv * C_dr + 1 := by dsimp only [B_wt0]; ring
            linarith only [heq, ha]
          calc 32 * B_inv * S = (32 * B_inv * C_dr) * ((h : ℝ) + 1) ^ 8 :=
                (show ∀ a b c : ℝ, 32 * a * (b * c) = (32 * a * b) * c by intros; ring)
                  B_inv C_dr (((h : ℝ) + 1) ^ 8)
            _ ≤ B_wt0 * ((h : ℝ) + 1) ^ 8 := mul_le_mul_of_nonneg_right h1 (by positivity)
        have hBS0 : 0 ≤ B_inv * S := mul_nonneg hBinv_nn hS_nn
        have hb0 := hM _ (hinv_dl u w).hM0 hi.1
        have hb1 := hM _ (hinv_dl u w).hM1 hi.2.1
        have hb2 := hM _ (hinv_dl u w).hM2 hi.2.2.1
        have hb3 := hM _ (hinv_dl u w).hL0 hi.2.2.2.1
        have hb4 := hM _ (hinv_dl u w).hL1 hi.2.2.2.2.1
        have hb5 := hM _ (hinv_dl u w).hL2 hi.2.2.2.2.2
        have hc0 := hM1 _ (hinv_dl u w).hM0 hi.1
        have hc1 := hM1 _ (hinv_dl u w).hM1 hi.2.1
        have hc2 := hM1 _ (hinv_dl u w).hL0 hi.2.2.2.1
        have hc3 := hM1 _ (hinv_dl u w).hL1 hi.2.2.2.2.1
        have hc4 := hM1 _ (hinv_dl u w).hM2 hi.2.2.1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · simp only [dif_neg hc, HasDeriv2Lip.congr, HasDeriv2Lip.mul, HasDeriv2Lip.const, norm_zero, mul_zero, zero_mul, add_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  -- Assemble 4-edge product `HasDeriv2Lip` for each coordinate `idx : HeadIdx4 h`!
  -- Each term in `evalFlatCoord4Pred` is `c_const * w4(r) * w3(r) * w2(r) * w1(r)` where
  -- `‖c_const‖ ≤ C_dr * ((h+1)^8) * M_geo`, and the total number of terms is `≤ 16 * K^12`!
  let Iterm := Σ b₁ : Bool, Σ b₂ : Bool, Σ b₃ : Bool, Σ b₄ : Bool,
    (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
    EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J
  let termFn (idx : HeadIdx4 h) (q : Iterm) (r : ℝ) : ℂ :=
    let ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := q
    (cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
      geodesicWordMeanFlatProbPred p m (fun _ => True)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄)) *
    ((match b₄ with | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u₀ u₃ a₄ | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u₀ u₃ a₄) *
     (match b₃ with | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u₃ u₂ a₃ | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u₃ u₂ a₃) *
     (match b₂ with | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u₂ u₁ a₂ | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u₂ u₁ a₂) *
     (match b₁ with | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u₁ u₀ a₁ | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u₁ u₀ a₁))
  -- Weakened per-edge `HasDeriv2Lip` so `.M0..L2` are all literally `Bw` (zero exponential term blowup!)
  let Bw : ℝ := B_wt0 * ((h : ℝ) + 1) ^ 8
  have hBw : 0 ≤ Bw := by dsimp only [Bw]; positivity
  let hwt_w (b : Bool) (u w : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J) :
      HasDeriv2Lip t (fun r : ℝ => match b with
        | false => edgeFactorWeight hl (h := h) hJ false (symAlpha sd (ξ + r • v)) 0 u w aux
        | true => edgeFactorWeight hl hJ true (symBeta sd (ξ + r • v)) (ξ + r • v).toSub.val u w aux) :=
    let hb := hwt_bds b u w aux
    (hwt_dl b u w aux).weaken hBw hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  have hpi_norm0 : ∀ (idx : HeadIdx4 h), hsNorm 0 (Pi.single idx (1 : ℂ)) = 1 := fun idx => by
    unfold hsNorm hsNormSq
    have hsum : (∑ k : HeadIdx4 h, stdWeight 0 k.val ^ 2 * ‖(Pi.single idx (1 : ℂ) : HeadIdx4 h → ℂ) k‖ ^ 2) =
        stdWeight 0 idx.val ^ 2 := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hsum, Real.sqrt_sq (stdWeight_pos 0 idx.val).le]
    unfold stdWeight; simp
  let hterm_dl : ∀ (idx : HeadIdx4 h) (q : Iterm), HasDeriv2Lip t (termFn idx q) := fun idx q =>
    match q with
    | ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ =>
      let d12 := (hwt_w b₄ u₀ u₃ a₄).mulWeak ht.le (hwt_w b₃ u₃ u₂ a₃) hBw hBw
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      have hB12 : 0 ≤ 8 * Bw * Bw := mul_nonneg (mul_nonneg (by norm_num) hBw) hBw
      let d123 := d12.mulWeak ht.le (hwt_w b₂ u₂ u₁ a₂) hB12 hBw
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      have hB123 : 0 ≤ 8 * (8 * Bw * Bw) * Bw := mul_nonneg (mul_nonneg (by norm_num) hB12) hBw
      let d1234 := d123.mulWeak ht.le (hwt_w b₁ u₁ u₀ a₁) hB123 hBw
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      let d_raw := (HasDeriv2Lip.const t (cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          geodesicWordMeanFlatProbPred p m (fun _ => True)
            (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄))).mul ht.le d1234
      have hconst_bd : ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          geodesicWordMeanFlatProbPred p m (fun _ => True)
            (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄)‖ ≤
          C_dr * M_geo * ((h : ℝ) + 1) ^ 8 := by
        rw [norm_mul]
        have hd : ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 := by
          have h0 := norm_cellDressedTensor_le hl (s := 0) hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃
          rw [hpi_norm0 idx, mul_one] at h0
          simpa [C_dr] using h0
        have hg := hgeo_bd b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
        calc _ ≤ (C_dr * ((h : ℝ) + 1) ^ 8) * M_geo :=
              mul_le_mul hd hg (norm_nonneg _) (by positivity)
          _ = C_dr * M_geo * ((h : ℝ) + 1) ^ 8 :=
              (show ∀ a b c : ℝ, (a * c) * b = a * b * c by intros; ring) C_dr M_geo (((h : ℝ) + 1) ^ 8)
      have htot : ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
            geodesicWordMeanFlatProbPred p m (fun _ => True)
              (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄)‖ *
            (8 * (8 * (8 * Bw * Bw) * Bw) * Bw) ≤
          512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 := by
        calc _ ≤ (C_dr * M_geo * ((h : ℝ) + 1) ^ 8) * (8 * (8 * (8 * Bw * Bw) * Bw) * Bw) :=
              mul_le_mul_of_nonneg_right hconst_bd (by positivity)
          _ = 512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 :=
              (show ∀ a b c d : ℝ, a * b * d ^ 8 * (8 * (8 * (8 * (c * d ^ 8) * (c * d ^ 8)) * (c * d ^ 8)) * (c * d ^ 8)) =
                512 * a * b * c ^ 4 * d ^ 40 by intros; ring) C_dr M_geo B_wt0 ((h : ℝ) + 1)
      d_raw.weaken (C := 512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40) (by positivity)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; exact htot)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; simp only [zero_mul, zero_add]; exact htot)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; simp only [zero_mul, mul_zero, zero_add]; exact htot)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; simp only [zero_mul, zero_add]; exact htot)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; simp only [zero_mul, zero_add]; exact htot)
        (by dsimp only [d_raw, d1234, d123, d12, HasDeriv2Lip.mul, HasDeriv2Lip.const, HasDeriv2Lip.mulWeak, HasDeriv2Lip.weaken]; simp only [zero_mul, mul_zero, zero_add, add_zero]; exact htot)
  have hcoord_eq : ∀ (idx : HeadIdx4 h) (r : ℝ),
      evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True)
        (symEdges0 sd (ξ + r • v)) (symEdges0 sd (ξ + r • v))
        (symEdges0 sd (ξ + r • v)) (symEdges0 sd (ξ + r • v)) idx =
      ∑ q : Iterm, termFn idx q r := fun idx r => by
    let eSpec (b : Bool) : FlatEdgeSpec J₀ J h := match b with
      | false => ⟨false, symAlpha sd (ξ + r • v), 0⟩
      | true => ⟨true, symBeta sd (ξ + r • v), (ξ + r • v).toSub.val⟩
    have hlhs : evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True)
        (symEdges0 sd (ξ + r • v)) (symEdges0 sd (ξ + r • v))
        (symEdges0 sd (ξ + r • v)) (symEdges0 sd (ξ + r • v)) idx =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          elemFlatFourCycleCoordPred hl hJ p m (fun _ _ _ _ _ => True)
            b₁ b₂ b₃ b₄
            (eSpec b₁).c (eSpec b₂).c (eSpec b₃).c (eSpec b₄).c
            (eSpec b₁).ζ (eSpec b₂).ζ (eSpec b₃).ζ (eSpec b₄).ζ idx := by
      unfold evalFlatCoord4Pred
      simp only [symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Fintype.sum_bool, eSpec]
      abel
    have hrhs : ∑ q : Iterm, termFn idx q r =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            termFn idx ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ r := by
      dsimp only [Iterm]
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄ _ => ?_
    unfold elemFlatFourCycleCoordPred
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
      Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ =>
      Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun a₃ _ =>
      Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
    dsimp only [termFn, eSpec]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> ring
  have hterm_L2 : ∀ (idx : HeadIdx4 h) (q : Iterm),
      (hterm_dl idx q).L2 ≤ 512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 := fun idx q => by
    rcases q with ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩
    exact le_rfl
  -- Card of `Iterm` is `≤ 16 * K^12`!
  have hcard_Iterm : (Fintype.card Iterm : ℝ) ≤ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by
    by_cases hJ0 : J₀ = 0
    · subst hJ0
      have hcard0 : Fintype.card Iterm = 0 := by
        simp [Iterm, Fintype.card_sigma]
      rw [hcard0]; simp
    have hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := by
      have h1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ0
      have h2 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have haux_le : ∀ b : Bool, (Fintype.card (EdgeAux b J₀ J) : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 2 := fun b => by
      cases b
      · simp [EdgeAux]; exact hK_ge1
      · simp [EdgeAux, sq]
    have hc : (Fintype.card Iterm : ℝ) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (Fintype.card (EdgeAux b₄ J₀ J) : ℝ) *
          (Fintype.card (EdgeAux b₃ J₀ J) : ℝ) * (Fintype.card (EdgeAux b₂ J₀ J) : ℝ) *
          (Fintype.card (EdgeAux b₁ J₀ J) : ℝ) := by
      simp only [Iterm, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hc]
    calc _ ≤ ∑ _b₁ : Bool, ∑ _b₂ : Bool, ∑ _b₃ : Bool, ∑ _b₄ : Bool, ((J₀ : ℝ) * (J : ℝ)) ^ 12 :=
          Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
            Finset.sum_le_sum fun b₃ _ => Finset.sum_le_sum fun b₄ _ => by
              calc _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 *
                    ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by
                      have := haux_le b₄; have := haux_le b₃; have := haux_le b₂; have := haux_le b₁
                      gcongr
                _ = ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by ring
      _ = 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by simp [Fintype.sum_bool]; ring
  -- Lift coordinate `HasDeriv2Lip` through the continuous linear projection `projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h`!
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h f, hermCyclicProj_mem h f⟩
        map_add' := fun f g => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_add]
        map_smul' := fun r f => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_smul] }
  let sumDL (idx : HeadIdx4 h) := HasDeriv2Lip.finsetSum Finset.univ (fun q _ => hterm_dl idx q)
  let f' : ℝ → HsHead s h := fun r => projCLM (fun idx => (sumDL idx).f' r)
  let f'' : ℝ → HsHead s h := fun r => projCLM (fun idx => (sumDL idx).f'' r)
  have hfn_eq : (fun x : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + x • v)) =
      fun x : ℝ => projCLM (fun idx => ∑ q : Iterm, termFn idx q x) := funext fun x => by
    apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext
    unfold modelFourCycleFlat projCLM
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.apply_symm_apply]
    exact congrArg (hermCyclicProj h) (funext fun idx => hcoord_eq idx x)
  have hd_line : ∀ r ∈ Set.Icc (-t) t,
      HasDerivAt (fun x : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + x • v)) (f' r) r ∧
      HasDerivAt f' (f'' r) r := fun r hr => by
    constructor
    · rw [hfn_eq]
      exact projCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pi.mpr fun idx => (sumDL idx).hd1 r hr)
    · exact projCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pi.mpr fun idx => (sumDL idx).hd2 r hr)
  have hf''0_eq : f'' 0 = fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ p m)) ξ v v := by
    have hpos0 : ∀ u w, 0 < 1 + symC sd u w ξ ξ := fun u w => by
      have h := hpos_line u w 0 ⟨by linarith, ht.le⟩
      simp only [zero_smul, add_zero] at h
      linarith
    have hcd : ContDiffAt ℝ 2 (modelFourCycleFlat hl (s := s) (h := h) hJ p m) ξ :=
      contDiffAt_two_modelFourCycleFlat hl hJ p m ξ hpos0
    have hj_cd := HasJet2At.of_contDiffAt_two hcd v
    have hj_line : HasJet2At (fun x : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + x • v))
        ⟨modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ, f' 0, (1 / 2 : ℝ) • f'' 0⟩ := by
      refine ⟨by simp, f', ?_, rfl, ?_⟩
      · have hnhds : Set.Icc (-t) t ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) ht
        exact Filter.mem_of_superset hnhds fun r hr => (hd_line r hr).1
      · have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • f'' 0) = f'' 0 := by rw [smul_smul]; norm_num
        rw [h2]; exact (hd_line 0 ⟨by linarith, ht.le⟩).2
    have huniq := congrArg Jet2.c2 (hj_line.unique hj_cd)
    have hsc : (2 : ℝ) • ((1 / 2 : ℝ) • f'' 0) =
        (2 : ℝ) • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ p m)) ξ v v) :=
      congrArg ((2 : ℝ) • ·) huniq
    simpa [smul_smul] using hsc
  have hproj_norm : ∀ (g : HeadIdx4 h → ℂ) {B : ℝ}, 0 ≤ B → (∀ idx, ‖g idx‖ ≤ B) →
      ‖projCLM g‖ ≤ ((h : ℝ) + 1) ^ (4 * s + 2) * B := fun g {B} hB hg => by
    change hsNorm s (hermCyclicProj h g) ≤ _
    refine (hsNorm_hermCyclicProj_le s h g).trans ?_
    unfold hsNorm hsNormSq
    have hstd_le : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ r : Fin 4, ((idx.val r : ℝ) + 1) ^ s
          ≤ ∏ _r : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun r _ => by
            have hi : idx.val r ≤ h := le_trans (Finset.single_le_sum (f := fun j => idx.val j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
            exact pow_le_pow_left₀ (by positivity) (by have : (idx.val r : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi; linarith) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hcard_hd : (Fintype.card (HeadIdx4 h) : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      have hc : Fintype.card (HeadIdx4 h) ≤ (h + 1) ^ 4 := by
        have hsub : (headIdx4Finset h).card ≤ (Finset.univ : Finset (Fin 4 → Fin (h + 1))).card := by
          let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun idx r =>
            ⟨idx.val r, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => idx.val j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩
          have hinj : Function.Injective emb := fun a b hab => by
            apply Subtype.ext; funext r
            exact congrArg Fin.val (congrFun hab r)
          simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hinj
        simpa [Fintype.card_coe] using hsub
      exact_mod_cast hc
    have hsq_le : ∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖g idx‖ ^ 2 ≤
        (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by
      calc ∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖g idx‖ ^ 2
          ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2 := Finset.sum_le_sum fun idx _ =>
            mul_le_mul (pow_le_pow_left₀ (stdWeight_pos s idx.val).le (hstd_le idx) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hg idx) 2) (sq_nonneg _) (sq_nonneg _)
        _ = (Fintype.card (HeadIdx4 h) : ℝ) * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((h : ℝ) + 1) ^ 4 * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_hd (by positivity)
        _ = (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by
            rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨f', f'', hd_line, hf''0_eq, fun r hr => ?_⟩
  have hsub_eq : f'' r - f'' 0 = projCLM (fun idx => (sumDL idx).f'' r - (sumDL idx).f'' 0) := by
    dsimp only [f'']; rw [← map_sub]; rfl
  rw [hsub_eq]
  have hentry : ∀ idx : HeadIdx4 h,
      ‖(sumDL idx).f'' r - (sumDL idx).f'' 0‖ ≤
        8192 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r| := fun idx => by
    refine ((sumDL idx).hl2 r hr).trans ?_
    have hL2_le : (sumDL idx).L2 ≤ 8192 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by
      dsimp only [sumDL, HasDeriv2Lip.finsetSum]
      calc ∑ q ∈ (Finset.univ : Finset Iterm).attach, (hterm_dl idx q.1).L2
          ≤ ∑ _q ∈ (Finset.univ : Finset Iterm).attach, 512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 :=
            Finset.sum_le_sum fun q _ => hterm_L2 idx q.1
        _ = (Fintype.card Iterm : ℝ) * (512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40) := by
            rw [Finset.sum_const, Finset.card_attach, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * (512 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40) :=
            mul_le_mul_of_nonneg_right hcard_Iterm (by positivity)
        _ = 8192 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 :=
            (show ∀ a b c d e : ℝ, (16 * a) * (512 * b * c * d * e) = 8192 * b * c * d * e * a by intros; ring)
              (((J₀ : ℝ) * (J : ℝ)) ^ 12) C_dr M_geo (B_wt0 ^ 4) (((h : ℝ) + 1) ^ 40)
    exact mul_le_mul_of_nonneg_right hL2_le (abs_nonneg r)
  calc ‖projCLM (fun idx => (sumDL idx).f'' r - (sumDL idx).f'' 0)‖
      ≤ ((h : ℝ) + 1) ^ (4 * s + 2) *
          (8192 * C_dr * M_geo * B_wt0 ^ 4 * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r|) :=
        hproj_norm _ (by positivity) hentry
    _ = 8192 * C_dr * B_wt0 ^ 4 * M_geo * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r| := by
        have hp : ((h : ℝ) + 1) ^ (4 * s + 2) * ((h : ℝ) + 1) ^ 40 = ((h : ℝ) + 1) ^ (4 * s + 42) := by
          rw [← pow_add]
        have heq := (show ∀ h1 c m b h2 k ar : ℝ,
            h1 * (8192 * c * m * b * h2 * k * ar) = 8192 * c * b * m * (h1 * h2) * k * ar by intros; ring)
          (((h : ℝ) + 1) ^ (4 * s + 2)) C_dr M_geo (B_wt0 ^ 4) (((h : ℝ) + 1) ^ 40)
          (((J₀ : ℝ) * (J : ℝ)) ^ 12) |r|
        rw [hp] at heq
        exact heq

end Deriv2Lipschitz

/-! ### Section 3: Fast Value-Level Transfer (`physMeanMap_sub_modelFourCycleFlat_fast`) -/

section FastValueTransfer

/-- Elementary product difference bound on any finite set when factors lie in the closed unit disk. -/
private theorem norm_finset_prod_sub_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1)
    (hdiff : ∀ i ∈ S, ‖a i - b i‖ ≤ ε) :
    ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ ≤ (S.card : ℝ) * ε := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hprod_a : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      calc ‖∏ i ∈ s, a i‖ = ∏ i ∈ s, ‖a i‖ := norm_prod s a
        _ ≤ ∏ _i ∈ s, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ha i (Finset.mem_cons_of_mem hi)
        _ = 1 := by simp
    have hbx : ‖b x‖ ≤ 1 := hb x (Finset.mem_cons_self x s)
    have hdx : ‖a x - b x‖ ≤ ε := hdiff x (Finset.mem_cons_self x s)
    have hih := ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
      (fun i hi => hb i (Finset.mem_cons_of_mem hi))
      (fun i hi => hdiff i (Finset.mem_cons_of_mem hi))
    calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε * 1 + 1 * ((s.card : ℝ) * ε) := add_le_add (mul_le_mul hdx hprod_a (norm_nonneg _) hε)
            (mul_le_mul hbx hih (norm_nonneg _) zero_le_one)
      _ = ((s.card : ℝ) + 1) * ε := by ring

/-- **Zero-`(D/n*)` Algebraic Cancellation of `(p u * p v)⁻¹` Against a Kreweras Weight Product:**
whenever `xs i₀ = u`, `xs i₁ = v`, and `u ≠ v`, the factor `(p u * p v)⁻¹` cancels the two distinct
Kreweras blocks containing `i₀` and `i₁` identically, leaving a product of `≤ k + 1` weights in `[0, 1]`
whose perturbation under `|p z - p' z| ≤ ε` is `≤ (k + 1) * ε` with ZERO `(D / nStar)` loss! -/
theorem inv_mul_krewerasProd_sub_le {k J₀ J : ℕ} (T : RootedCactus (k + 1))
    {p p' : Fin J₀ × Fin J → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hp_nn : ∀ z, 0 ≤ p z) (hp_le : ∀ z, p z ≤ 1)
    (hp'_nn : ∀ z, 0 ≤ p' z) (hp'_le : ∀ z, p' z ≤ 1)
    (hdiff : ∀ z, |p z - p' z| ≤ ε)
    {xs : Fin (k + 1) → Fin J₀ × Fin J} {i₀ i₁ : Fin (k + 1)} {u v : Fin J₀ × Fin J}
    (hu : xs i₀ = u) (hv : xs i₁ = v) (huv : u ≠ v)
    (hpu : 0 < p u) (hpv : 0 < p v) (hp'u : 0 < p' u) (hp'v : 0 < p' v) :
    ‖(((p u * p v : ℝ) : ℂ))⁻¹ * ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod -
     (((p' u * p' v : ℝ) : ℂ))⁻¹ * ((krewerasBlocks T).map fun B => krewerasBlockWeight p' xs B).prod‖ ≤
      ((k : ℝ) + 1) * ε ∧
    ‖(((p u * p v : ℝ) : ℂ))⁻¹ * ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod‖ ≤ 1 := by
  let w1 : ℂ := ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
  let w2 : ℂ := ((krewerasBlocks T).map fun B => krewerasBlockWeight p' xs B).prod
  have hzero_of_not_const : (xs ≠ (fun c => xs (krewRep T c)) ∘ krewIdx T) → w1 = 0 ∧ w2 = 0 := fun hnc =>
    ⟨by by_contra h1; exact hnc (eq_comp_krewIdx_of_krewerasWeight_ne_zero h1),
     by by_contra h2; exact hnc (eq_comp_krewIdx_of_krewerasWeight_ne_zero h2)⟩
  by_cases hconst : xs = (fun c => xs (krewRep T c)) ∘ krewIdx T
  · let zs : Fin (krewLen T) → Fin J₀ × Fin J := fun c => xs (krewRep T c)
    let c₀ := krewIdx T i₀
    let c₁ := krewIdx T i₁
    have hc0_eq : zs c₀ = u := by
      dsimp only [zs, c₀]; have h := congrFun hconst i₀; simp only [Function.comp_apply] at h; rw [← h, hu]
    have hc1_eq : zs c₁ = v := by
      dsimp only [zs, c₁]; have h := congrFun hconst i₁; simp only [Function.comp_apply] at h; rw [← h, hv]
    have hne : c₀ ≠ c₁ := fun heq => huv (by rw [← hc0_eq, ← hc1_eq, heq])
    have hw1 : w1 = ∏ c : Fin (krewLen T), ((p (zs c) : ℝ) : ℂ) := by
      dsimp only [w1]; rw [hconst]; exact krewerasWeight_prod_comp_krewIdx p T zs
    have hw2 : w2 = ∏ c : Fin (krewLen T), ((p' (zs c) : ℝ) : ℂ) := by
      dsimp only [w2]; rw [hconst]; exact krewerasWeight_prod_comp_krewIdx p' T zs
    let S : Finset (Fin (krewLen T)) := (Finset.univ.erase c₀).erase c₁
    have hcancel : ∀ (q : Fin J₀ × Fin J → ℝ), 0 < q u → 0 < q v →
        (((q u * q v : ℝ) : ℂ))⁻¹ * (∏ c : Fin (krewLen T), ((q (zs c) : ℝ) : ℂ)) =
          ∏ c ∈ S, ((q (zs c) : ℝ) : ℂ) := fun q hqu hqv => by
      have h1 : ∏ c : Fin (krewLen T), ((q (zs c) : ℝ) : ℂ) =
          ((q (zs c₀) : ℝ) : ℂ) * ∏ c ∈ Finset.univ.erase c₀, ((q (zs c) : ℝ) : ℂ) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      have hmem1 : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₁⟩
      have h2 : ∏ c ∈ Finset.univ.erase c₀, ((q (zs c) : ℝ) : ℂ) =
          ((q (zs c₁) : ℝ) : ℂ) * ∏ c ∈ S, ((q (zs c) : ℝ) : ℂ) :=
        (Finset.mul_prod_erase (Finset.univ.erase c₀) _ hmem1).symm
      rw [h1, h2, hc0_eq, hc1_eq]
      have hne0 : (((q u * q v : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos hqu hqv).ne'
      rw [Complex.ofReal_mul, ← mul_assoc (q u : ℂ), ← mul_assoc,
        inv_mul_cancel₀ (by simpa [Complex.ofReal_mul] using hne0), one_mul]
    change ‖(((p u * p v : ℝ) : ℂ))⁻¹ * w1 - (((p' u * p' v : ℝ) : ℂ))⁻¹ * w2‖ ≤ _ ∧
      ‖(((p u * p v : ℝ) : ℂ))⁻¹ * w1‖ ≤ 1
    rw [hw1, hw2, hcancel p hpu hpv, hcancel p' hp'u hp'v]
    constructor
    · have hbd := norm_finset_prod_sub_le S (fun c => ((p (zs c) : ℝ) : ℂ)) (fun c => ((p' (zs c) : ℝ) : ℂ)) hε
        (fun c _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn _)]; exact hp_le _)
        (fun c _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hp'_nn _)]; exact hp'_le _)
        (fun c _ => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdiff _)
      have hcard_le : (S.card : ℝ) ≤ (k : ℝ) + 1 := by
        have h1 : S.card ≤ krewLen T := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
        have h2 : S.card ≤ k + 1 := h1.trans (krewLen_le T)
        exact_mod_cast h2
      exact hbd.trans (mul_le_mul_of_nonneg_right hcard_le hε)
    · calc ‖∏ c ∈ S, ((p (zs c) : ℝ) : ℂ)‖ = ∏ c ∈ S, ‖((p (zs c) : ℝ) : ℂ)‖ := norm_prod S _
        _ ≤ ∏ _c ∈ S, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun c _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (hp_nn _)]; exact hp_le _
        _ = 1 := by simp
  · obtain ⟨h1, h2⟩ := hzero_of_not_const hconst
    change ‖(((p u * p v : ℝ) : ℂ))⁻¹ * w1 - (((p' u * p' v : ℝ) : ℂ))⁻¹ * w2‖ ≤ _ ∧
      ‖(((p u * p v : ℝ) : ℂ))⁻¹ * w1‖ ≤ 1
    rw [h1, h2]; simp [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hε]

/-- **Zero-`(D/n*)` Transfer from `modelAMat` to `flatA` and `modelGammaMat` to `flatGammaRaw`:**
uses `inv_mul_krewerasProd_sub_le` + `cumulantProd_sub_flat_le` so NO `(D/n*)` factor ever enters! -/
theorem modelA_and_modelGamma_sub_flat_le {lam : ℝ} (hl : 0 < lam) {D J₀ J s h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hD_eq : D = J₀ * (D / J₀))
    {nCell : Fin J₀ × Fin J → ℝ} {pPM : Fin J₀ × Fin J → ℝ} {m : List (Fin J₀) → ℂ}
    {ε_p δ₂ M_cum : ℝ} (hεp : 0 ≤ ε_p) (hδ₂ : 0 ≤ δ₂) (hM1 : 1 ≤ M_cum)
    (hp_pos : ∀ z, 0 < nCell z / (D : ℝ)) (hp_le : ∀ z, nCell z / (D : ℝ) ≤ 1)
    (hpPM_pos : ∀ z, 0 < pPM z) (hpPM_le : ∀ z, pPM z ≤ 1)
    (hp_diff : ∀ z, |nCell z / (D : ℝ) - pPM z| ≤ ε_p)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm2 : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 α - 1‖ ≤ δ₂)
    (hm_bd : ∀ r : ℕ, r ≤ 6 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M_cum)
    (ξ : HsHead s h) (u v : Fin J₀ × Fin J) :
    let C_dr : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
    ‖modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v - flatA hl (s := s) (h := h) hJ pPM m u v ξ‖ ≤
      4 * C_dr * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 *
        (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * (ε_p + δ₂)) * ‖ξ‖ ∧
    ‖modelGammaMat hl (D := D) hJ nCell m ξ.toSub.val u v -
      flatGammaRaw hl hJ pPM m ξ.toSub.val ξ.toSub.val u v‖ ≤
      16 * C_dr ^ 2 * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
        (Fintype.card (RootedCactus 6) : ℝ) * (6 * M_cum ^ 6 * (ε_p + δ₂)) * ‖ξ‖ ^ 2 := by
  intro C_dr
  have hCdr : 0 ≤ C_dr := by dsimp only [C_dr]; positivity
  have hM0 : 0 ≤ M_cum := by linarith
  have hpair_word : ∀ {k : ℕ} (hk6 : k + 1 ≤ 6) (xs : Fin (k + 1) → Fin J₀ × Fin J)
      (i₀ i₁ : Fin (k + 1)), xs i₀ = u → xs i₁ = v → u ≠ v →
      ‖(((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
          geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
        (((pPM u * pPM v : ℝ) : ℂ))⁻¹ * geodesicWordMeanFlatProb pPM m xs‖ ≤
      (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * (ε_p + δ₂)) := by
    intro k hk6 xs i₀ i₁ hi₀ hi₁ huv
    rw [geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nCell m hm_cyc xs]
    unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
    simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun T _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hkr := inv_mul_krewerasProd_sub_le T hεp (fun z => (hp_pos z).le) hp_le
      (fun z => (hpPM_pos z).le) hpPM_le hp_diff hi₀ hi₁ huv (hp_pos u) (hp_pos v) (hpPM_pos u) (hpPM_pos v)
    have hc_diff : ‖cumulantProd J₀ m T (fun i => (xs i).1) - cumulantProdFlat J₀ m T (fun i => (xs i).1)‖ ≤
        ((k : ℝ) + 1) * δ₂ * M_cum ^ (k + 1) := by
      have h1 := cumulantProd_sub_flat_le m hδ₂ hM1 hm2 (hm_bd 2 (by omega))
        (fun r _ hr => hm_bd r (by omega)) T (cactusBlocks_length_le T) (fun i => (xs i).1)
      have hlen : (cactusBlocks T).length ≤ k + 1 := cactusBlocks_length_le_n T
      have hlen_r : ((cactusBlocks T).length : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hlen
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hlen_r hδ₂)
        (pow_le_pow_right₀ hM1 hlen) (by positivity) (by positivity))
    have hc_flat : ‖cumulantProdFlat J₀ m T (fun i => (xs i).1)‖ ≤ M_cum ^ (k + 1) := by
      rw [cumulantProdFlat_eq_listProdFlat]; unfold cumulantListProdFlat
      have hL : ∀ L : List (List (Fin (k + 1))), (∀ B ∈ L, B.length ≤ k + 1) →
          ‖(L.map fun B => if B.length = 2 then (1 : ℂ) else
              normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)).prod‖ ≤ M_cum ^ L.length := by
        intro L; induction L with
        | nil => intro _; simp
        | cons B tl ih =>
          intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, norm_mul]
          rw [mul_comm (M_cum ^ tl.length)]
          have hB : ‖if B.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)‖ ≤ M_cum := by
            split_ifs
            · simpa using hM1
            · exact hm_bd B.length (le_trans (hlen B List.mem_cons_self) hk6) _
          exact mul_le_mul hB (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) hM0
      exact (hL _ (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hM1 (cactusBlocks_length_le_n T))
    set c1 := cumulantProd J₀ m T (fun i => (xs i).1)
    set c2 := cumulantProdFlat J₀ m T (fun i => (xs i).1)
    set a1 := (((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
      ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun z => nCell z / (D : ℝ)) xs B).prod
    set a2 := (((pPM u * pPM v : ℝ) : ℂ))⁻¹ *
      ((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod
    have hrew : (((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
          (c1 * ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun z => nCell z / (D : ℝ)) xs B).prod) -
        (((pPM u * pPM v : ℝ) : ℂ))⁻¹ *
          (c2 * ((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod) =
        (c1 - c2) * a1 + c2 * (a1 - a2) := by
      dsimp only [a1, a2]; ring
    rw [hrew]
    calc ‖(c1 - c2) * a1 + c2 * (a1 - a2)‖
        ≤ ‖(c1 - c2) * a1‖ + ‖c2 * (a1 - a2)‖ := norm_add_le _ _
      _ = ‖c1 - c2‖ * ‖a1‖ + ‖c2‖ * ‖a1 - a2‖ := by rw [norm_mul (c1 - c2) a1, norm_mul c2 (a1 - a2)]
      _ ≤ (((k : ℝ) + 1) * δ₂ * M_cum ^ (k + 1)) * 1 + M_cum ^ (k + 1) * (((k : ℝ) + 1) * ε_p) :=
          add_le_add (mul_le_mul hc_diff hkr.2 (norm_nonneg _) (by positivity))
            (mul_le_mul hc_flat hkr.1 (norm_nonneg _) (by positivity))
      _ = ((k : ℝ) + 1) * M_cum ^ (k + 1) * (ε_p + δ₂) := by ring
  constructor
  · -- Part 1: `modelAMat - flatA`
    unfold modelAMat flatA; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases huv : u ≠ v
    · rw [if_pos ⟨huv, hp_pos u, hp_pos v⟩, if_pos ⟨huv, hpPM_pos u, hpPM_pos v⟩]
      have hrew : 4 * (((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
            (∑ w, ∑ t, cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v]) -
          4 * (((pPM u * pPM v : ℝ) : ℂ))⁻¹ *
            (∑ w, ∑ t, cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMeanFlatProb pPM m ![u, w, t, v]) =
          4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ ξ.toSub.val u w t v *
            ((((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
             (((pPM u * pPM v : ℝ) : ℂ))⁻¹ * geodesicWordMeanFlatProb pPM m ![u, w, t, v]) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hrew, norm_mul, Complex.norm_ofNat]
      have hterm1 : ∀ w t : Fin J₀ × Fin J,
          ‖cellDressedTensor hl hJ ξ.toSub.val u w t v *
            ((((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v] -
             (((pPM u * pPM v : ℝ) : ℂ))⁻¹ * geodesicWordMeanFlatProb pPM m ![u, w, t, v])‖ ≤
          (C_dr * ((h : ℝ) + 1) ^ 8 * ‖ξ‖) *
            ((Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * (ε_p + δ₂))) := fun w t => by
        rw [norm_mul]
        have hd : ‖cellDressedTensor hl hJ ξ.toSub.val u w t v‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 * ‖ξ‖ := by
          simpa [C_dr, HsHead.norm_def] using norm_cellDressedTensor_le hl (s := s) hJ ξ.toSub.val u w t v
        have hwl : ([WordFactor.joint u, .joint w, .joint t, .joint v] : List (WordFactor J₀ J)) =
            List.ofFn (fun i : Fin 4 => WordFactor.joint (![u, w, t, v] i)) := by simp [List.ofFn_succ]
        rw [hwl]
        have hw := hpair_word (k := 3) (by omega) ![u, w, t, v] 0 3 rfl rfl huv
        have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
        rw [h4] at hw
        exact mul_le_mul hd hw (norm_nonneg _) (by positivity)
      calc 4 * ‖∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, _‖
          ≤ 4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
              ((C_dr * ((h : ℝ) + 1) ^ 8 * ‖ξ‖) *
                ((Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * (ε_p + δ₂)))) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hterm1 w t))) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            ring
    · rw [if_neg (fun hc => huv hc.1), if_neg (fun hc => huv hc.1), _root_.sub_self, norm_zero]
      positivity
  · -- Part 2: `modelGammaMat - flatGammaRaw`
    unfold modelGammaMat flatGammaRaw
    by_cases huv : u ≠ v
    · rw [if_pos ⟨huv, hp_pos u, hp_pos v⟩, if_pos ⟨huv, hpPM_pos u, hpPM_pos v⟩]
      have hrew : 16 * (((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
            (∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) -
          16 * (((pPM u * pPM v : ℝ) : ℂ))⁻¹ *
            (∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMeanFlatProb pPM m ![u, w, t, v, t', w']) =
          16 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
            (star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) * cellDressedTensor hl hJ ξ.toSub.val u w t v) *
            ((((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
             (((pPM u * pPM v : ℝ) : ℂ))⁻¹ * geodesicWordMeanFlatProb pPM m ![u, w, t, v, t', w']) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => by ring
      rw [hrew, norm_mul, Complex.norm_ofNat]
      have hterm2 : ∀ w t t' w' : Fin J₀ × Fin J,
          ‖(star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) * cellDressedTensor hl hJ ξ.toSub.val u w t v) *
            ((((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
             (((pPM u * pPM v : ℝ) : ℂ))⁻¹ * geodesicWordMeanFlatProb pPM m ![u, w, t, v, t', w'])‖ ≤
          (C_dr ^ 2 * ((h : ℝ) + 1) ^ 16 * ‖ξ‖ ^ 2) *
            ((Fintype.card (RootedCactus 6) : ℝ) * (6 * M_cum ^ 6 * (ε_p + δ₂))) := fun w t t' w' => by
        rw [norm_mul, norm_mul, norm_star]
        have hd1 : ‖cellDressedTensor hl hJ ξ.toSub.val u w' t' v‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 * ‖ξ‖ := by
          simpa [C_dr, HsHead.norm_def] using norm_cellDressedTensor_le hl (s := s) hJ ξ.toSub.val u w' t' v
        have hd2 : ‖cellDressedTensor hl hJ ξ.toSub.val u w t v‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 * ‖ξ‖ := by
          simpa [C_dr, HsHead.norm_def] using norm_cellDressedTensor_le hl (s := s) hJ ξ.toSub.val u w t v
        have hdd : ‖cellDressedTensor hl hJ ξ.toSub.val u w' t' v‖ * ‖cellDressedTensor hl hJ ξ.toSub.val u w t v‖ ≤
            C_dr ^ 2 * ((h : ℝ) + 1) ^ 16 * ‖ξ‖ ^ 2 := by
          exact (mul_le_mul hd1 hd2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hwl : ([WordFactor.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] : List (WordFactor J₀ J)) =
            List.ofFn (fun i : Fin 6 => WordFactor.joint (![u, w, t, v, t', w'] i)) := by simp [List.ofFn_succ]
        rw [hwl]
        have hw := hpair_word (k := 5) (by omega) ![u, w, t, v, t', w'] 0 3 rfl rfl huv
        have h6 : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
        rw [h6] at hw
        exact mul_le_mul hdd hw (norm_nonneg _) (by positivity)
      calc 16 * ‖∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J, _‖
          ≤ 16 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
              ((C_dr ^ 2 * ((h : ℝ) + 1) ^ 16 * ‖ξ‖ ^ 2) *
                ((Fintype.card (RootedCactus 6) : ℝ) * (6 * M_cum ^ 6 * (ε_p + δ₂)))) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => hterm2 w t t' w'))))) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            ring
    · rw [if_neg (fun hc => huv hc.1), if_neg (fun hc => huv hc.1), _root_.sub_self, norm_zero]
      positivity

/-- Deterministic edge matrix `unblocks sl (schurMul c (asBlocks sl (if b then chartTangent ζ Y else Y)))`. -/
def detEdgeMat {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (b : Bool)
    (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (ζ : HeadIdx4 h → ℂ)
    (Y : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  unblocks sl (schurMul c (asBlocks sl (if b then chartTangent hl hJ₀ hJ perm ζ Y else Y)))

/-- Entrywise expansion of `cellProj u * detEdgeMat b c ζ Y` into `listWordProd` segments. -/
theorem cellProj_mul_detEdgeMat_apply {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (b : Bool) (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    {ζ : HeadIdx4 h → ℂ} (hζ : IsHermCyclic h ζ)
    (u : Fin J₀ × Fin J) (p q : Fin D) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    (cellProj hJ₀ hJ perm u * detEdgeMat hl hJ₀ hJ perm b c ζ Y) p q =
      ∑ aux : EdgeAux b J₀ J,
        edgeFactorWeight hl hJ b c ζ u (sl q) aux *
        listWordProd Y ((edgeFactorList b u aux).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) p q := by
  intro sl Y
  have hY_herm : Y.IsHermitian := conjugateSample_isHermitian hJ₀D perm U₀ hQ₀
  have hunb : ∀ (A : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D),
      unblocks sl (schurMul c (asBlocks sl A)) x y = c (sl x) (sl y) * A x y := fun A x y => by
    simp only [unblocks, asBlocks, schurMul, Matrix.submatrix_apply, Matrix.of_apply]
    have h1 : ((rankEquiv sl).symm x).1 = sl x := rfl
    have h2 : ((rankEquiv sl).symm y).1 = sl y := rfl
    have h3 : rankEquiv sl ((rankEquiv sl).symm x) = x := (rankEquiv sl).apply_symm_apply x
    have h4 : rankEquiv sl ((rankEquiv sl).symm y) = y := (rankEquiv sl).apply_symm_apply y
    rw [h1, h2, h3, h4]
  have hcell : ∀ (x : Fin J₀ × Fin J) (M : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
      (cellProj hJ₀ hJ perm x * M) i j = if sl i = x then M i j else 0 := fun x M i j => by
    simp [cellProj, Matrix.diagonal_mul, sl]
  cases b
  · simp only [EdgeAux, edgeFactorWeight, edgeFactorList, detEdgeMat, Bool.false_eq_true, ↓reduceIte,
      List.map_singleton, listWordProd, Matrix.mul_one, Fintype.sum_unique, PUnit.default_eq_unit,
      pushFactorMatrix]
    rw [hcell, hunb, hcell]
    by_cases hp : sl p = u <;> simp [hp]
  · simp only [EdgeAux, edgeFactorWeight, edgeFactorList, detEdgeMat, ↓reduceIte,
      List.map_cons, List.map_nil, listWordProd, Matrix.mul_one, pushFactorMatrix]
    rw [hcell, hunb, chartTangent_eq_four_mul hl hJ₀ hJ perm hζ hY_herm]
    simp only [Matrix.smul_apply, smul_eq_mul, tensorCubicTerm, Matrix.of_apply,
      chartProfileTensor_eq_cellDressed]
    change _ = ∑ wt : (Fin J₀ × Fin J) × (Fin J₀ × Fin J), _
    rw [Fintype.sum_prod_type]
    by_cases hp : sl p = u
    · rw [if_pos hp, hp]
      have hwp : ∀ w t : Fin J₀ × Fin J,
          (cellProj hJ₀ hJ perm u * Y * (cellProj hJ₀ hJ perm w * Y * (cellProj hJ₀ hJ perm t * Y))) p q =
          ∑ j : Fin D, ∑ k : Fin D,
            if sl j = w ∧ sl k = t then Y p j * Y j k * Y k q else 0 := fun w t => by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcell, if_pos hp, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcell, hcell]
        by_cases hj : sl j = w <;> by_cases hk : sl k = t <;> simp [hj, hk] <;> ring
      simp_rw [hwp, Finset.mul_sum]
      have hsw : ∀ j : Fin D,
          (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ k : Fin D,
            4 * c u (sl q) * cellDressedTensor hl hJ ζ u w t (sl q) *
              if sl j = w ∧ sl k = t then Y p j * Y j k * Y k q else 0) =
          ∑ k : Fin D,
            4 * c u (sl q) * cellDressedTensor hl hJ ζ u (sl j) (sl k) (sl q) *
              (Y p j * Y j k * Y k q) := fun j => by
        rw [Finset.sum_eq_single (sl j)]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (sl k)]
          · simp
          · intro t _ ht; simp [ht.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro w _ hw
          refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k _ => ?_
          simp [hw.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hcomm2 :
          (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ j : Fin D, ∑ k : Fin D,
            4 * c u (sl q) * cellDressedTensor hl hJ ζ u w t (sl q) *
              if sl j = w ∧ sl k = t then Y p j * Y j k * Y k q else 0) =
          ∑ j : Fin D, ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ k : Fin D,
            4 * c u (sl q) * cellDressedTensor hl hJ ζ u w t (sl q) *
              if sl j = w ∧ sl k = t then Y p j * Y j k * Y k q else 0 := by
        calc _ = ∑ w, ∑ j, ∑ t, ∑ k, _ := Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ = ∑ j, ∑ w, ∑ t, ∑ k, _ := Finset.sum_comm
      rw [hcomm2]
      simp_rw [hsw]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        have hp' : jointSlot D J₀ J hJ₀ hJ perm p = u := hp
        rw [hp']; ring
    · rw [if_neg hp]
      symm
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun t _ => ?_
      have hz : (cellProj hJ₀ hJ perm u * Y * (cellProj hJ₀ hJ perm w * Y * (cellProj hJ₀ hJ perm t * Y))) p q = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ => by rw [hcell, if_neg hp, zero_mul]
      rw [hz, mul_zero]

private theorem trace_mul4_eq_u {D : ℕ} (A B C E : Matrix (Fin D) (Fin D) ℂ) :
    (A * B * C * E).trace =
      ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        A a e * B e c * C c b * E b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]

private theorem sum4_sum4_comm_u {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄]
    (f : α₁ → α₂ → α₃ → α₄ → β₁ → β₂ → β₃ → β₄ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) =
      ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  have h1 : (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) =
      ∑ a : ((α₁ × α₂) × (α₃ × α₄)), ∑ b : ((β₁ × β₂) × (β₃ × β₄)),
        f a.1.1 a.1.2 a.2.1 a.2.2 b.1.1 b.1.2 b.2.1 b.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : (∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) =
      ∑ b : ((β₁ × β₂) × (β₃ × β₄)), ∑ a : ((α₁ × α₂) × (α₃ × α₄)),
        f a.1.1 a.1.2 a.2.1 a.2.2 b.1.1 b.1.2 b.2.1 b.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- Exact 4-edge `wordTrace` expansion for `detEdgeMat` (covers all 16 combinations of lengths 4–12). -/
theorem cellFourCycleCoord4_detEdgeMat_eq_wordTrace_sum {lam : ℝ} (hl : 0 < lam)
    {D J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (b₁ b₂ b₃ b₄ : Bool)
    (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    {ζ₁ ζ₂ ζ₃ ζ₄ : HeadIdx4 h → ℂ}
    (hζ₁ : IsHermCyclic h ζ₁) (hζ₂ : IsHermCyclic h ζ₂)
    (hζ₃ : IsHermCyclic h ζ₃) (hζ₄ : IsHermCyclic h ζ₄)
    (m : HeadIdx4 h) :
    let Y := conjugateSample hJ₀D perm U₀ Q₀
    cellFourCycleCoord4 hl hJ₀ hJ perm
      (detEdgeMat hl hJ₀ hJ perm b₁ c₁ ζ₁ Y)
      (detEdgeMat hl hJ₀ hJ perm b₂ c₂ ζ₂ Y)
      (detEdgeMat hl hJ₀ hJ perm b₃ c₃ ζ₃ Y)
      (detEdgeMat hl hJ₀ hJ perm b₄ c₄ ζ₄ Y) m =
    ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
      cellDressedTensor hl hJ (Pi.single m (1 : ℂ)) u₀ u₁ u₂ u₃ *
      ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
      ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
      ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
      ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
        wordTrace hJ₀ hJ hJ₀D perm Q₀
          (List.ofFn fun r => WordFactor.joint (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ r)) U₀ := by
  intro Y
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  let M₁ := detEdgeMat hl hJ₀ hJ perm b₁ c₁ ζ₁ Y
  let M₂ := detEdgeMat hl hJ₀ hJ perm b₂ c₂ ζ₂ Y
  let M₃ := detEdgeMat hl hJ₀ hJ perm b₃ c₃ ζ₃ Y
  let M₄ := detEdgeMat hl hJ₀ hJ perm b₄ c₄ ζ₄ Y
  have hcell : ∀ (u : Fin J₀ × Fin J) (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
      (cellProj hJ₀ hJ perm u * A) i j = if sl i = u then A i j else 0 := fun u A i j => by
    simp [cellProj, Matrix.diagonal_mul, sl]
  have hword_list : ∀ (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J)
      (aux₁ : EdgeAux b₁ J₀ J) (aux₂ : EdgeAux b₂ J₀ J)
      (aux₃ : EdgeAux b₃ J₀ J) (aux₄ : EdgeAux b₄ J₀ J),
      List.ofFn (fun r => WordFactor.joint (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ r)) =
      edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃ ++
      edgeFactorList b₂ u₂ aux₂ ++ edgeFactorList b₁ u₁ aux₁ := fun u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ => by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      simp [fourEdgeWord, edgeFactorList, fourEdgeLen, lenB, List.ofFn_succ]
  simp_rw [hword_list]
  have hstep1 : cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m =
      ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
        cellDressedTensor hl hJ (Pi.single m (1 : ℂ)) u₀ u₁ u₂ u₃ *
        (((D : ℝ)⁻¹ : ℂ) *
          (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
           (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace) := by
    unfold cellFourCycleCoord4
    simp_rw [chartProfileTensor_eq_cellDressed]
    have htr : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
        (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
         (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          if sl a = u₀ ∧ sl b = u₁ ∧ sl c = u₂ ∧ sl e = u₃ then
            M₁ b a * M₂ c b * M₃ e c * M₄ a e
          else 0 := fun u₀ u₁ u₂ u₃ => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hcell]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : sl a = u₀
      · simp only [ha, true_and, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases hb : sl b = u₁ <;> by_cases hc : sl c = u₂ <;> by_cases he : sl e = u₃ <;>
          simp [hb, hc, he] <;> ring
      · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [htr, ← mul_assoc, mul_comm _ (((D : ℝ)⁻¹ : ℂ)), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [sum4_sum4_comm_u]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    symm
    rw [Finset.sum_eq_single (sl a)]
    · rw [Finset.sum_eq_single (sl b)]
      · rw [Finset.sum_eq_single (sl c)]
        · rw [Finset.sum_eq_single (sl e)]
          · simp only [true_and, ↓reduceIte]; ring
          · intro u₃ _ hu₃; simp [hu₃.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro u₂ _ hu₂; refine Finset.sum_eq_zero fun u₃ _ => ?_; simp [hu₂.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro u₁ _ hu₁; refine Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun u₃ _ => ?_; simp [hu₁.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro u₀ _ hu₀
      refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun u₃ _ => ?_
      simp [hu₀.symm]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  rw [hstep1]
  refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_
  congr 1
  have hmul_app : ∀ (u v : Fin J₀ × Fin J) (b : Bool) (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
      {ζ : HeadIdx4 h → ℂ} (hζ : IsHermCyclic h ζ) (p q : Fin D),
      sl q = v →
      (cellProj hJ₀ hJ perm u * detEdgeMat hl hJ₀ hJ perm b c ζ Y) p q =
        ∑ aux : EdgeAux b J₀ J,
          edgeFactorWeight hl hJ b c ζ u v aux *
          listWordProd Y ((edgeFactorList b u aux).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) p q :=
    fun u v b c ζ hζ p q hq => by
      rw [← hq]; exact cellProj_mul_detEdgeMat_apply hl hJ₀ hJ hJ₀D perm hQ₀ U₀ b c hζ u p q
  have hmul_zero : ∀ (u : Fin J₀ × Fin J) (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
      sl i ≠ u → (cellProj hJ₀ hJ perm u * A) i j = 0 := fun u A i j hi => by
    rw [hcell, if_neg hi]
  have hwp_append : ∀ (L₁ L₂ : List (WordFactor J₀ J)),
      listWordProd Y ((L₁ ++ L₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) =
      listWordProd Y (L₁.map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) *
      listWordProd Y (L₂.map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) := fun L₁ L₂ => by
    rw [List.map_append]; exact listWordProd_append Y _ _
  have hwt_eq : ∀ (L : List (WordFactor J₀ J)),
      ((D : ℝ)⁻¹ : ℂ) * (listWordProd Y (L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm))).trace =
      wordTrace hJ₀ hJ hJ₀D perm Q₀ L U₀ := fun L => by
    rw [wordTrace_eq_traceWord, traceWord, ← listWordProd_ofFn_eq_wordProd]
    congr 2
    have hL : List.ofFn (fun r : Fin L.length => pushFactorMatrix hJ₀ hJ hJ₀D perm (L.get r)) =
        L.map (pushFactorMatrix hJ₀ hJ hJ₀D perm) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hL]
  have htr_expand :
      (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
       (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace =
      ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
      ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
      ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
      ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
        (listWordProd Y ((edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃ ++
          edgeFactorList b₂ u₂ aux₂ ++ edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm))).trace := by
    have hlhs :
        (cellProj hJ₀ hJ perm u₀ * M₄ * (cellProj hJ₀ hJ perm u₃ * M₃) *
         (cellProj hJ₀ hJ perm u₂ * M₂) * (cellProj hJ₀ hJ perm u₁ * M₁)).trace =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
            listWordProd Y ((edgeFactorList b₄ u₀ aux₄).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) a e) *
          (∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
            listWordProd Y ((edgeFactorList b₃ u₃ aux₃).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) e c) *
          (∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
            listWordProd Y ((edgeFactorList b₂ u₂ aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) c b) *
          (∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
            listWordProd Y ((edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) b a) := by
      rw [trace_mul4_eq_u]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      have hfirst : ∀ (b' : Bool) (u' : Fin J₀ × Fin J) (aux : EdgeAux b' J₀ J) (i j : Fin D),
          sl i ≠ u' →
          listWordProd Y ((edgeFactorList b' u' aux).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) i j = 0 := by
        intro b' u' aux i j hi
        cases b'
        · simp only [edgeFactorList, List.map_singleton, listWordProd, Matrix.mul_one, pushFactorMatrix]
          exact hmul_zero u' Y i j hi
        · simp only [edgeFactorList, List.map_cons, List.map_nil, listWordProd, Matrix.mul_one, pushFactorMatrix]
          rw [Matrix.mul_assoc]; exact hmul_zero u' _ i j hi
      by_cases ha : sl a = u₀
      · by_cases hb : sl b = u₁
        · by_cases hc : sl c = u₂
          · by_cases he : sl e = u₃
            · rw [hmul_app u₀ u₃ b₄ c₄ hζ₄ a e he, hmul_app u₃ u₂ b₃ c₃ hζ₃ e c hc,
                hmul_app u₂ u₁ b₂ c₂ hζ₂ c b hb, hmul_app u₁ u₀ b₁ c₁ hζ₁ b a ha]
            · rw [hmul_zero u₃ M₃ e c he, mul_zero, zero_mul, zero_mul]
              have hz : (∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
                listWordProd Y ((edgeFactorList b₃ u₃ aux₃).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) e c) = 0 :=
                Finset.sum_eq_zero fun aux₃ _ => by rw [hfirst b₃ u₃ aux₃ e c he, mul_zero]
              rw [hz, mul_zero, zero_mul, zero_mul]
          · rw [hmul_zero u₂ M₂ c b hc, mul_zero, zero_mul]
            have hz : (∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
              listWordProd Y ((edgeFactorList b₂ u₂ aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) c b) = 0 :=
              Finset.sum_eq_zero fun aux₂ _ => by rw [hfirst b₂ u₂ aux₂ c b hc, mul_zero]
            rw [hz, mul_zero, zero_mul]
        · rw [hmul_zero u₁ M₁ b a hb, mul_zero]
          have hz : (∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
            listWordProd Y ((edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) b a) = 0 :=
            Finset.sum_eq_zero fun aux₁ _ => by rw [hfirst b₁ u₁ aux₁ b a hb, mul_zero]
          rw [hz, mul_zero]
      · rw [hmul_zero u₀ M₄ a e ha, zero_mul, zero_mul, zero_mul]
        have hz : (∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
          listWordProd Y ((edgeFactorList b₄ u₀ aux₄).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) a e) = 0 :=
          Finset.sum_eq_zero fun aux₄ _ => by rw [hfirst b₄ u₀ aux₄ a e ha, mul_zero]
        rw [hz, zero_mul, zero_mul, zero_mul]
    rw [hlhs]
    have hrhs : ∀ aux₄ aux₃ aux₂ aux₁,
        (listWordProd Y ((edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃ ++
          edgeFactorList b₂ u₂ aux₂ ++ edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm))).trace =
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          listWordProd Y ((edgeFactorList b₄ u₀ aux₄).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) a e *
          listWordProd Y ((edgeFactorList b₃ u₃ aux₃).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) e c *
          listWordProd Y ((edgeFactorList b₂ u₂ aux₂).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) c b *
          listWordProd Y ((edgeFactorList b₁ u₁ aux₁).map (pushFactorMatrix hJ₀ hJ hJ₀D perm)) b a := fun aux₄ aux₃ aux₂ aux₁ => by
      rw [hwp_append, hwp_append, hwp_append, trace_mul4_eq_u]
    have hmul4 : ∀ (f₄ : EdgeAux b₄ J₀ J → ℂ) (f₃ : EdgeAux b₃ J₀ J → ℂ)
        (f₂ : EdgeAux b₂ J₀ J → ℂ) (f₁ : EdgeAux b₁ J₀ J → ℂ),
        (∑ aux₄, f₄ aux₄) * (∑ aux₃, f₃ aux₃) * (∑ aux₂, f₂ aux₂) * (∑ aux₁, f₁ aux₁) =
        ∑ aux₄, ∑ aux₃, ∑ aux₂, ∑ aux₁, f₄ aux₄ * f₃ aux₃ * f₂ aux₂ * f₁ aux₁ := by
      intro f₄ f₃ f₂ f₁
      symm
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hmul4]
    simp only [hrhs, Finset.mul_sum]
    rw [sum4_sum4_comm_u]
    refine Finset.sum_congr rfl fun aux₄ _ => Finset.sum_congr rfl fun aux₃ _ =>
      Finset.sum_congr rfl fun aux₂ _ => Finset.sum_congr rfl fun aux₁ _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  rw [htr_expand]
  simp_rw [← hwt_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun aux₄ _ => Finset.sum_congr rfl fun aux₃ _ =>
    Finset.sum_congr rfl fun aux₂ _ => Finset.sum_congr rfl fun aux₁ _ => by ring

/-- Exact comparison between `geodesicWordMean (D / J₀) nCell m` and `geodesicWordMeanFlatProb pPM m`
at arbitrary word length `k + 1`. -/
theorem geodesicWordMean_sub_flatProb_le {k D J₀ J : ℕ} (hk1 : 1 ≤ k) (hD : 0 < D) (hJ₀ : 0 < J₀) (hD_eq : D = J₀ * (D / J₀))
    {nCell pPM : Fin J₀ × Fin J → ℝ} {m : List (Fin J₀) → ℂ} {ε_p δ₂ M_cum : ℝ}
    (hεp : 0 ≤ ε_p) (hδ₂ : 0 ≤ δ₂) (hM1 : 1 ≤ M_cum)
    (hpa_nn : ∀ u, 0 ≤ nCell u / (D : ℝ)) (hpa_le : ∀ u, nCell u / (D : ℝ) ≤ 1)
    (hpb_nn : ∀ u, 0 ≤ pPM u) (hpb_le : ∀ u, pPM u ≤ 1)
    (hp_diff : ∀ u, |nCell u / (D : ℝ) - pPM u| ≤ ε_p)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm2 : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 α - 1‖ ≤ δ₂)
    (hm_bd : ∀ r : ℕ, r ≤ k + 1 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M_cum)
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
      geodesicWordMeanFlatProb pPM m xs‖ ≤
      (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * (ε_p + δ₂)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let nPM : Fin J₀ × Fin J → ℝ := fun u => pPM u * (D : ℝ)
  have hnPM_div : ∀ u, nPM u / (D : ℝ) = pPM u := fun u => mul_div_cancel_right₀ (pPM u) hDpos.ne'
  have hstep1 : ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
      geodesicWordMean (D / J₀) nPM m (List.ofFn fun i => WordFactor.joint (xs i))‖ ≤
      (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * ε_p) :=
    geodesicWordMean_sub_nBar_le hJ₀ hD_eq hM1 hεp hpa_nn hpa_le
      (fun u => by rw [hnPM_div]; exact hpb_nn u)
      (fun u => by rw [hnPM_div]; exact hpb_le u)
      (fun u => by rw [hnPM_div]; exact hp_diff u) hm_cyc hm_bd xs
  have hstep2 : ‖geodesicWordMean (D / J₀) nPM m (List.ofFn fun i => WordFactor.joint (xs i)) -
      geodesicWordMeanFlatProb pPM m xs‖ ≤
      (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * M_cum ^ (k + 1) * δ₂) := by
    rw [geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nPM m hm_cyc xs]
    unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
    simp only [↓reduceIte, hnPM_div, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun T _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [norm_mul]
    have hc : ‖cumulantProd J₀ m T (fun i => (xs i).1) - cumulantProdFlat J₀ m T (fun i => (xs i).1)‖ ≤
        ((k : ℝ) + 1) * M_cum ^ (k + 1) * δ₂ := by
      have h1 := cumulantProd_sub_flat_le m hδ₂ hM1 hm2 (hm_bd 2 (by omega))
        (fun r _ hr => hm_bd r hr) T (cactusBlocks_length_le T) (fun i => (xs i).1)
      have hlen : (cactusBlocks T).length ≤ k + 1 := cactusBlocks_length_le_n T
      have hlen_r : ((cactusBlocks T).length : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hlen
      calc _ ≤ ((k : ℝ) + 1) * δ₂ * M_cum ^ (k + 1) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hlen_r hδ₂)
              (pow_le_pow_right₀ hM1 hlen) (by positivity) (by positivity))
        _ = ((k : ℝ) + 1) * M_cum ^ (k + 1) * δ₂ := by ring
    have hkw : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
      have hL : ∀ L : List (Finset (Fin (k + 1))),
          ‖(L.map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
        intro L; induction L with
        | nil => simp
        | cons B tl ih =>
          simp only [List.map_cons, List.prod_cons, norm_mul]
          have hB : ‖krewerasBlockWeight pPM xs B‖ ≤ 1 := by
            by_cases hne : B.Nonempty
            · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq pPM xs i₀ hi₀]
              split_ifs
              · rw [Complex.norm_real, Real.norm_of_nonneg (hpb_nn _)]; exact hpb_le _
              · simp
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
          exact (mul_le_mul hB ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact hL _
    exact (mul_le_mul hc hkw (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  calc ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
        geodesicWordMeanFlatProb pPM m xs‖
      ≤ ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
          geodesicWordMean (D / J₀) nPM m (List.ofFn fun i => WordFactor.joint (xs i))‖ +
        ‖geodesicWordMean (D / J₀) nPM m (List.ofFn fun i => WordFactor.joint (xs i)) -
          geodesicWordMeanFlatProb pPM m xs‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- **Exact Product-Measure Integration of `wordTrace` Under `effFactoryMeasure`:**
integrating `w ↦ wordTrace ... w.2.2 Q₀ word w.2.1` against `effFactoryMeasure` integrates out `U₀`
against `coarseHaarMeasure` first, then `perm` against `physicalInterchangeMeasure`! -/
theorem integral_effFactoryMeasure_wordTrace_eq {lam c : ℝ} (hl : 0 < lam)
    (L : ComplexLaboratory lam) {i : ℕ} (hN1 : 1 ≤ L.N i)
    (word : List (WordFactor (effJ0 hl c L i) (effJ hl c L i))) :
    let D := 2 ^ L.N i
    let J₀ := effJ0 hl c L i
    let J := effJ hl c L i
    let hJ₀ := effJ0_pos hl c L i
    let hJ := effJ_pos hl c L i
    let hJ₀D := effJ0_dvd hl c L i
    let Q₀ := effQ0 hl c L i
    let ν := physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) D
    (∫ w, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ word w.2.1 ∂effFactoryMeasure hl c L i) =
      ∫ perm, (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ word U₀ ∂coarseHaarMeasure D J₀) ∂ν := by
  intro D J₀ J hJ₀ hJ hJ₀D Q₀ ν
  have hD2 : 2 ≤ D := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hN1
  have hDpos : 0 < D := by omega
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD2
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  haveI : IsProbabilityMeasure ν :=
    physicalInterchangeMeasure_isProbability lam (effB hl c L i) (effTau hl c L i) D
  haveI : SFinite (law lam D) := inferInstance
  haveI : SFinite (coarseHaarMeasure D J₀) := inferInstance
  haveI : SFinite ν := inferInstance
  have hμ_eq : effFactoryMeasure hl c L i = (law lam D).prod ((coarseHaarMeasure D J₀).prod ν) := rfl
  let g : (Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) × Equiv.Perm (Fin D) → ℂ :=
    fun p => wordTrace hJ₀ hJ hJ₀D p.2 Q₀ word p.1
  have hg_meas : Measurable g := by
    -- `Equiv.Perm (Fin D)` has discrete `⊤` σ-algebra; write `g p = ∑ perm, if p.2 = perm then wordTrace perm ... p.1 else 0`
    have heq : g = fun p => ∑ perm : Equiv.Perm (Fin D),
        if p.2 = perm then wordTrace hJ₀ hJ hJ₀D perm Q₀ word p.1 else 0 := funext fun p => by
      rw [Finset.sum_eq_single p.2]
      · simp [g]
      · intro perm _ hne; simp [hne.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun perm _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurable_snd (show MeasurableSet ({perm} : Set (Equiv.Perm (Fin D))) from trivial)
    · exact (wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ word).measurable.comp measurable_fst
  have hg_int : Integrable g ((coarseHaarMeasure D J₀).prod ν) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable ((‖Q₀‖ + 1) ^ word.length) (ae_of_all _ fun p => ?_)
    exact wordTrace_norm_le hDpos hJ₀ hJ hJ₀D p.2 (by positivity) (by linarith) word p.1
  have hprod_int : Integrable (fun w : FactorySpace D J₀ => g w.2)
      ((law lam D).prod ((coarseHaarMeasure D J₀).prod ν)) :=
    hg_int.comp_snd (law lam D)
  rw [hμ_eq]
  change (∫ w, g w.2 ∂(law lam D).prod ((coarseHaarMeasure D J₀).prod ν)) = _
  rw [integral_prod (fun w => g w.2) hprod_int]; dsimp only; rw [integral_const, probReal_univ, one_smul]
  exact integral_prod_symm g hg_int

/-- Pointwise `O(J₀^{11})` cumulant ceiling on `r ≤ 12` from `coarseArrayDiscrepancy ≤ 1` +
`normCumulantArray_and_cactus_sub_native_supSliceL1_le`. -/
theorem normCumulantArray_le_deg12_of_disc {lam : ℝ} (hl : 0 < lam) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ),
        coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1 →
        ∀ r : ℕ, r ≤ 12 → ∀ α : Fin r → Fin J₀,
          ‖normCumulantArray J₀ m r α‖ ≤ M₀ * (J₀ : ℝ) ^ 11 := by
  -- Extract `supSliceL1` bounds `Cκ_r` for `1 ≤ r ≤ 12`
  have hex : ∀ r : Fin 13, ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin r.val → Fin J₀),
      ‖normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r.val α‖ ≤ C * (J₀ : ℝ) ^ 11 := fun r => by
    rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
    · refine ⟨1, by norm_num, fun hJ₀ α => ?_⟩
      have h0 : r.val = 0 := hr0.symm
      revert α; rw [h0]; intro α; unfold normCumulantArray; rw [coarseCumulant]; simp
    · obtain ⟨⟨Cκ, hCκ, hκ_bd⟩, _⟩ := normCumulantArray_and_cactus_sub_native_supSliceL1_le hl r.val hrpos
      have hqw_nn : 0 ≤ quantileWidthConst hl := by
        have h1 := coarseMeshDiam_le hl (J₀ := 1) one_pos
        have h2 := coarseMeshDiam_nonneg hl (J₀ := 1) one_pos
        simp at h1; linarith
      let C_r : ℝ := (nativeQCumulant_chebRep hl r.val).norm + Cκ * (quantileWidthConst hl) ^ 2
      have hCr : 0 ≤ C_r := add_nonneg ((nativeQCumulant_chebRep hl r.val).norm_nonneg (chebR_pos hl).le) (by positivity)
      refine ⟨C_r, hCr, fun {J₀} hJ₀ α => ?_⟩
      have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
      have hnat_bd : ‖nativeCumulantCellAvg hl hJ₀ r.val α‖ ≤ (nativeQCumulant_chebRep hl r.val).norm := by
        rw [nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ hrpos α, Complex.norm_real, Real.norm_eq_abs]
        have hsum_abs : Summable (fun ns : Fin r.val → ℕ => |(nativeQCumulant_chebRep hl r.val).coeff ns|) :=
          (nativeQCumulant_chebRep hl r.val).summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ns =>
            le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (chebR_gt_one hl).le)
        have hle : ∀ ns : Fin r.val → ℕ,
            |(nativeQCumulant_chebRep hl r.val).coeff ns * ∏ j : Fin r.val, cellCheb hl hJ₀ (ns j) (α j)| ≤
            |(nativeQCumulant_chebRep hl r.val).coeff ns| := fun ns => by
          rw [abs_mul, Finset.abs_prod]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => cellCheb_abs_le_one hl hJ₀ (ns j) (α j))
        calc |∑' ns, _| ≤ ∑' ns, |(nativeQCumulant_chebRep hl r.val).coeff ns * ∏ j : Fin r.val, cellCheb hl hJ₀ (ns j) (α j)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (Summable.of_abs (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle)).norm
          _ ≤ ∑' ns, |(nativeQCumulant_chebRep hl r.val).coeff ns| := (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle).tsum_le_tsum hle hsum_abs
          _ ≤ (nativeQCumulant_chebRep hl r.val).norm := nativeQCumulant_chebRep_tsum_abs_le_norm hl r.val
      have hdiff_bd : ‖normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r.val α -
          nativeCumulantCellAvg hl hJ₀ r.val α‖ ≤ (J₀ : ℝ) ^ (r.val - 1) * (Cκ * (quantileWidthConst hl) ^ 2) := by
        let A := fun βs : Fin r.val → Fin J₀ =>
          normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r.val βs - nativeCumulantCellAvg hl hJ₀ r.val βs
        have hslice := (sliceL1_le_supSliceL1 hJ₀ A (α ⟨0, hrpos⟩)).trans (hκ_bd hJ₀)
        have hsingle : ((J₀ : ℝ)⁻¹ ^ (r.val - 1)) * ‖A α‖ ≤ sliceL1 hJ₀ A (α ⟨0, hrpos⟩) := by
          unfold sliceL1
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (f := fun βs => ‖A βs‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ α, by simp [hrpos]⟩)
        have hd₀ : coarseMeshDiam hl hJ₀ ≤ quantileWidthConst hl := by
          have h1 := coarseMeshDiam_le hl hJ₀
          have hpow : (J₀ : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ₀_ge1 (by norm_num)
          exact h1.trans (mul_le_of_le_one_right hqw_nn hpow)
        have hmul := mul_le_mul_of_nonneg_left (hsingle.trans hslice) (by positivity : (0 : ℝ) ≤ (J₀ : ℝ) ^ (r.val - 1))
        have hcancel : (J₀ : ℝ) ^ (r.val - 1) * (((J₀ : ℝ)⁻¹ ^ (r.val - 1)) * ‖A α‖) = ‖A α‖ := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
        rw [hcancel] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coarseMeshDiam_nonneg hl hJ₀) hd₀ 2) hCκ) (by positivity))
      have htri := norm_le_insert' (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r.val α)
        (nativeCumulantCellAvg hl hJ₀ r.val α)
      have hJpow : (J₀ : ℝ) ^ (r.val - 1) ≤ (J₀ : ℝ) ^ 11 := pow_le_pow_right₀ hJ₀_ge1 (by omega)
      have h1_le_J11 : (1 : ℝ) ≤ (J₀ : ℝ) ^ 11 := one_le_pow₀ hJ₀_ge1
      have hnat_nn : 0 ≤ (nativeQCumulant_chebRep hl r.val).norm :=
        (nativeQCumulant_chebRep hl r.val).norm_nonneg (chebR_pos hl).le
      calc ‖normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r.val α‖
          ≤ (nativeQCumulant_chebRep hl r.val).norm + (J₀ : ℝ) ^ (r.val - 1) * (Cκ * (quantileWidthConst hl) ^ 2) := by
            linarith
        _ ≤ (nativeQCumulant_chebRep hl r.val).norm * (J₀ : ℝ) ^ 11 +
            (J₀ : ℝ) ^ 11 * (Cκ * (quantileWidthConst hl) ^ 2) :=
            add_le_add (le_mul_of_one_le_right hnat_nn h1_le_J11)
              (mul_le_mul_of_nonneg_right hJpow (by positivity))
        _ = C_r * (J₀ : ℝ) ^ 11 := by dsimp only [C_r]; ring
  choose C hCnn hCbd using hex
  let M₀ : ℝ := 1 + ∑ r : Fin 13, C r
  have hM₀_ge1 : 1 ≤ M₀ := by dsimp only [M₀]; linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => hCnn r]
  refine ⟨M₀, hM₀_ge1, fun {J₀} hJ₀ m hdisc r hr α => ?_⟩
  have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have h1_le_J11 : (1 : ℝ) ≤ (J₀ : ℝ) ^ 11 := one_le_pow₀ hJ₀_ge1
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · unfold normCumulantArray; rw [coarseCumulant]; simp; exact mul_nonneg (by linarith) (by positivity)
  · have hmem : r ∈ Finset.Icc 1 coarseCensusMaxDeg := Finset.mem_Icc.mpr ⟨hrpos, by simp [coarseCensusMaxDeg]; omega⟩
    have hproj_le : projEntryNorm (fun βs : Fin r → Fin J₀ =>
        normCumulantArray J₀ m r βs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r βs) ≤ 1 := by
      have hterm := Finset.single_le_sum (f := fun k =>
          projEntryNorm (fun αs : Fin k → Fin J₀ => normMomentArray J₀ m k αs - normMomentArray J₀ (nativeCoarseMoment hl hJ₀) k αs) +
          projEntryNorm (fun αs : Fin k → Fin J₀ => normCumulantArray J₀ m k αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs) +
          ((allRootedCacti k).map fun T =>
            projEntryNorm (fun αs : Fin k → Fin J₀ => cactusArrayVal J₀ m T αs - cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs)).sum)
        (fun k _ => add_nonneg (add_nonneg (projEntryNorm_nonneg _) (projEntryNorm_nonneg _))
          (List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _))
        hmem
      have hnn1 : 0 ≤ projEntryNorm (fun αs : Fin r → Fin J₀ => normMomentArray J₀ m r αs - normMomentArray J₀ (nativeCoarseMoment hl hJ₀) r αs) :=
        projEntryNorm_nonneg _
      have hnn3 : 0 ≤ ((allRootedCacti r).map fun T =>
          projEntryNorm (fun αs : Fin r → Fin J₀ => cactusArrayVal J₀ m T αs - cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs)).sum :=
        List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _
      unfold coarseArrayDiscrepancy at hdisc
      linarith
    have hdiff : ‖normCumulantArray J₀ m r α - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r α‖ ≤ 1 :=
      (Finset.single_le_sum (f := fun βs => ‖normCumulantArray J₀ m r βs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r βs‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ α)).trans hproj_le
    have hnat := hCbd ⟨r, by omega⟩ hJ₀ α
    have hCle : C ⟨r, by omega⟩ ≤ ∑ j : Fin 13, C j :=
      Finset.single_le_sum (fun j _ => hCnn j) (Finset.mem_univ (⟨r, by omega⟩ : Fin 13))
    have htri := norm_le_insert' (normCumulantArray J₀ m r α) (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r α)
    calc ‖normCumulantArray J₀ m r α‖
        ≤ 1 + C ⟨r, by omega⟩ * (J₀ : ℝ) ^ 11 := by linarith
      _ ≤ 1 * (J₀ : ℝ) ^ 11 + (∑ j : Fin 13, C j) * (J₀ : ℝ) ^ 11 :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_right hCle (by positivity))
      _ = M₀ * (J₀ : ℝ) ^ 11 := by dsimp only [M₀]; ring

private theorem wtPM_pos_pos_u {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (u : Fin J₀ × Fin J) :
    0 < wtPM_pos hl hJ₀ hJ τ b u := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hr0 : ∀ k : ℕ, 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) := fun _ => (Real.exp_pos _).le
  have hr1 : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) < 1 := fun _ =>
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  have hJ₀_le1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)
  have hf_nn : ∀ k : ℕ, 0 ≤ poissonWeight τ (k + 1) *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := fun k =>
    mul_nonneg (poissonWeight_nonneg hτ.le _) (setIntegral_nonneg measurableSet_Ioc fun x hx =>
      setIntegral_nonneg measurableSet_Ioc fun y hy =>
        (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ u.1 hx)
          (coarseCellSet_subset_Icc hl hJ u.2 hy)).le)
  have hsum : Summable (fun k : ℕ => poissonWeight τ (k + 1) *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) := by
    refine ((poissonWeight_summable τ).comp_injective Nat.succ_injective).of_nonneg_of_le hf_nn fun k =>
      mul_le_of_le_one_right (poissonWeight_nonneg hτ.le _) ?_
    have hcont := mehlerKernel_continuousOn hl (hr0 k) (hr1 k)
    have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 k) (hr1 k) measurableSet_Ioc
      (coarseCellSet_subset_Icc hl hJ u.2) (g := fun _ => (1 : ℝ)) continuousOn_const
    simp only [mul_one] at hco
    calc _ ≤ ∫ x in coarseCellSet hl hJ₀ u.1, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ u.1))
            (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
          have h1 : (∫ y, mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ) = 1 := by
            simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 k) (hr1 k) 0 (coarseCellSet_subset_Icc hl hJ₀ u.1 hx)
          rw [← h1]
          exact setIntegral_le_integral
            (qLaw_integrable_of_continuousOn hl (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
              ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, hy⟩))
            ((qLaw_ae_mem_Icc hl).mono fun y hy => (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ u.1 hx) hy).le)
      _ = (J₀ : ℝ)⁻¹ := by
          have h1 : (∫ x in coarseCellSet hl hJ₀ u.1, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ u.1 x ∂μ := by
            unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
          rw [h1]; exact integral_coarseCellInd hl hJ₀ u.1
      _ ≤ 1 := hJ₀_le1
  have hle : poissonWeight τ 1 *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ ≤ wtPM_pos hl hJ₀ hJ τ b u :=
    hsum.le_tsum 0 (fun k _ => hf_nn k)
  refine lt_of_lt_of_le ?_ hle
  have hpw : 0 < poissonWeight τ 1 := by unfold poissonWeight; positivity
  refine mul_pos hpw ?_
  have hcont0 := mehlerKernel_continuousOn hl (hr0 0) (hr1 0)
  have hcomp : IsCompact (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)).Nonempty := by
    have ha := (bohr_raw_radius_lt_wall hl).1
    exact ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont0
  set c₀ : ℝ := mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x₀ y₀
  have hc₀_pos : 0 < c₀ := mehlerKernel_pos_Icc hl (hr0 0) (hr1 0) hx₀ hy₀
  have hco0 := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 0) (hr1 0) measurableSet_Ioc
    (coarseCellSet_subset_Icc hl hJ u.2) (g := fun _ => (1 : ℝ)) continuousOn_const
  simp only [mul_one] at hco0
  have hint_const : ∀ {K : ℕ} (hK : 0 < K) (α : Fin K) (c : ℝ),
      (∫ x in coarseCellSet hl hK α, c ∂μ) = c * (K : ℝ)⁻¹ := fun {K} hK α c => by
    have h1 : (∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ) = (K : ℝ)⁻¹ := by
      have h2 : (∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hK α x ∂μ := by
        unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
      rw [h2]; exact integral_coarseCellInd hl hK α
    calc (∫ x in coarseCellSet hl hK α, c ∂μ)
        = ∫ x in coarseCellSet hl hK α, c * (1 : ℝ) ∂μ := by simp
      _ = c * ∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ := MeasureTheory.integral_const_mul c _
      _ = c * (K : ℝ)⁻¹ := by rw [h1]
  have hlow : c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ≤
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := by
    calc c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹
        = ∫ x in coarseCellSet hl hJ₀ u.1, (c₀ * (J : ℝ)⁻¹) ∂μ := (hint_const hJ₀ u.1 _).symm
      _ ≤ ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
            mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((hco0.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ u.1))
            measurableSet_Ioc fun x hx => ?_
          rw [← hint_const hJ u.2 c₀]
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((hcont0.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
              ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, hy⟩).integrableOn_compact isCompact_Icc |>.mono_set
                (coarseCellSet_subset_Icc hl hJ u.2))
            measurableSet_Ioc fun y hy =>
              hmin (show (x, y) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
                  Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from
                ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, coarseCellSet_subset_Icc hl hJ u.2 hy⟩)
  have hpos_low : 0 < c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ := by
    have : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
    have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    positivity
  exact lt_of_lt_of_le hpos_low hlow

set_option maxHeartbeats 6000000 in
/-- **Master Fast Value-Level Transfer (`physMeanMap` vs `modelFourCycleFlat` on `wtPM_pos`):**
eventually on the selected dyadic schedule for every sublogarithmic `hSeq`:
(1) `1 / 2 ≤ 1 + symC sd_PM u w x x` for all `‖x‖ ≤ r_0` (`r_0 := min (chartFixedRadius A* G*) 1`),
(2) `‖flatA_PM u w x‖ ≤ (A* + 1) * ‖x‖` and `|flatGammaSymm_PM u w x y| ≤ 2 * (G* + 1) * ‖x‖ * ‖y‖`,
(3) `‖physMeanMap ... i ξ - (modelFourCycleFlat ... sd_PM ξ - natVec)‖ ≤ D_i ^ (-1/10)` for all `‖ξ‖ ≤ r_0`! -/
theorem physMeanMap_sub_modelFourCycleFlat_fast
    {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {s : ℕ} (hs : 2 ≤ s)
    (published : MeckesMeckesCor17) (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    let A_star := effAStar hl hs
    let G_star := effGStar hl hs
    let r₀ := min (chartFixedRadius A_star G_star) 1
    ∀ᶠ i in atTop,
      let h := hSeq i
      let hJ := effJ_pos hl c L i
      let pPM := wtPM_pos hl (effJ0_pos hl c L i) hJ (effTau hl c L i) (effB hl c L i)
      let m := coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)
      let sdPM := flatSymData hl (s := s) (h := h) hJ pPM m
      let natVec : HsHead s h := (HsHead.toSubEquiv s h).symm (nativeFourCycleTarget hl h 0)
      (∀ u w (x : HsHead s h), ‖x‖ ≤ r₀ → (1 / 2 : ℝ) ≤ 1 + symC sdPM u w x x) ∧
      (∀ u w (x : HsHead s h), ‖flatA hl (s := s) (h := h) hJ pPM m u w x‖ ≤ (A_star + 1) * ‖x‖) ∧
      (∀ u w (x y : HsHead s h), |flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x y| ≤ 2 * (G_star + 1) * ‖x‖ * ‖y‖) ∧
      (∀ ξ : HsHead s h, ‖ξ‖ ≤ r₀ →
        ‖physMeanMap (c := c) hl L s hSeq A_star G_star i ξ -
          (modelFourCycleFlat hl (s := s) (h := h) hJ pPM m ξ - natVec)‖ ≤
        (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(1 / 10 : ℝ))) := by
  intro A_star G_star r₀
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs).le
  have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs).le
  have hr₀_pos : 0 < r₀ := lt_min (chartFixedRadius_pos A_star G_star) one_pos
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have hr₀_leR : r₀ ≤ chartFixedRadius A_star G_star := min_le_left _ _
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  let Mbar := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar_ge1
  let C_dr : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
  have hCdr_nn : 0 ≤ C_dr := by dsimp only [C_dr]; positivity
  obtain ⟨C_Z, hCZ_pos, hZ_bd⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  obtain ⟨C_B, hCB_pos, hB_bd⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_pos.le hA_nn hG_nn
  obtain ⟨M₀, hM₀_ge1, hM₀_bd⟩ := normCumulantArray_le_deg12_of_disc hl
  obtain ⟨Cw4, Pw4, hCw4_nn, hCw4⟩ := wordErrBound_le_poly Mbar hMbar_ge1 4
  obtain ⟨Cw6, Pw6, hCw6_nn, hCw6⟩ := wordErrBound_le_poly Mbar hMbar_ge1 6
  obtain ⟨Cw12, Pw12, hCw12_nn, hCw12⟩ := wordErrBound_le_poly Mbar hMbar_ge1 12
  -- Also extract uniform `wordErrBound_le_poly` for all `k ≤ 12` via a single max polynomial
  have hCw_all : ∃ (Cw : ℝ) (Pw : ℕ), 0 ≤ Cw ∧ ∀ k : ℕ, k ≤ 12 → ∀ J₀ : ℕ, 1 ≤ J₀ →
      wordErrBound J₀ Mbar k ≤ Cw * (J₀ : ℝ) ^ Pw := by
    have hex : ∀ k : Fin 13, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧ ∀ J₀ : ℕ, 1 ≤ J₀ → wordErrBound J₀ Mbar k.val ≤ C * (J₀ : ℝ) ^ P :=
      fun k => wordErrBound_le_poly Mbar hMbar_ge1 k.val
    choose C P hCnn hCbd using hex
    let Pw : ℕ := Finset.univ.sup P
    let Cw : ℝ := ∑ k : Fin 13, C k
    refine ⟨Cw, Pw, Finset.sum_nonneg fun k _ => hCnn k, fun k hk J₀ hJ₀ => ?_⟩
    have hJ₀1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
    have h1 := hCbd ⟨k, by omega⟩ J₀ hJ₀
    have h2 : C ⟨k, by omega⟩ ≤ Cw := Finset.single_le_sum (fun j _ => hCnn j) (Finset.mem_univ _)
    have h3 : (J₀ : ℝ) ^ P ⟨k, by omega⟩ ≤ (J₀ : ℝ) ^ Pw :=
      pow_le_pow_right₀ hJ₀1 (Finset.le_sup (Finset.mem_univ (⟨k, by omega⟩ : Fin 13)))
    exact h1.trans (mul_le_mul h2 h3 (by positivity) (Finset.sum_nonneg fun j _ => hCnn j))
  obtain ⟨CwA, PwA, hCwA_nn, hCwA⟩ := hCw_all
  -- Universal cactus cardinality ceiling for `k ≤ 12` (opaque `obtain` so `ring`/`linarith` never expand!)
  obtain ⟨K_cac, hKcac_def⟩ : ∃ x : ℝ, x = ∑ k : Fin 13, (Fintype.card (RootedCactus (k.val + 1)) : ℝ) + 1 := ⟨_, rfl⟩
  have hKcac_ge1 : 1 ≤ K_cac := by rw [hKcac_def]; linarith [Finset.sum_nonneg fun (k : Fin 13) (_ : k ∈ Finset.univ) => Nat.cast_nonneg (α := ℝ) (Fintype.card (RootedCactus (k.val + 1)))]
  -- Polynomial exponent budgets (all `D^{o(1)}`!)
  let P_h : ℕ := 4 * s + 64
  let P_K : ℕ := max (Pw4 + Pw6 + PwA + 160) 160
  -- Master big constants (opaque `obtain` so `ring` never stack-overflows expanding nested `let` powers!)
  obtain ⟨C_G, hCG_def⟩ : ∃ x : ℝ, x = (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 := ⟨_, rfl⟩
  have hCG_nn : 0 ≤ C_G := by rw [hCG_def]; exact mul_nonneg ((nativeG4_chebRep hl).norm_nonneg (chebR_pos hl).le) (pow_nonneg (qHermiteConst_pos hl).le 4)
  obtain ⟨C_A_err, hCA_def⟩ : ∃ x : ℝ, x = 4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dr * (1 + Cw4) +
    4 * C_dr * K_cac * 4 * M₀ ^ 4 * 3 := ⟨_, rfl⟩
  obtain ⟨C_G_err, hCGerr_def⟩ : ∃ x : ℝ, x = 6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dr ^ 2 * (1 + Cw6) +
    16 * C_dr ^ 2 * K_cac * 6 * M₀ ^ 6 * 3 := ⟨_, rfl⟩
  obtain ⟨C_C_err, hCC_def⟩ : ∃ x : ℝ, x = C_G_err + (2 * A_star + 2) * C_A_err := ⟨_, rfl⟩
  obtain ⟨C_αβ_err, hCαβ_def⟩ : ∃ x : ℝ, x = (1 + A_star) * (2 * C_C_err) + 2 * C_A_err + 2 * C_C_err := ⟨_, rfl⟩
  let M_real_ceil : ℝ := factoryNormCeil Mbar (A_star * chartFixedRadius A_star G_star)
    (C_Z * (max (Mbar + 1) 3) ^ 3 * chartFixedRadius A_star G_star)
  let M_det_ceil : ℝ := (2 * (2 + A_star)) * (Mbar + 1) + 2 * C_Z * (Mbar + 1) ^ 3
  obtain ⟨M_op, hMop_def⟩ : ∃ x : ℝ, x = max M_real_ceil M_det_ceil + 1 := ⟨_, rfl⟩
  have hMop_ge1 : 1 ≤ M_op := by
    have : 0 ≤ max M_real_ceil M_det_ceil := le_trans (by dsimp only [M_det_ceil]; positivity) (le_max_right _ _)
    rw [hMop_def]; linarith
  obtain ⟨C_diffM, hCdiffM_def⟩ : ∃ x : ℝ, x = C_αβ_err * (Mbar + 1 + C_Z * (Mbar + 1) ^ 3) +
    (2 * (2 + A_star)) * (2 * Mbar + 3) + 2 * C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3) := ⟨_, rfl⟩
  obtain ⟨C_pieceA, hCpieceA_def⟩ : ∃ x : ℝ, x = 4 * C_G * M_op ^ 3 * C_diffM + 1 := ⟨_, rfl⟩
  obtain ⟨B_wt_det, hBwtdet_def⟩ : ∃ x : ℝ, x = 4 * (2 * (2 + A_star)) * (C_dr + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C_stepB_wt, hCstepB_def⟩ : ∃ x : ℝ, x = 16 * C_dr * B_wt_det ^ 4 * (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C_bad_tot, hCbad_def⟩ : ∃ x : ℝ, x = C_B + 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 +
    16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12 + 1 := ⟨_, rfl⟩
  have hCA_nn : 0 ≤ C_A_err := by rw [hCA_def]; positivity
  have hCGerr_nn : 0 ≤ C_G_err := by rw [hCGerr_def]; positivity
  have hCC_nn : 0 ≤ C_C_err := by rw [hCC_def]; positivity
  have hCαβ_nn : 0 ≤ C_αβ_err := by rw [hCαβ_def]; positivity
  have hCdiffM_nn : 0 ≤ C_diffM := by rw [hCdiffM_def]; positivity
  have hCpieceA_nn : 0 ≤ C_pieceA := by rw [hCpieceA_def]; positivity
  have hBwt_nn : 0 ≤ B_wt_det := by rw [hBwtdet_def]; positivity
  have hCstepB_nn : 0 ≤ C_stepB_wt := by rw [hCstepB_def]; positivity
  have hCbad_nn : 0 ≤ C_bad_tot := by rw [hCbad_def]; positivity
  -- Limits:
  -- 1. Subpower `((h+1)^{4*s+8+P_h} * K^{P_K+12}) * D^{-1/40} → 0` (since `1/8 - 1/10 = 1/40`!)
  have hlim_fast := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 8 + P_h) (P_K + 12) 0 (show (0 : ℝ) < 1 / 40 by norm_num)
  -- 2. Superpolynomial bad-event probability `D^2 * μ(Gᶜ) → 0`
  have hlim_bad := eff_good_chart_conc_compl_superpoly hl hs published hc L hSeq 2
  -- 3. `((h+1)^{4*s+8+P_h} * K^{P_K+12}) * D^{-1} → 0` (to absorb bad-event ceiling into `D^2 * μ(Gᶜ)`)
  have hlim_bad_poly := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 8 + P_h) (P_K + 12) 0 (show (0 : ℝ) < 1 by norm_num)
  -- 4. `D^{-1/10} → 0`
  have hlim_D10 : Tendsto (fun i => (D i : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp hDr_top
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    prefixReady_eventually hl hc L, eff_deltaPM_le_rpow_eventually hl hc L,
    eff_nMin_lower_eventually hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (16 : ℝ)),
    eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 4 by norm_num),
    hlim_fast.eventually (Iic_mem_nhds (show (0 : ℝ) < (1 / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1))) by positivity)),
    hlim_bad.eventually (Iic_mem_nhds (show (0 : ℝ) < (1 / (4 * C_bad_tot + 4)) by positivity)),
    hlim_bad_poly.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hlim_D10.eventually (Iic_mem_nhds (show (0 : ℝ) < (1 / 4 : ℝ) by norm_num))]
    with i heff hsel hpr hδPM hnMin hε1 hD16 hK14 hfast_i hbad_i hbadp_i hD10_i
  intro h hJ pPM m sdPM natVec
  have hDpos : (0 : ℝ) < (D i : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D i : ℝ) := by linarith
  have hN1 : 1 ≤ L.N i := by
    by_contra h0; push_neg at h0
    have hN0 : L.N i = 0 := by omega
    have hD1' : (D i : ℝ) = 1 := by dsimp only [D]; rw [hN0]; norm_num
    linarith
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
  let J₀ := effJ0 hl c L i
  let J := effJ hl c L i
  let hJ₀ := effJ0_pos hl c L i
  let hJ₀D := effJ0_dvd hl c L i
  let hJD := effJ_dvd hl c L i
  let Q₀ := effQ0 hl c L i
  let nBar := effMeanCount hl c L i
  let μ := effFactoryMeasure hl c L i
  haveI : IsProbabilityMeasure μ := effFactoryMeasure_isProbability hl c L hN1
  have hK_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = (J₀ : ℝ) * (J : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := by
    have : 1 ≤ J₀ * J := Nat.mul_pos hJ₀ hJ; exact_mod_cast this
  have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hJ₀_leK : (J₀ : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hJ)
  have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hD_eq : 2 ^ L.N i = J₀ * (2 ^ L.N i / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hn0_pos : 0 < 2 ^ L.N i / J₀ := Nat.div_pos (Nat.le_of_dvd hDnat hJ₀D) hJ₀
  -- Calibration & discrepancy of `effQ0`
  have hcal : CoarseBlockCalibrated hJ₀D Q₀ := by
    obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        CoarseBlockCalibrated hd2 (selectedQ0 hl c L i) → CoarseBlockCalibrated hd1 (effQ0 hl c L i) := by
      intro _ _ h1 _ _ h'; subst h1; exact h'
    exact hgen heff.2.1 hJ₀D hdiv_s hcal_s
  have hdisc1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1 := by
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂)
        (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        coarseArrayDiscrepancy J₀₂ (coarseMoment hd2 (selectedQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₂) ≤
          selectedEpsilonTotal hl L i →
        coarseArrayDiscrepancy J₀₁ (coarseMoment hd1 (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₁) ≤
          selectedEpsilonTotal hl L i := by
      intro _ _ h1 _ _ _ _ h'; subst h1; exact h'
    refine (hgen heff.2.1 hJ₀ (Nat.two_pow_pos _) hJ₀D
      (by simpa [Quenched.dimension] using hpr.2.1.choose) ?_).trans hε1
    have hdiv_sel : 2 ^ selectedStage hl L i ∣ Quenched.dim (L.N i) := hpr.2.1.choose
    have hdiv2 : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i := by simpa [Quenched.dimension] using hdiv_sel
    have hq_eq : selectedQ0 hl c L i =
        reindexDim (Quenched.dimension (L.N i)) (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      unfold selectedQ0; rw [dif_pos hpr]
    have hm_eq : coarseMoment hdiv2 (selectedQ0 hl c L i) =
        coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      funext αs; rw [hq_eq]
      have hre : ∀ {D₁ D₂ : ℕ} (h1 : D₁ = D₂) (ha : 2 ^ selectedStage hl L i ∣ D₁) (hb : 2 ^ selectedStage hl L i ∣ D₂)
          (Q : CMatrix (Fin D₁) (Fin D₁)), coarseMoment hb (reindexDim h1 Q) αs = coarseMoment ha Q αs := by
        intro _ _ h1 _ _ _; subst h1; rfl
      exact hre (Quenched.dimension (L.N i)) hdiv_sel hdiv2 _
    rw [hm_eq]; unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hQ0_herm : Q₀.IsHermitian := hcal.1
  have hQ0_norm : ‖Q₀‖ ≤ Mbar := hsel.1.2.2.2.2.2.2.2.2.2
  have hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]) := coarseMoment_cyclic hJ₀D Q₀
  have hm2_diff : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 α - 1‖ ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun α => by
    have h12 := (coarseBlockCalibrated_cumulant1_and_2 hDnat hJ₀ hJ₀D hcal).2 α
    rw [h12, sub_sub_cancel_left, norm_neg]
    split_ifs
    · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hcast : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
        have h1 : (D i : ℝ) = (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq
        field_simp [(by positivity : (J₀ : ℝ) ≠ 0)]; linarith
      rw [hcast, div_pow, inv_div]
      have hJ0_bd : (J₀ : ℝ) ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := hJ₀_leK.trans hK14
      have hsq : (J₀ : ℝ) ^ 2 ≤ (D i : ℝ) ^ (1 / 2 : ℝ) := by
        calc (J₀ : ℝ) ^ 2 ≤ ((D i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_bd 2
          _ = (D i : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
      calc (J₀ : ℝ) ^ 2 / (D i : ℝ) ^ 2
          ≤ (D i : ℝ) ^ (1 / 2 : ℝ) / (D i : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = (D i : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (D i : ℝ) 2, ← Real.rpow_sub hDpos]; norm_num
        _ ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    · rw [norm_zero]; positivity
  -- Properties of `pPM` and `nBar`
  have hτ_pos : 0 < effTau hl c L i := by
    rw [heff.2.2.2.2.2]; exact slowScheduleTau_pos _
  have hb_pos : 0 < effB hl c L i := by
    rw [heff.2.2.2.2.1]; exact slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
  have hpPM_nn : ∀ z, 0 ≤ pPM z := fun z => wtPM_pos_nonneg hl hJ₀ hJ hτ_pos.le hb_pos z
  have hpPM_pos : ∀ z, 0 < pPM z := fun z => wtPM_pos_pos_u hl hJ₀ hJ hτ_pos hb_pos z
  have hpPM_le1 : ∀ z, pPM z ≤ 1 := fun z => wtPM_pos_le_one hl hJ₀ hJ hτ_pos.le hb_pos z
  have hnBar_nn : ∀ u, 0 ≤ nBar u / (D i : ℝ) := fun u => div_nonneg (interchangeMeanCount_nonneg _ _ _ u) hDpos.le
  haveI : IsProbabilityMeasure (physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i)) :=
    physicalInterchangeMeasure_isProbability lam _ _ _
  have hnBar_le1 : ∀ u, nBar u / (D i : ℝ) ≤ 1 := fun u => by
    have hsum := interchangeMeanCount_sum hJ₀ hJ (physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i))
    exact (div_le_one hDpos).mpr ((Finset.single_le_sum (fun v _ => interchangeMeanCount_nonneg hJ₀ hJ _ v) (Finset.mem_univ u)).trans_eq hsum)
  have hδPM_pt : ∀ u, |nBar u / (D i : ℝ) - pPM u| ≤ (D i : ℝ) ^ (-(1 / 2 : ℝ)) := fun u =>
    (Finset.single_le_sum (f := fun v => |nBar v / (D i : ℝ) - pPM v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans hδPM
  -- Good event `G` on `FactorySpace (2^L.N i) J₀`
  let G : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w.2.2 w.2.1 ∧
      pureCellConcEvent hJ₀ hJ hJ₀D w.2.2 Q₀ ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}
  have hμGc_le : (μ Gᶜ).toReal ≤ (1 / (4 * C_bad_tot + 4)) * (D i : ℝ) ^ (-(2 : ℝ)) := by
    have h1 : (D i : ℝ) ^ 2 * (μ Gᶜ).toReal ≤ 1 / (4 * C_bad_tot + 4) := hbad_i
    calc (μ Gᶜ).toReal = (D i : ℝ) ^ 2 * (μ Gᶜ).toReal * ((D i : ℝ) ^ 2)⁻¹ := by
          field_simp [hDpos.ne']
      _ ≤ (1 / (4 * C_bad_tot + 4)) * ((D i : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / (4 * C_bad_tot + 4)) * (D i : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_natCast (D i : ℝ) 2, ← Real.rpow_neg hDpos.le]; norm_num
  -- `G` is NONEMPTY since `μ(Gᶜ) < 1 = μ(univ)`!
  have hG_nonempty : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcompl : Gᶜ = Set.univ := by rw [hemp, Set.compl_empty]
    have h1 : (μ Gᶜ).toReal = 1 := by rw [hcompl, measure_univ]; simp
    have h2 : (1 / (4 * C_bad_tot + 4)) * (D i : ℝ) ^ (-(2 : ℝ)) < 1 := by
      have hDneg : (D i : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
        calc (D i : ℝ) ^ (-(2 : ℝ)) ≤ (D i : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      have hc1 : 1 / (4 * C_bad_tot + 4) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc _ ≤ (1 / (4 * C_bad_tot + 4)) * 1 := mul_le_mul_of_nonneg_left hDneg (by positivity)
        _ < 1 := by linarith
    linarith
  -- Key master scalar factor bounds:
  have hfast_big : ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 40 : ℝ)) ≤
      1 / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)) := by
    simpa [h, J₀, J, D, pow_zero, mul_one] using hfast_i
  have hfast_bd : ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 40 : ℝ)) ≤
      1 / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)) := by
    have hp1 : ((h : ℝ) + 1) ^ P_h ≤ ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) := pow_le_pow_right₀ h1h (by omega)
    have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ P_K ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := pow_le_pow_right₀ hK_ge1 (by omega)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (by positivity)).trans hfast_big
  have hbadp_big : ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
    simpa [h, J₀, J, D, pow_zero, mul_one] using hbadp_i
  -- Helper: on any `w ∈ G`, prove `‖measA - flatA‖`, `‖measGamma - flatGammaRaw‖`, `|chartCBilin - symC_PM|`!
  let nStar : ℝ := (D i : ℝ) ^ (61 / 64 : ℝ)
  have hnStar_pos : 0 < nStar := Real.rpow_pos_of_pos hDpos _
  have hD_div_nStar : (D i : ℝ) / nStar = (D i : ℝ) ^ (3 / 64 : ℝ) := by
    dsimp only [nStar]
    conv_lhs => arg 1; rw [← Real.rpow_one (D i : ℝ)]
    rw [← Real.rpow_sub hDpos]; congr 1; norm_num
  have hsub_on_G : ∀ w ∈ G,
      let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w.2.2
      let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀
      let Q_mat := unblocks sl Q_base
      (∀ u, Nonempty (FibreOf sl u)) ∧
      (∀ (x : HsHead s h) (u v : Fin J₀ × Fin J),
        ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v -
          flatA hl (s := s) (h := h) hJ pPM m u v x‖ ≤
        C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖) ∧
      (∀ (x : HsHead s h) (u v : Fin J₀ × Fin J),
        ‖((measGamma (FibreOf sl) (D i : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v : ℝ) : ℂ) -
          flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v‖ ≤
        C_G_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2) := by
    intro w hw
    rcases hw with ⟨hgood, hch, hpure⟩
    rcases hgood with ⟨href, hocc, hhaar⟩
    intro sl Q_base Q_mat
    let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u)
    let Y_mat := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
    let Y_blk := asBlocks sl Y_mat
    have hsize : ∀ u : Fin J₀ × Fin J, nStar ≤ nCell u := hnMin.2 w.2.2 hocc
    have hne : ∀ u : Fin J₀ × Fin J, Nonempty (FibreOf sl u) := fun u => by
      have hcard_pos : (0 : ℝ) < (Fintype.card (FibreOf sl u) : ℝ) := lt_of_lt_of_le hnStar_pos (hsize u)
      have hpos : 0 < Fintype.card (FibreOf sl u) := by exact_mod_cast hcard_pos
      exact Fintype.card_pos_iff.mp hpos
    have hdim : ∑ u : Fin J₀ × Fin J, nCell u = (D i : ℝ) := by
      dsimp only [D, nCell, Joint.size]
      have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ L.N i := by
        simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
      exact_mod_cast hcard
    have hcell_pos : ∀ u, 0 < nCell u / (D i : ℝ) := fun u => div_pos (lt_of_lt_of_le hnStar_pos (hsize u)) hDpos
    have hcell_le1 : ∀ u, nCell u / (D i : ℝ) ≤ 1 := fun u =>
      (div_le_one hDpos).mpr ((Finset.single_le_sum (fun v _ => Nat.cast_nonneg (α := ℝ) (Fintype.card (FibreOf sl v)))
        (Finset.mem_univ u)).trans_eq hdim)
    have hcell_diff : ∀ u, |nCell u / (D i : ℝ) - pPM u| ≤ 2 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun u => by
      have h1 : |nCell u / (D i : ℝ) - nBar u / (D i : ℝ)| ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have ho := hocc.2 u
        dsimp only [nCell, Joint.size] at *
        have hsub : ((Fintype.card (FibreOf sl u) : ℝ) / (D i : ℝ)) - nBar u / (D i : ℝ) =
            ((Fintype.card (FibreOf sl u) : ℝ) - nBar u) / (D i : ℝ) := by ring
        rw [hsub, abs_div, abs_of_pos hDpos]
        have hocc_eq : |((Fintype.card (FibreOf sl u) : ℝ) - nBar u)| ≤ factoryOccTol L.N i * (D i : ℝ) :=
          ho.trans (mul_le_mul_of_nonneg_left ((div_le_one hDpos).mp (hnBar_le1 u)) (by unfold factoryOccTol; positivity))
        calc _ ≤ (factoryOccTol L.N i * (D i : ℝ)) / (D i : ℝ) := div_le_div_of_nonneg_right hocc_eq hDpos.le
          _ = factoryOccTol L.N i := mul_div_cancel_right₀ _ hDpos.ne'
          _ = (D i : ℝ) ^ (-(1 / 8 : ℝ)) := rfl
      have h2 : |nBar u / (D i : ℝ) - pPM u| ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
        (hδPM_pt u).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
      exact (abs_sub_le (nCell u / (D i : ℝ)) (nBar u / (D i : ℝ)) (pPM u)).trans (by linarith)
    have hδ4_bd : (D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        (1 + Cw4) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hcast : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
        have h1 : (D i : ℝ) = (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq
        field_simp [(by positivity : (J₀ : ℝ) ≠ 0)]; linarith
      rw [hcast, div_pow, div_div_eq_mul_div, mul_comm (wordErrBound J₀ Mbar 4)]
      have hw := hCw4 J₀ hJ₀
      have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast (D i : ℝ) 2, ← Real.rpow_neg hDpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have h2 : (J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 4 / (D i : ℝ) ^ 2 ≤
          Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [div_eq_mul_inv]
        calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 4) * ((D i : ℝ) ^ 2)⁻¹
            ≤ ((J₀ : ℝ) ^ 2 * (Cw4 * (J₀ : ℝ) ^ Pw4)) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
          _ = Cw4 * (J₀ : ℝ) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [pow_add]; ring
          _ ≤ Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ₀_leK _) hCw4_nn) (by positivity)
      have h1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK_ge1)
      linarith
    have hδ6_bd : (D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        (1 + Cw6) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hcast : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
        have h1 : (D i : ℝ) = (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq
        field_simp [(by positivity : (J₀ : ℝ) ≠ 0)]; linarith
      rw [hcast, div_pow, div_div_eq_mul_div, mul_comm (wordErrBound J₀ Mbar 6)]
      have hw := hCw6 J₀ hJ₀
      have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast (D i : ℝ) 2, ← Real.rpow_neg hDpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have h2 : (J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 6 / (D i : ℝ) ^ 2 ≤
          Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [div_eq_mul_inv]
        calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 6) * ((D i : ℝ) ^ 2)⁻¹
            ≤ ((J₀ : ℝ) ^ 2 * (Cw6 * (J₀ : ℝ) ^ Pw6)) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
          _ = Cw6 * (J₀ : ℝ) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [pow_add]; ring
          _ ≤ Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ₀_leK _) hCw6_nn) (by positivity)
      have h1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK_ge1)
      linarith
    have hDpowH : (D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
      unfold factoryHaarTol; rw [← Real.rpow_add hDpos]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have hDpowP : ((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2 * (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    refine ⟨hne, fun x u v => ?_, fun x u v => ?_⟩
    · -- `‖measA Q_base Z_Q - flatA pPM‖`
      have hcal_A := (measA_and_measGamma_calib_diff_le hl hJ₀ hJ hMbar_pos.le hnStar_pos hCZ_pos.le nBar Q₀ w.2.2 w.2.1
        ⟨href, hocc, hhaar⟩ hsize (hZ_bd hJ₀ hJ w.2.2 x.toSub.property).1 (hZ_bd hJ₀ hJ w.2.2 x.toSub.property).2).1
      have hraw_A := (meas_raw_sub_model_schur_le published hl hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 hQ0_herm
        (t := (D i : ℝ) ^ (-(3 / 8 : ℝ))) (C_dress := C_dr * ((h : ℝ) + 1) ^ 8)
        hMbar_pos hQ0_norm hnStar_pos (Real.rpow_nonneg hDpos.le _) (by positivity)
        hsize w.2.1 hpure x.toSub.property (fun a b c' d' => norm_cellDressedTensor_le hl hJ (s := s) x.toSub.val a b c' d')).1
      have hmod_A := (modelA_and_modelGamma_sub_flat_le hl hJ₀ hJ hD_eq
        (ε_p := 2 * (D i : ℝ) ^ (-(1 / 8 : ℝ))) (δ₂ := (D i : ℝ) ^ (-(1 / 8 : ℝ)))
        (M_cum := M₀ * (J₀ : ℝ) ^ 11) (by positivity) (by positivity)
        (le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1)))
        hcell_pos hcell_le1 hpPM_pos hpPM_le1 hcell_diff hm_cyc hm2_diff
        (fun r hr α => hM₀_bd hJ₀ m hdisc1 r (by omega) α) x u v).1
      have h1 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hcal_A
      have h2 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hraw_A
      have htri : ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v -
            flatA hl (s := s) (h := h) hJ pPM m u v x‖ ≤
          ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v -
            measA (FibreOf sl) (D i : ℝ) Y_blk (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Y_mat)) u v‖ +
          ‖measA (FibreOf sl) (D i : ℝ) Y_blk (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Y_mat)) u v -
            modelAMat hl (D := 2 ^ L.N i) hJ nCell m x.toSub.val u v‖ +
          ‖modelAMat hl (D := 2 ^ L.N i) hJ nCell m x.toSub.val u v -
            flatA hl (s := s) (h := h) hJ pPM m u v x‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (modelAMat hl (D := 2 ^ L.N i) hJ nCell m x.toSub.val u v) _).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
      have hb1 : 4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 3 *
            ((D i : ℝ) / nStar) * factoryHaarTol L.N i * hsNorm s x.toSub.val ≤
          4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hp1 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ P_h := one_le_pow₀ h1h
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ 3 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
          pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        have hH_nn : 0 ≤ factoryHaarTol L.N i := by unfold factoryHaarTol; positivity
        calc _ = (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) * 1 * ((J₀ : ℝ) * (J : ℝ)) ^ 3 *
                ((D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i) * ‖x‖ :=
              (show ∀ c k3 d f nx : ℝ, c * k3 * d * f * nx = c * 1 * k3 * (d * f) * nx by intros; ring)
                (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) (((J₀ : ℝ) * (J : ℝ)) ^ 3)
                ((D i : ℝ) ^ (3 / 64 : ℝ)) (factoryHaarTol L.N i) ‖x‖
          _ ≤ (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) * ((h : ℝ) + 1) ^ P_h *
                ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by gcongr
      have hb2 : 4 * (C_dr * ((h : ℝ) + 1) ^ 8) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 4 *
            ((D i : ℝ) / nStar) ^ 2 * ((D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) *
            hsNorm s x.toSub.val ≤
          4 * C_dr * (1 + Cw4) * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hp1 : ((h : ℝ) + 1) ^ 8 ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ (4 + (Pw4 + 2)) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
          pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc _ ≤ 4 * (C_dr * ((h : ℝ) + 1) ^ 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2 *
                ((1 + Cw4) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖x‖ := by gcongr
          _ = 4 * C_dr * (1 + Cw4) * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + (Pw4 + 2)) *
                (((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2 * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖x‖ := by
              rw [pow_add ((J₀ : ℝ) * (J : ℝ)) 4 (Pw4 + 2)]
              exact ((show ∀ c hh k4 d2 w kp dm nx : ℝ,
                4 * (c * hh) * k4 * d2 * (w * kp * dm) * nx = 4 * c * w * hh * (k4 * kp) * (d2 * dm) * nx by intros; ring)
                C_dr (((h : ℝ) + 1) ^ 8) (((J₀ : ℝ) * (J : ℝ)) ^ 4) (((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2)
                (1 + Cw4) (((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2)) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) ‖x‖)
          _ ≤ 4 * C_dr * (1 + Cw4) * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by gcongr
      have hb3 : 4 * C_dr * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 *
            (Fintype.card (RootedCactus 4) : ℝ) *
            (4 * (M₀ * (J₀ : ℝ) ^ 11) ^ 4 * (2 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) + (D i : ℝ) ^ (-(1 / 8 : ℝ)))) * ‖x‖ ≤
          4 * C_dr * K_cac * 4 * M₀ ^ 4 * 3 * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by
        have hc4 : (Fintype.card (RootedCactus 4) : ℝ) ≤ K_cac := by
          rw [hKcac_def]
          have hs := Finset.single_le_sum (f := fun k : Fin 13 => (Fintype.card (RootedCactus (k.val + 1)) : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨3, by omega⟩ : Fin 13))
          linarith
        have hp1 : ((h : ℝ) + 1) ^ 8 ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) ^ 11) ^ 4 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
          calc ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) ^ 11) ^ 4
              ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (((J₀ : ℝ) * (J : ℝ)) ^ 11) ^ 4 := by gcongr
            _ = ((J₀ : ℝ) * (J : ℝ)) ^ 46 := by rw [← pow_mul, ← pow_add]
            _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc _ = 4 * C_dr * (Fintype.card (RootedCactus 4) : ℝ) * 4 * M₀ ^ 4 * 3 *
                ((h : ℝ) + 1) ^ 8 * (((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) ^ 11) ^ 4) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by
              rw [mul_pow M₀ ((J₀ : ℝ) ^ 11) 4]
              exact ((show ∀ c hh k2 fc m4 j4 d nx : ℝ,
                4 * c * hh * k2 * fc * (4 * (m4 * j4) * (2 * d + d)) * nx =
                4 * c * fc * 4 * m4 * 3 * hh * (k2 * j4) * d * nx by intros; ring)
                C_dr (((h : ℝ) + 1) ^ 8) (((J₀ : ℝ) * (J : ℝ)) ^ 2) (Fintype.card (RootedCactus 4) : ℝ)
                (M₀ ^ 4) (((J₀ : ℝ) ^ 11) ^ 4) ((D i : ℝ) ^ (-(1 / 8 : ℝ))) ‖x‖)
          _ ≤ 4 * C_dr * K_cac * 4 * M₀ ^ 4 * 3 * ((h : ℝ) + 1) ^ P_h *
                ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by gcongr
      calc _ ≤ _ + _ + _ := htri
        _ ≤ _ + _ + _ := add_le_add (add_le_add (h1.trans hb1) (h2.trans hb2)) (hmod_A.trans hb3)
        _ = C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ := by
            rw [hCA_def]
            exact ((show ∀ a b c hh kk dd nx : ℝ,
              a * hh * kk * dd * nx + b * hh * kk * dd * nx + c * hh * kk * dd * nx =
              (a + b + c) * hh * kk * dd * nx by intros; ring)
              (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) (4 * C_dr * (1 + Cw4))
              (4 * C_dr * K_cac * 4 * M₀ ^ 4 * 3) (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ P_K)
              ((D i : ℝ) ^ (-(1 / 8 : ℝ))) ‖x‖)
    · -- `‖measGamma Z_Q Z_Q - flatGammaRaw pPM‖`
      have hcal_G := (measA_and_measGamma_calib_diff_le hl hJ₀ hJ hMbar_pos.le hnStar_pos hCZ_pos.le nBar Q₀ w.2.2 w.2.1
        ⟨href, hocc, hhaar⟩ hsize (hZ_bd hJ₀ hJ w.2.2 x.toSub.property).1 (hZ_bd hJ₀ hJ w.2.2 x.toSub.property).2).2
      have hraw_G := (meas_raw_sub_model_schur_le published hl hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 hQ0_herm
        (t := (D i : ℝ) ^ (-(3 / 8 : ℝ))) (C_dress := C_dr * ((h : ℝ) + 1) ^ 8)
        hMbar_pos hQ0_norm hnStar_pos (Real.rpow_nonneg hDpos.le _) (by positivity)
        hsize w.2.1 hpure x.toSub.property (fun a b c' d' => norm_cellDressedTensor_le hl hJ (s := s) x.toSub.val a b c' d')).2
      have hmod_G := (modelA_and_modelGamma_sub_flat_le hl hJ₀ hJ hD_eq
        (ε_p := 2 * (D i : ℝ) ^ (-(1 / 8 : ℝ))) (δ₂ := (D i : ℝ) ^ (-(1 / 8 : ℝ)))
        (M_cum := M₀ * (J₀ : ℝ) ^ 11) (by positivity) (by positivity)
        (le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1)))
        hcell_pos hcell_le1 hpPM_pos hpPM_le1 hcell_diff hm_cyc hm2_diff
        (fun r hr α => hM₀_bd hJ₀ m hdisc1 r (by omega) α) x u v).2
      have h1 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hcal_G
      have h2 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hraw_G
      have htri :=
        (norm_sub_le_norm_sub_add_norm_sub
          ((measGamma (FibreOf sl) (D i : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v : ℝ) : ℂ)
          (modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m x.toSub.val u v)
          (flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v)).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
          ((measGamma (FibreOf sl) (D i : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Y_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Y_mat)) u v : ℝ) : ℂ) _) le_rfl)
      have hb1 : 6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 3 *
            ((D i : ℝ) / nStar) * factoryHaarTol L.N i * hsNorm s x.toSub.val ^ 2 ≤
          6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hp1 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ P_h := one_le_pow₀ h1h
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ 3 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
          pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        have hH_nn : 0 ≤ factoryHaarTol L.N i := by unfold factoryHaarTol; positivity
        calc _ = (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) * 1 * ((J₀ : ℝ) * (J : ℝ)) ^ 3 *
                ((D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i) * ‖x‖ ^ 2 :=
              (show ∀ c k3 d f nx2 : ℝ, c * k3 * d * f * nx2 = c * 1 * k3 * (d * f) * nx2 by intros; ring)
                (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) (((J₀ : ℝ) * (J : ℝ)) ^ 3)
                ((D i : ℝ) ^ (3 / 64 : ℝ)) (factoryHaarTol L.N i) (‖x‖ ^ 2)
          _ ≤ (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) * ((h : ℝ) + 1) ^ P_h *
                ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by gcongr
      have hb2 : 16 * (C_dr * ((h : ℝ) + 1) ^ 8) ^ 2 * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 6 *
            ((D i : ℝ) / nStar) ^ 2 * ((D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) *
            hsNorm s x.toSub.val ^ 2 ≤
          16 * C_dr ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hp1 : ((h : ℝ) + 1) ^ 16 ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ (6 + (Pw6 + 2)) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
          pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc _ ≤ 16 * (C_dr * ((h : ℝ) + 1) ^ 8) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * ((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2 *
                ((1 + Cw6) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖x‖ ^ 2 := by gcongr
          _ = 16 * C_dr ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + (Pw6 + 2)) *
                (((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2 * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖x‖ ^ 2 := by
              rw [mul_pow C_dr (((h : ℝ) + 1) ^ 8) 2, ← pow_mul ((h : ℝ) + 1) 8 2, pow_add ((J₀ : ℝ) * (J : ℝ)) 6 (Pw6 + 2)]
              exact ((show ∀ c2 hh k6 d2 w kp dm nx2 : ℝ,
                16 * (c2 * hh) * k6 * d2 * (w * kp * dm) * nx2 = 16 * c2 * w * hh * (k6 * kp) * (d2 * dm) * nx2 by intros; ring)
                (C_dr ^ 2) (((h : ℝ) + 1) ^ 16) (((J₀ : ℝ) * (J : ℝ)) ^ 6) (((D i : ℝ) ^ (3 / 64 : ℝ)) ^ 2)
                (1 + Cw6) (((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2)) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) (‖x‖ ^ 2))
          _ ≤ 16 * C_dr ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by gcongr
      have hb3 : 16 * C_dr ^ 2 * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
            (Fintype.card (RootedCactus 6) : ℝ) *
            (6 * (M₀ * (J₀ : ℝ) ^ 11) ^ 6 * (2 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) + (D i : ℝ) ^ (-(1 / 8 : ℝ)))) * ‖x‖ ^ 2 ≤
          16 * C_dr ^ 2 * K_cac * 6 * M₀ ^ 6 * 3 * ((h : ℝ) + 1) ^ P_h *
            ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
        have hc6 : (Fintype.card (RootedCactus 6) : ℝ) ≤ K_cac := by
          rw [hKcac_def]
          have hs := Finset.single_le_sum (f := fun k : Fin 13 => (Fintype.card (RootedCactus (k.val + 1)) : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨5, by omega⟩ : Fin 13))
          linarith
        have hp1 : ((h : ℝ) + 1) ^ 16 ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
        have hp2 : ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) ^ 11) ^ 6 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
          calc ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) ^ 11) ^ 6
              ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (((J₀ : ℝ) * (J : ℝ)) ^ 11) ^ 6 := by gcongr
            _ = ((J₀ : ℝ) * (J : ℝ)) ^ 70 := by rw [← pow_mul, ← pow_add]
            _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc _ = 16 * C_dr ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * 6 * M₀ ^ 6 * 3 *
                ((h : ℝ) + 1) ^ 16 * (((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) ^ 11) ^ 6) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
              rw [mul_pow M₀ ((J₀ : ℝ) ^ 11) 6]
              exact ((show ∀ c2 hh k4 fc m6 j6 d nx2 : ℝ,
                16 * c2 * hh * k4 * fc * (6 * (m6 * j6) * (2 * d + d)) * nx2 =
                16 * c2 * fc * 6 * m6 * 3 * hh * (k4 * j6) * d * nx2 by intros; ring)
                (C_dr ^ 2) (((h : ℝ) + 1) ^ 16) (((J₀ : ℝ) * (J : ℝ)) ^ 4) (Fintype.card (RootedCactus 6) : ℝ)
                (M₀ ^ 6) (((J₀ : ℝ) ^ 11) ^ 6) ((D i : ℝ) ^ (-(1 / 8 : ℝ))) (‖x‖ ^ 2))
          _ ≤ 16 * C_dr ^ 2 * K_cac * 6 * M₀ ^ 6 * 3 * ((h : ℝ) + 1) ^ P_h *
                ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by gcongr
      calc _ ≤ _ + _ + _ := htri
        _ ≤ _ + _ + _ := add_le_add (add_le_add (h1.trans hb1) (h2.trans hb2)) (hmod_G.trans hb3)
        _ = C_G_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
            rw [hCGerr_def]
            exact ((show ∀ a b c hh kk dd nx2 : ℝ,
              a * hh * kk * dd * nx2 + b * hh * kk * dd * nx2 + c * hh * kk * dd * nx2 =
              (a + b + c) * hh * kk * dd * nx2 by intros; ring)
              (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) (16 * C_dr ^ 2 * (1 + Cw6))
              (16 * C_dr ^ 2 * K_cac * 6 * M₀ ^ 6 * 3) (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ P_K)
              ((D i : ℝ) ^ (-(1 / 8 : ℝ))) (‖x‖ ^ 2))
  -- Helper: smallness of the `C_A_err`, `C_G_err`, `C_C_err` multipliers (`≤ D^{-1/10} / 4 ≤ 1 / 16`!)
  have hD_split : (D i : ℝ) ^ (-(1 / 8 : ℝ)) = (D i : ℝ) ^ (-(1 / 40 : ℝ)) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hDpos]; congr 1; norm_num
  have hden_pos : 0 < 4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1) := by linarith
  have hbad_den_pos : 0 < 4 * C_bad_tot + 4 := by linarith
  have hsmall_of : ∀ X : ℝ, 0 ≤ X → X ≤ C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt →
      X * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := fun X hX0 hXle => by
    have hc : X / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    have hD10_nn : 0 ≤ (D i : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hDpos.le _
    rw [hD_split]
    calc X * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * ((D i : ℝ) ^ (-(1 / 40 : ℝ)) * (D i : ℝ) ^ (-(1 / 10 : ℝ)))
        = (X * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 40 : ℝ)))) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by ring
      _ ≤ (X * (1 / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)))) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfast_bd hX0) hD10_nn
      _ = (X / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1))) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [mul_one_div]
      _ ≤ (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hc hD10_nn
  have hsmall_big_of : ∀ X : ℝ, 0 ≤ X → X ≤ C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt →
      X * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := fun X hX0 hXle => by
    have hc : X / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    have hD10_nn : 0 ≤ (D i : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hDpos.le _
    rw [hD_split]
    calc X * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) *
            ((D i : ℝ) ^ (-(1 / 40 : ℝ)) * (D i : ℝ) ^ (-(1 / 10 : ℝ)))
        = (X * (((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 40 : ℝ)))) *
            (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by ring
      _ ≤ (X * (1 / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1)))) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfast_big hX0) hD10_nn
      _ = (X / (4 * (C_A_err + C_G_err + C_C_err + C_pieceA + C_stepB_wt + 1))) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [mul_one_div]
      _ ≤ (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hc hD10_nn
  have hsmall_A : C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := hsmall_of C_A_err hCA_nn (by linarith)
  have hsmall_G : C_G_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := hsmall_of C_G_err hCGerr_nn (by linarith)
  have hsmall_C : C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := hsmall_of C_C_err hCC_nn (by linarith)
  -- Pick ONE witness `w₀ ∈ G` to immediately deduce (1) `1/2 ≤ 1 + symC_PM`, (2) `‖flatA‖ ≤ A*+1`, `|flatGammaSymm| ≤ 2*(G*+1)`!
  obtain ⟨w₀, hw₀⟩ := hG_nonempty
  obtain ⟨hne₀, hA₀, hG₀⟩ := hsub_on_G w₀ hw₀
  have hmat_rsmul : ∀ (r : ℝ) (A : Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ),
      r • A = (r : ℂ) • A := fun r A => by ext p q; simp [Matrix.smul_apply, Complex.real_smul]
  have hsInner_smul_both : ∀ {I J : Type} [Fintype I] [Fintype J] (z : ℂ) (A B : Matrix I J ℂ),
      hsInner (z • A) (z • B) = (star z * z) * hsInner A B := fun z A B => by
    unfold hsInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hflatA_bd : ∀ u w (x : HsHead s h), ‖flatA hl (s := s) (h := h) hJ pPM m u w x‖ ≤ (A_star + 1) * ‖x‖ := fun u w x => by
    by_cases hx : x = 0
    · subst hx; simp
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let sl₀ := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w₀.2.2
    let Q₀b := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w₀.2.2 w₀.2.1 Q₀
    let Q₀m := unblocks sl₀ Q₀b
    let x1 : HsHead s h := ‖x‖⁻¹ • x
    have hx1_norm : hsNorm s x1.toSub.val ≤ 1 := by
      rw [← HsHead.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have hmeas1 : ‖measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m)) u w‖ ≤ A_star :=
      (norm_entry_le_schurMulCLM _ (hne₀ u) (hne₀ w)).trans (hw₀.2.1 x1.toSub.val x1.toSub.property hx1_norm).1
    have hmeas_x : ‖measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w‖ ≤ A_star * ‖x‖ := by
      have hsc : chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m = ((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m := by
        rw [← hmat_rsmul]
        simpa [x1, HsHead.smul_toSub, Submodule.coe_smul] using
          chartTangent_smul_real hl hJ₀ hJ w₀.2.2 (‖x‖⁻¹) x.toSub.val Q₀m
      have hscA : measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m)) u w =
          ((‖x‖⁻¹ : ℝ) : ℂ) * measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w := by
        rw [hsc]
        unfold measA projCoeff
        split_ifs
        · have hr : Joint.rows (asBlocks sl₀ (((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w =
              ((‖x‖⁻¹ : ℝ) : ℂ) • Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w := by
            ext p q; simp [Joint.rows, asBlocks, Matrix.smul_apply]
          rw [hr, hsInner_smul_right, mul_div_assoc]
        · simp
      rw [hscA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le)] at hmeas1
      have := mul_le_mul_of_nonneg_right hmeas1 hxp.le
      rw [mul_assoc, mul_comm _ ‖x‖, ← mul_assoc, inv_mul_cancel₀ hxp.ne', one_mul] at this
      exact this
    have hdiff_x : ‖measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w -
        flatA hl (s := s) (h := h) hJ pPM m u w x‖ ≤ 1 * ‖x‖ :=
      (hA₀ x u w).trans (mul_le_mul_of_nonneg_right (hsmall_A.trans (by linarith)) (norm_nonneg x))
    have htri := norm_le_insert' (flatA hl (s := s) (h := h) hJ pPM m u w x)
      (measA (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w)
    rw [norm_sub_rev] at htri
    linarith
  have hflatG_diag : ∀ u w (x : HsHead s h), |flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x x| ≤ (G_star + 1) * ‖x‖ ^ 2 := fun u w x => by
    by_cases hx : x = 0
    · subst hx; simp
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let sl₀ := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w₀.2.2
    let Q₀b := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w₀.2.2 w₀.2.1 Q₀
    let Q₀m := unblocks sl₀ Q₀b
    let x1 : HsHead s h := ‖x‖⁻¹ • x
    have hx1_norm : hsNorm s x1.toSub.val ≤ 1 := by
      rw [← HsHead.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have hmeas1 : ‖((measGamma (FibreOf sl₀) (D i : ℝ)
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m))
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m)) u w : ℝ) : ℂ)‖ ≤ G_star :=
      (norm_entry_le_schurMulCLM _ (hne₀ u) (hne₀ w)).trans (hw₀.2.1 x1.toSub.val x1.toSub.property hx1_norm).2
    have hmeas_x : |measGamma (FibreOf sl₀) (D i : ℝ)
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w| ≤ G_star * ‖x‖ ^ 2 := by
      have hsc : chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m = ((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m := by
        rw [← hmat_rsmul]
        simpa [x1, HsHead.smul_toSub, Submodule.coe_smul] using
          chartTangent_smul_real hl hJ₀ hJ w₀.2.2 (‖x‖⁻¹) x.toSub.val Q₀m
      have hscG : measGamma (FibreOf sl₀) (D i : ℝ)
          (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m))
          (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x1.toSub.val Q₀m)) u w =
          (‖x‖⁻¹) ^ 2 * measGamma (FibreOf sl₀) (D i : ℝ)
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w := by
        rw [hsc]; unfold measGamma
        split_ifs
        · have hr : Joint.rows (asBlocks sl₀ (((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w =
              ((‖x‖⁻¹ : ℝ) : ℂ) • Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w := by
            ext p q; simp [Joint.rows, asBlocks, Matrix.smul_apply]
          have hhs : hsInner (((‖x‖⁻¹ : ℝ) : ℂ) • Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w)
              (((‖x‖⁻¹ : ℝ) : ℂ) • Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w) =
              (star ((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) *
                hsInner (Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w)
                  (Joint.rows (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w) := by
            unfold hsInner
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
          rw [hr, hhs, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_div_assoc, sq]
        · simp
      rw [Complex.norm_real, Real.norm_eq_abs, hscG, abs_mul, abs_of_nonneg (sq_nonneg _)] at hmeas1
      have := mul_le_mul_of_nonneg_right hmeas1 (sq_nonneg ‖x‖)
      rw [mul_assoc, mul_comm _ (‖x‖ ^ 2), ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hxp.ne'), one_mul] at this
      exact this
    have hre_eq : flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x x = (flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u w).re := by
      unfold flatGammaSymm; simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hdiff_x : |measGamma (FibreOf sl₀) (D i : ℝ)
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w -
        flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x x| ≤ 1 * ‖x‖ ^ 2 := by
      rw [hre_eq]
      have hre : |measGamma (FibreOf sl₀) (D i : ℝ)
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w -
          (flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u w).re| ≤
          ‖((measGamma (FibreOf sl₀) (D i : ℝ)
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w : ℝ) : ℂ) -
            flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u w‖ := by
        simpa [Complex.ofReal_re] using Complex.abs_re_le_norm
          (((measGamma (FibreOf sl₀) (D i : ℝ)
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
            (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w : ℝ) : ℂ) -
            flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u w)
      exact hre.trans ((hG₀ x u w).trans
        (mul_le_mul_of_nonneg_right (hsmall_G.trans (by linarith)) (sq_nonneg _)))
    have htri := abs_sub_abs_le_abs_sub
      (flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x x)
      (measGamma (FibreOf sl₀) (D i : ℝ)
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m))
        (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w)
    rw [abs_sub_comm] at htri
    linarith
  have hflatG_bil : ∀ u w (x y : HsHead s h),
      |flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x y| ≤ 2 * (G_star + 1) * ‖x‖ * ‖y‖ := fun u w x y => by
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let ux : HsHead s h := ‖x‖⁻¹ • x
    let uy : HsHead s h := ‖y‖⁻¹ • y
    have hux : ‖ux‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have huy : ‖uy‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyp), inv_mul_cancel₀ hyp.ne']
    have hsymm : flatGammaSymm hl (s := s) (h := h) hJ pPM m u w uy ux =
        flatGammaSymm hl (s := s) (h := h) hJ pPM m u w ux uy := by
      unfold flatGammaSymm; simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hpol : flatGammaSymm hl (s := s) (h := h) hJ pPM m u w ux uy =
        (flatGammaSymm hl (s := s) (h := h) hJ pPM m u w (ux + uy) (ux + uy) -
         flatGammaSymm hl (s := s) (h := h) hJ pPM m u w (ux - uy) (ux - uy)) / 4 := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm]; ring
    have hbu : |flatGammaSymm hl (s := s) (h := h) hJ pPM m u w ux uy| ≤ 2 * (G_star + 1) := by
      rw [hpol, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 := (hflatG_diag u w (ux + uy)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ux uy).trans (by rw [hux, huy])) 2) (by positivity))
      have h2 := (hflatG_diag u w (ux - uy)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ux uy).trans (by rw [hux, huy])) 2) (by positivity))
      have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
      linarith
    have hsc : flatGammaSymm hl (s := s) (h := h) hJ pPM m u w x y =
        ‖x‖ * ‖y‖ * flatGammaSymm hl (s := s) (h := h) hJ pPM m u w ux uy := by
      have hx' : x = ‖x‖ • ux := by dsimp only [ux]; rw [smul_smul, mul_inv_cancel₀ hxp.ne', one_smul]
      have hy' : y = ‖y‖ • uy := by dsimp only [uy]; rw [smul_smul, mul_inv_cancel₀ hyp.ne', one_smul]
      conv_lhs => rw [hx', hy']
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hsc, abs_mul, abs_of_nonneg (mul_nonneg hxp.le hyp.le)]
    calc ‖x‖ * ‖y‖ * |flatGammaSymm hl (s := s) (h := h) hJ pPM m u w ux uy|
        ≤ ‖x‖ * ‖y‖ * (2 * (G_star + 1)) := mul_le_mul_of_nonneg_left hbu (mul_nonneg hxp.le hyp.le)
      _ = 2 * (G_star + 1) * ‖x‖ * ‖y‖ := by ring
  -- Helper: on any `w ∈ G`, `|projCurve Q_base Z_Q - symC sdPM| ≤ C_C_err * ... * ‖x‖^2`!
  have hC_on_G : ∀ w ∈ G,
      let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w.2.2
      let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀
      let Q_mat := unblocks sl Q_base
      ∀ (x : HsHead s h) (u v : Fin J₀ × Fin J),
        |projCurve (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v -
          symC sdPM u v x x| ≤
        C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
    intro w hw sl Q_base Q_mat x u v
    obtain ⟨hne, hAw, hGw⟩ := hsub_on_G w hw
    have hQcore : Joint.Core Q_base (D i : ℝ) ((max (Mbar + 1) 3) ^ 2) :=
      (factoryBaseBlocks_core hN1 hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀).1
    have hpc_eq := projCurve_eq_measGamma_sub_normSq (FibreOf sl) hQcore
      (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v
    rw [hpc_eq]
    have hsym_eq : symC sdPM u v x x = (flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v).re -
        ‖flatA hl (s := s) (h := h) hJ pPM m u v x‖ ^ 2 := by
      unfold symC sdPM flatSymData flatGammaSymm; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    rw [hsym_eq]
    set g1 := measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat))
      (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v
    set g2 := (flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v).re
    set a1 := measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v
    set a2 := flatA hl (s := s) (h := h) hJ pPM m u v x
    have hg_diff : |g1 - g2| ≤ C_G_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
      have hre : |g1 - g2| ≤ ‖((g1 : ℝ) : ℂ) - flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v‖ := by
        simpa [g2, Complex.ofReal_re] using Complex.abs_re_le_norm
          (((g1 : ℝ) : ℂ) - flatGammaRaw hl hJ pPM m x.toSub.val x.toSub.val u v)
      exact hre.trans (hGw x u v)
    have ha1_le : ‖a1‖ ≤ A_star * ‖x‖ := by
      by_cases hx : x = 0
      · subst hx
        have ha0 : a1 = 0 := by
          dsimp only [a1]; unfold measA projCoeff hsInner
          split_ifs
          · have hz : Joint.rows (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 (0 : HsHead s h).toSub.val Q_mat)) u v = 0 := by
              ext p q; simp [Joint.rows, asBlocks, chartTangent_zero]
            rw [hz, Matrix.mul_zero, Matrix.trace_zero, zero_div]
          · rfl
        rw [ha0, norm_zero, norm_zero, mul_zero]
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x1 : HsHead s h := ‖x‖⁻¹ • x
      have hx1_norm : hsNorm s x1.toSub.val ≤ 1 := by
        rw [← HsHead.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
      have hmeas1 : ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x1.toSub.val Q_mat)) u v‖ ≤ A_star :=
        (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans (hw.2.1 x1.toSub.val x1.toSub.property hx1_norm).1
      have hsc : chartTangent hl hJ₀ hJ w.2.2 x1.toSub.val Q_mat = ((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat := by
        rw [← hmat_rsmul]
        simpa [x1, HsHead.smul_toSub, Submodule.coe_smul] using
          chartTangent_smul_real hl hJ₀ hJ w.2.2 (‖x‖⁻¹) x.toSub.val Q_mat
      have hscA : measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x1.toSub.val Q_mat)) u v =
          ((‖x‖⁻¹ : ℝ) : ℂ) * a1 := by
        rw [hsc]; dsimp only [a1]; unfold measA projCoeff
        split_ifs
        · have hr : Joint.rows (asBlocks sl (((‖x‖⁻¹ : ℝ) : ℂ) • chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v =
              ((‖x‖⁻¹ : ℝ) : ℂ) • Joint.rows (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 x.toSub.val Q_mat)) u v := by
            ext p q; simp [Joint.rows, asBlocks, Matrix.smul_apply]
          rw [hr, hsInner_smul_right, mul_div_assoc]
        · simp
      rw [hscA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le)] at hmeas1
      have := mul_le_mul_of_nonneg_right hmeas1 hxp.le
      rw [mul_assoc, mul_comm _ ‖x‖, ← mul_assoc, inv_mul_cancel₀ hxp.ne', one_mul] at this
      exact this
    have ha2_le : ‖a2‖ ≤ (A_star + 1) * ‖x‖ := hflatA_bd u v x
    have ha_sq : |‖a1‖ ^ 2 - ‖a2‖ ^ 2| ≤ (2 * A_star + 2) * C_A_err * ((h : ℝ) + 1) ^ P_h *
        ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
      have hfac : ‖a1‖ ^ 2 - ‖a2‖ ^ 2 = (‖a1‖ + ‖a2‖) * (‖a1‖ - ‖a2‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a1) (norm_nonneg a2))]
      have hsum : ‖a1‖ + ‖a2‖ ≤ (2 * A_star + 2) * ‖x‖ := by linarith [norm_nonneg x]
      have hsub : |‖a1‖ - ‖a2‖| ≤ ‖a1 - a2‖ := abs_norm_sub_norm_le a1 a2
      calc (‖a1‖ + ‖a2‖) * |‖a1‖ - ‖a2‖|
          ≤ ((2 * A_star + 2) * ‖x‖) * (C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖) :=
            mul_le_mul hsum (hsub.trans (hAw x u v)) (abs_nonneg _) (by positivity)
        _ = (2 * A_star + 2) * C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by ring
    have hsplit : (g1 - ‖a1‖ ^ 2) - (g2 - ‖a2‖ ^ 2) = (g1 - g2) - (‖a1‖ ^ 2 - ‖a2‖ ^ 2) := by ring
    rw [hsplit]
    have hC_eq : C_C_err = C_G_err + (2 * A_star + 2) * C_A_err := hCC_def
    calc |(g1 - g2) - (‖a1‖ ^ 2 - ‖a2‖ ^ 2)|
        ≤ |g1 - g2| + |‖a1‖ ^ 2 - ‖a2‖ ^ 2| := abs_sub _ _
      _ ≤ C_G_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 +
          (2 * A_star + 2) * C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 :=
          add_le_add hg_diff ha_sq
      _ = C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖x‖ ^ 2 := by
          rw [hC_eq]
          exact (show ∀ a b c k1 k2 k3 k4 : ℝ,
            a * k1 * k2 * k3 * k4 + b * c * k1 * k2 * k3 * k4 = (a + b * c) * k1 * k2 * k3 * k4 by intros; ring)
            C_G_err (2 * A_star + 2) C_A_err (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ P_K) ((D i : ℝ) ^ (-(1 / 8 : ℝ))) (‖x‖ ^ 2)
  -- Part (1): `1/2 ≤ 1 + symC sdPM u w x x` for all `‖x‖ ≤ r₀`!
  have hsymC_lo : ∀ u w (x : HsHead s h), ‖x‖ ≤ r₀ → (1 / 2 : ℝ) ≤ 1 + symC sdPM u w x x := fun u w x hx => by
    let sl₀ := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w₀.2.2
    let Q₀b := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w₀.2.2 w₀.2.1 Q₀
    let Q₀m := unblocks sl₀ Q₀b
    have hpc_nn : 0 ≤ projCurve (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w :=
      projCurve_nonneg _ _ _ _ u w
    have hdiff := hC_on_G w₀ hw₀ x u w
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by
      calc ‖x‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hx.trans hr₀_le1) 2
        _ = 1 := one_pow 2
    have hsmall : |projCurve (FibreOf sl₀) (D i : ℝ) Q₀b (asBlocks sl₀ (chartTangent hl hJ₀ hJ w₀.2.2 x.toSub.val Q₀m)) u w -
        symC sdPM u w x x| ≤ 1 / 2 := by
      calc _ ≤ ((1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ))) * 1 :=
            hdiff.trans (mul_le_mul hsmall_C hx2 (sq_nonneg _) (by positivity))
        _ ≤ 1 / 2 := by linarith
    have habs := abs_sub_le_iff.mp hsmall
    linarith
  refine ⟨hsymC_lo, hflatA_bd, hflatG_bil, fun ξ hξ => ?_⟩
  -- Part (4): `‖physMeanMap ... i ξ - (modelFourCycleFlat ... sdPM ξ - natVec)‖ ≤ D_i^{-1/10}`!
  have hξ_le1 : ‖ξ‖ ≤ 1 := hξ.trans hr₀_le1
  have hξ_leR : ‖ξ‖ ≤ chartFixedRadius A_star G_star := hξ.trans hr₀_leR
  -- Define `sampleDet w := cellFourCycleObs4 M_det⁴` where `M_det = detEdgeMat false symAlpha 0 Y + detEdgeMat true symBeta ξ Y`!
  let αPM := symAlpha sdPM ξ
  let βPM := symBeta sdPM ξ
  have hαPM_bd : ∀ u w, ‖αPM u w‖ ≤ 2 * (2 + A_star) := fun u w => by
    dsimp only [αPM]; unfold symAlpha
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlo := hsymC_lo u w ξ hξ
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 + symC sdPM u w ξ ξ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hg : |symInvSqrt sdPM u w ξ| ≤ 2 := by
        unfold symInvSqrt; rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)
      have ha : ‖(1 : ℂ) - sdPM.A u w ξ‖ ≤ 2 + A_star := by
        calc ‖(1 : ℂ) - sdPM.A u w ξ‖ ≤ ‖(1 : ℂ)‖ + ‖sdPM.A u w ξ‖ := norm_sub_le _ _
          _ ≤ 1 + (A_star + 1) * 1 := by rw [norm_one]; exact add_le_add le_rfl ((hflatA_bd u w ξ).trans (mul_le_mul_of_nonneg_left hξ_le1 (by positivity)))
          _ = 2 + A_star := by ring
      exact mul_le_mul hg ha (norm_nonneg _) (by norm_num)
    · rw [norm_one]; linarith
  have hβPM_bd : ∀ u w, ‖βPM u w‖ ≤ 2 := fun u w => by
    dsimp only [βPM]; unfold symBeta
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hlo := hsymC_lo u w ξ hξ
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 + symC sdPM u w ξ ξ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      unfold symInvSqrt; rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)
    · rw [norm_zero]; norm_num
  let M_det (w : FactorySpace (2 ^ L.N i) J₀) : Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
    let Y := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
    detEdgeMat hl hJ₀ hJ w.2.2 false αPM (0 : HeadIdx4 h → ℂ) Y +
    detEdgeMat hl hJ₀ hJ w.2.2 true βPM ξ.toSub.val Y
  let sampleDet (w : FactorySpace (2 ^ L.N i) J₀) : HsHead s h :=
    cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (M_det w) (M_det w) (M_det w) (M_det w)
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h f, hermCyclicProj_mem h f⟩
        map_add' := fun f g => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_add]
        map_smul' := fun r f => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_smul] }
  -- 16-branch exact expansion of `sampleDet w` into `wordTrace`!
  let Iterm := Σ b₁ : Bool, Σ b₂ : Bool, Σ b₃ : Bool, Σ b₄ : Bool,
    (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
    EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J
  let eWt (b : Bool) (u v : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J) : ℂ :=
    match b with
    | false => edgeFactorWeight hl (h := h) hJ false αPM 0 u v aux
    | true => edgeFactorWeight hl hJ true βPM ξ.toSub.val u v aux
  let cDet (idx : HeadIdx4 h) (q : Iterm) : ℂ :=
    let ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := q
    cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
      eWt b₄ u₀ u₃ a₄ * eWt b₃ u₃ u₂ a₃ * eWt b₂ u₂ u₁ a₂ * eWt b₁ u₁ u₀ a₁
  let qWord (q : Iterm) : List (WordFactor J₀ J) :=
    let ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := q
    List.ofFn fun r => WordFactor.joint (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄ r)
  let qFlat (q : Iterm) : ℂ :=
    let ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := q
    geodesicWordMeanFlatProb pPM m (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄)
  have hsampleDet_eq : ∀ w : FactorySpace (2 ^ L.N i) J₀,
      sampleDet w = projCLM (fun idx => ∑ q : Iterm, cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) := fun w => by
    apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext
    change hermCyclicProj h _ = hermCyclicProj h _
    refine congrArg (hermCyclicProj h) (funext fun idx => ?_)
    let Y := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
    let E0 : Bool → Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ := fun b =>
      if b then detEdgeMat hl hJ₀ hJ w.2.2 true βPM ξ.toSub.val Y
      else detEdgeMat hl (h := h) hJ₀ hJ w.2.2 false αPM (0 : HeadIdx4 h → ℂ) Y
    have hM_sum : M_det w = ∑ b : Bool, E0 b := by
      simp only [Fintype.sum_bool, E0, Bool.false_eq_true, ↓reduceIte, M_det]; abel
    have hexp16 : cellFourCycleCoord4 hl hJ₀ hJ w.2.2 (M_det w) (M_det w) (M_det w) (M_det w) idx =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 (E0 b₁) (E0 b₂) (E0 b₃) (E0 b₄) idx := by
      have hadd1 : ∀ A₁ A₁' A₂ A₃ A₄,
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 (A₁ + A₁') A₂ A₃ A₄ idx =
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ A₄ idx +
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁' A₂ A₃ A₄ idx := fun A₁ A₁' A₂ A₃ A₄ => by
        unfold cellFourCycleCoord4; simp only [Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hadd2 : ∀ A₁ A₂ A₂' A₃ A₄,
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ (A₂ + A₂') A₃ A₄ idx =
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ A₄ idx +
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂' A₃ A₄ idx := fun A₁ A₂ A₂' A₃ A₄ => by
        unfold cellFourCycleCoord4; simp only [Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hadd3 : ∀ A₁ A₂ A₃ A₃' A₄,
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ (A₃ + A₃') A₄ idx =
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ A₄ idx +
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃' A₄ idx := fun A₁ A₂ A₃ A₃' A₄ => by
        unfold cellFourCycleCoord4; simp only [Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hadd4 : ∀ A₁ A₂ A₃ A₄ A₄',
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ (A₄ + A₄') idx =
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ A₄ idx +
          cellFourCycleCoord4 hl hJ₀ hJ w.2.2 A₁ A₂ A₃ A₄' idx := fun A₁ A₂ A₃ A₄ A₄' => by
        unfold cellFourCycleCoord4; simp only [Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      simp only [hM_sum, Fintype.sum_bool, hadd1, hadd2, hadd3, hadd4]
    rw [hexp16]
    have hbranch : ∀ b₁ b₂ b₃ b₄ : Bool,
        cellFourCycleCoord4 hl hJ₀ hJ w.2.2 (E0 b₁) (E0 b₂) (E0 b₃) (E0 b₄) idx =
        ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J,
          ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            cDet idx ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ *
              wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩) w.2.1 := by
      intro b₁ b₂ b₃ b₄
      have hE_eq : ∀ b : Bool, E0 b = detEdgeMat hl hJ₀ hJ w.2.2 b
          (if b then βPM else αPM) (if b then ξ.toSub.val else 0) Y := fun b => by
        cases b <;> rfl
      have hζ_hc : ∀ b : Bool, IsHermCyclic h (if b then ξ.toSub.val else 0) := fun b => by
        cases b
        · simp; exact ⟨fun _ => rfl, fun _ => by simp⟩
        · simp; exact ξ.toSub.property
      rw [hE_eq b₁, hE_eq b₂, hE_eq b₃, hE_eq b₄,
        cellFourCycleCoord4_detEdgeMat_eq_wordTrace_sum hl hJ₀ hJ hJ₀D w.2.2 hQ0_herm w.2.1
          b₁ b₂ b₃ b₄ _ _ _ _ (hζ_hc b₁) (hζ_hc b₂) (hζ_hc b₃) (hζ_hc b₄) idx]
      have hwt_eq : ∀ b u v aux, edgeFactorWeight hl hJ b (if b then βPM else αPM) (if b then ξ.toSub.val else 0) u v aux =
          eWt b u v aux := fun b u v aux => by cases b <;> rfl
      simp_rw [hwt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ =>
        Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun a₃ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by
          dsimp only [cDet, qWord]; ring
    have hrhs_s : ∑ q : Iterm, cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1 =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            cDet idx ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ *
              wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩) w.2.1 := by
      dsimp only [Iterm]
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hrhs_s]
    exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄ _ => hbranch b₁ b₂ b₃ b₄
  have hmodFlat_eq : modelFourCycleFlat hl (s := s) (h := h) hJ pPM m ξ =
      projCLM (fun idx => ∑ q : Iterm, cDet idx q * qFlat q) := by
    apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext
    change hermCyclicProj h _ = hermCyclicProj h _
    refine congrArg (hermCyclicProj h) (funext fun idx => ?_)
    have hlist_sum : ∀ (f : Bool → ℂ), (([false, true].map f).sum) = ∑ b : Bool, f b := fun f => by
      simp [add_comm]
    have hspec : symEdges0 sdPM ξ = ([false, true] : List Bool).map fun b =>
        ⟨b, if b then βPM else αPM, if b then ξ.toSub.val else 0⟩ := by
      simp [symEdges0, αPM, βPM]
    have hbranch : ∀ b₁ b₂ b₃ b₄ : Bool,
        elemFlatFourCycleCoordPred hl hJ pPM m (fun _ _ _ _ _ => True)
          b₁ b₂ b₃ b₄ (if b₁ then βPM else αPM) (if b₂ then βPM else αPM)
          (if b₃ then βPM else αPM) (if b₄ then βPM else αPM)
          (if b₁ then ξ.toSub.val else 0) (if b₂ then ξ.toSub.val else 0)
          (if b₃ then ξ.toSub.val else 0) (if b₄ then ξ.toSub.val else 0) idx =
        ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J,
          ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            cDet idx ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ *
              qFlat ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := by
      intro b₁ b₂ b₃ b₄
      have hwt_eq : ∀ b u v aux, edgeFactorWeight hl hJ b (if b then βPM else αPM)
          (if b then ξ.toSub.val else 0) u v aux = eWt b u v aux := fun b u v aux => by cases b <;> rfl
      unfold elemFlatFourCycleCoordPred
      simp_rw [hwt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ =>
        Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun a₃ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by
          dsimp only [cDet, qFlat, geodesicWordMeanFlatProb]; ring
    have hrhs_f : ∑ q : Iterm, cDet idx q * qFlat q =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          ∑ a₄ : EdgeAux b₄ J₀ J, ∑ a₃ : EdgeAux b₃ J₀ J, ∑ a₂ : EdgeAux b₂ J₀ J, ∑ a₁ : EdgeAux b₁ J₀ J,
            cDet idx ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ *
              qFlat ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩ := by
      dsimp only [Iterm]
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₃ _ => ?_
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₄ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [Fintype.sum_prod_type]
    change evalFlatCoord4Pred hl hJ pPM m (fun _ _ _ _ _ => True)
        (symEdges0 sdPM ξ) (symEdges0 sdPM ξ) (symEdges0 sdPM ξ) (symEdges0 sdPM ξ) idx = _
    unfold evalFlatCoord4Pred
    rw [hspec]
    simp only [List.map_map, Function.comp_def, hlist_sum]
    rw [hrhs_f]
    exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄ _ => hbranch b₁ b₂ b₃ b₄
  -- Uniform norm bounds on `cDet`, `Iterm`, `projCLM`, `sampleDet`, `modelFourCycleFlat`:
  have hcard_Iterm : (Fintype.card Iterm : ℝ) ≤ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by
    have haux_le : ∀ b : Bool, (Fintype.card (EdgeAux b J₀ J) : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 2 := fun b => by
      cases b
      · simp [EdgeAux]; exact hK_ge1
      · simp [EdgeAux, sq]
    have hc : (Fintype.card Iterm : ℝ) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (Fintype.card (EdgeAux b₄ J₀ J) : ℝ) *
          (Fintype.card (EdgeAux b₃ J₀ J) : ℝ) * (Fintype.card (EdgeAux b₂ J₀ J) : ℝ) *
          (Fintype.card (EdgeAux b₁ J₀ J) : ℝ) := by
      simp only [Iterm, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hc]
    calc _ ≤ ∑ _b₁ : Bool, ∑ _b₂ : Bool, ∑ _b₃ : Bool, ∑ _b₄ : Bool, ((J₀ : ℝ) * (J : ℝ)) ^ 12 :=
          Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
            Finset.sum_le_sum fun b₃ _ => Finset.sum_le_sum fun b₄ _ => by
              have := haux_le b₄; have := haux_le b₃; have := haux_le b₂; have := haux_le b₁
              calc _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 *
                    ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by gcongr
                _ = ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by ring
      _ = 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := by simp [Fintype.sum_bool]; ring
  have hcDet_bd : ∀ idx q, ‖cDet idx q‖ ≤ C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40 := fun idx q => by
    rcases q with ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩
    have hd0 : ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 := by
      have h0 := norm_cellDressedTensor_le hl (s := 0) hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃
      have hp0 : hsNorm 0 (Pi.single idx (1 : ℂ)) = 1 := by
        unfold hsNorm hsNormSq stdWeight
        have hsum : (∑ k : HeadIdx4 h, (∏ _r : Fin 4, ((k.val _r : ℝ) + 1) ^ 0) ^ 2 *
            ‖(Pi.single idx (1 : ℂ) : HeadIdx4 h → ℂ) k‖ ^ 2) = 1 := by
          rw [Finset.sum_eq_single idx]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hsum, Real.sqrt_one]
      simpa [C_dr, hp0, mul_one] using h0
    have he_bd : ∀ b u v aux, ‖eWt b u v aux‖ ≤ B_wt_det * ((h : ℝ) + 1) ^ 8 := fun b u v aux => by
      cases b
      · dsimp only [eWt, edgeFactorWeight]
        have h1 := hαPM_bd u v
        have h2 : 2 * (2 + A_star) ≤ B_wt_det := by
          rw [hBwtdet_def]; nlinarith only [hA_nn, hCdr_nn]
        exact h1.trans (h2.trans (le_mul_of_one_le_right hBwt_nn (one_le_pow₀ h1h)))
      · dsimp only [eWt, edgeFactorWeight]
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have h1 := hβPM_bd u v
        have h2 : ‖cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 v‖ ≤ C_dr * ((h : ℝ) + 1) ^ 8 := by
          have := norm_cellDressedTensor_le hl (s := s) hJ ξ.toSub.val u aux.1 aux.2 v
          rw [← HsHead.norm_def] at this
          exact this.trans (mul_le_of_le_one_right (by positivity) hξ_le1)
        calc 4 * ‖βPM u v‖ * ‖cellDressedTensor hl hJ ξ.toSub.val u aux.1 aux.2 v‖
            ≤ 4 * 2 * (C_dr * ((h : ℝ) + 1) ^ 8) := by gcongr
          _ = (4 * 2 * C_dr) * ((h : ℝ) + 1) ^ 8 := (mul_assoc (4 * 2 : ℝ) C_dr _).symm
          _ ≤ B_wt_det * ((h : ℝ) + 1) ^ 8 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hBwtdet_def]; nlinarith only [hA_nn, hCdr_nn]
    dsimp only [cDet]
    simp only [norm_mul]
    calc _ ≤ (C_dr * ((h : ℝ) + 1) ^ 8) * (B_wt_det * ((h : ℝ) + 1) ^ 8) * (B_wt_det * ((h : ℝ) + 1) ^ 8) *
            (B_wt_det * ((h : ℝ) + 1) ^ 8) * (B_wt_det * ((h : ℝ) + 1) ^ 8) := by
          have := he_bd b₄ u₀ u₃ a₄; have := he_bd b₃ u₃ u₂ a₃; have := he_bd b₂ u₂ u₁ a₂; have := he_bd b₁ u₁ u₀ a₁
          gcongr
      _ = C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40 :=
          (show ∀ a b c : ℝ, (a * c ^ 8) * (b * c ^ 8) * (b * c ^ 8) * (b * c ^ 8) * (b * c ^ 8) =
            a * b ^ 4 * c ^ 40 by intros; ring) C_dr B_wt_det ((h : ℝ) + 1)
  have hproj_norm : ∀ (g : HeadIdx4 h → ℂ) {B : ℝ}, 0 ≤ B → (∀ idx, ‖g idx‖ ≤ B) →
      ‖projCLM g‖ ≤ ((h : ℝ) + 1) ^ (4 * s + 2) * B := fun g {B} hB hg => by
    change hsNorm s (hermCyclicProj h g) ≤ _
    refine (hsNorm_hermCyclicProj_le s h g).trans ?_
    unfold hsNorm hsNormSq
    have hstd_le : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ r : Fin 4, ((idx.val r : ℝ) + 1) ^ s
          ≤ ∏ _r : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun r _ => by
            have hi : idx.val r ≤ h := le_trans (Finset.single_le_sum (f := fun j => idx.val j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
            exact pow_le_pow_left₀ (by positivity) (by have : (idx.val r : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi; linarith) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hcard_hd : (Fintype.card (HeadIdx4 h) : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      have hc : Fintype.card (HeadIdx4 h) ≤ (h + 1) ^ 4 := by
        let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun idx r =>
          ⟨idx.val r, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => idx.val j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩
        have hinj : Function.Injective emb := fun a b hab => by
          apply Subtype.ext; funext r; exact congrArg Fin.val (congrFun hab r)
        simpa using Fintype.card_le_of_injective emb hinj
      exact_mod_cast hc
    have hsq_le : ∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖g idx‖ ^ 2 ≤
        (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by
      calc ∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖g idx‖ ^ 2
          ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2 := Finset.sum_le_sum fun idx _ =>
            mul_le_mul (pow_le_pow_left₀ (stdWeight_pos s idx.val).le (hstd_le idx) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hg idx) 2) (sq_nonneg _) (sq_nonneg _)
        _ = (Fintype.card (HeadIdx4 h) : ℝ) * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((h : ℝ) + 1) ^ 4 * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_hd (by positivity)
        _ = (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by
            rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  -- Split `physMeanMap - (modelFourCycleFlat - natVec) = (∫ sampleFourCycle - ∫ sampleDet) + (∫ sampleDet - modelFourCycleFlat)`!
  have hwt_meas : ∀ q : Iterm, Measurable (fun w : FactorySpace (2 ^ L.N i) J₀ => wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) := fun q => by
    have heq : (fun w : FactorySpace (2 ^ L.N i) J₀ => wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) =
        fun w => ∑ perm : Equiv.Perm (Fin (2 ^ L.N i)),
          if w.2.2 = perm then wordTrace hJ₀ hJ hJ₀D perm Q₀ (qWord q) w.2.1 else 0 := funext fun w => by
      rw [Finset.sum_eq_single w.2.2]
      · simp
      · intro perm _ hne; simp [hne.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun perm _ => Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_snd.comp measurable_snd) (show MeasurableSet ({perm} : Set (Equiv.Perm (Fin (2 ^ L.N i)))) from trivial)
    · exact (wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ (qWord q)).measurable.comp (measurable_fst.comp measurable_snd)
  have hwt_norm_le : ∀ q (w : FactorySpace (2 ^ L.N i) J₀), ‖wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1‖ ≤ (Mbar + 1) ^ 12 := fun q w => by
    have hlen : (qWord q).length ≤ 12 := by
      rcases q with ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩
      dsimp only [qWord]; rw [List.length_ofFn, fourEdgeLen_succ]
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
    exact (wordTrace_norm_le hDnat hJ₀ hJ hJ₀D w.2.2 (by positivity) (by linarith) (qWord q) w.2.1).trans
      (pow_le_pow_right₀ (by linarith) hlen)
  have hwt_int : ∀ q : Iterm, Integrable (fun w => wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) μ := fun q =>
    Integrable.of_bound (hwt_meas q).aestronglyMeasurable ((Mbar + 1) ^ 12) (ae_of_all _ fun w => hwt_norm_le q w)
  have hsDet_meas : Measurable sampleDet := by
    have heq : sampleDet = fun w => projCLM (fun idx => ∑ q : Iterm, cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) :=
      funext hsampleDet_eq
    rw [heq]
    exact projCLM.continuous.measurable.comp (measurable_pi_lambda _ fun idx =>
      Finset.measurable_sum Finset.univ fun q _ => measurable_const.mul (hwt_meas q))
  have hsDet_norm : ∀ w, ‖sampleDet w‖ ≤ 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 *
      ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 := fun w => by
    rw [hsampleDet_eq w]
    refine (hproj_norm (B := (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * (C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40 * (Mbar + 1) ^ 12)) _ (by positivity) fun idx => ?_).trans ?_
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ q : Iterm, ‖cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1‖
          ≤ ∑ _q : Iterm, (C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) * (Mbar + 1) ^ 12 :=
            Finset.sum_le_sum fun q _ => by rw [norm_mul]; exact mul_le_mul (hcDet_bd idx q) (hwt_norm_le q w) (norm_nonneg _) (by positivity)
        _ = (Fintype.card Iterm : ℝ) * (C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40 * (Mbar + 1) ^ 12) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * (C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40 * (Mbar + 1) ^ 12) :=
            mul_le_mul_of_nonneg_right hcard_Iterm (by positivity)
    · have hp : ((h : ℝ) + 1) ^ (4 * s + 2) * ((h : ℝ) + 1) ^ 40 = ((h : ℝ) + 1) ^ (4 * s + 42) := by
        rw [← pow_add]
      have heq := (show ∀ h1 h2 k c1 c2 m12 : ℝ,
          h1 * (16 * k * (c1 * c2 * h2 * m12)) = 16 * c1 * c2 * m12 * (h1 * h2) * k by intros; ring)
        (((h : ℝ) + 1) ^ (4 * s + 2)) (((h : ℝ) + 1) ^ 40) (((J₀ : ℝ) * (J : ℝ)) ^ 12)
        C_dr (B_wt_det ^ 4) ((Mbar + 1) ^ 12)
      rw [hp] at heq
      exact le_of_eq heq
  have hsDet_int : Integrable sampleDet μ :=
    Integrable.of_bound hsDet_meas.aestronglyMeasurable _ (ae_of_all _ hsDet_norm)
  have hsFour_int : Integrable (fun w => sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star w ξ) μ :=
    Integrable.of_bound (sampleFourCycle_measurable hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star ξ).aestronglyMeasurable (C_B * ((h : ℝ) + 1) ^ (4 * s + 8))
      (ae_of_all _ fun w => (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ h w hξ_leR).1)
  have hsplit_main : physMeanMap (c := c) hl L s hSeq A_star G_star i ξ -
        (modelFourCycleFlat hl (s := s) (h := h) hJ pPM m ξ - natVec) =
      (∫ w, (sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w ξ - sampleDet w) ∂μ) +
      ((∫ w, sampleDet w ∂μ) - modelFourCycleFlat hl (s := s) (h := h) hJ pPM m ξ) := by
    unfold physMeanMap; rw [integral_sub hsFour_int hsDet_int]; abel
  rw [hsplit_main]
  refine (norm_add_le _ _).trans ?_
  -- STEP A: `‖∫ w, (sampleFourCycle w ξ - sampleDet w) ∂μ‖ ≤ (1 / 2) * D_i^{-1/10}` via `norm_integral_le_good_bad_u`!
  have hStepA : ‖∫ w, (sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w ξ - sampleDet w) ∂μ‖ ≤ (1 / 2 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
    let B_g : ℝ := C_pieceA * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ))
    let B_b : ℝ := C_bad_tot * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)
    have hgoodA : ∀ w ∈ G, ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w ξ - sampleDet w‖ ≤ B_g := fun w hw => by
      obtain ⟨hne, hAw, _⟩ := hsub_on_G w hw
      have hCw := hC_on_G w hw ξ
      rcases hw with ⟨hgood, hch, hpure⟩
      rcases hgood with ⟨href, hocc, hhaar⟩
      let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w.2.2
      let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀
      let Q_mat := unblocks sl Q_base
      let Y_mat := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
      let Y_blk := asBlocks sl Y_mat
      let Z_Q := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Q_mat)
      let Z_Y := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Y_mat)
      let M_real := permChartMatrix hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w
      have hY_herm : Y_mat.IsHermitian := conjugateSample_isHermitian hJ₀D w.2.2 w.2.1 hQ0_herm
      have hY_norm : ‖Y_mat‖ ≤ Mbar := (conjugateSample_opNorm_le hJ₀D w.2.2 w.2.1 Q₀).trans hQ0_norm
      have hdim : ∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u) = (D i : ℝ) := by
        dsimp only [D, Joint.size]
        have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ L.N i := by
          simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
        exact_mod_cast hcard
      have hgb := goodBranch_core hDpos hdim (isHermitian_asBlocks sl hY_herm)
        (by rw [l2_opNorm_asBlocks]; exact hY_norm) hMbar_pos.le
        href.2.2.2.2.1 href.2.2.2.2.2.1 hhaar.1 hhaar.2 href.2.2.2.2.2.2.2.1
      have hQ_eq : Q_base = calibrateBlocks (FibreOf sl) (D i : ℝ) (centerBlocks Y_blk) := by
        dsimp only [Q_base]; unfold factoryBaseBlocks; rw [dif_pos ⟨href, hocc, hhaar⟩]
      have hQ_herm : Q_mat.IsHermitian := by
        have : Q_base.IsHermitian := by rw [hQ_eq]; exact hgb.1.self_adjoint
        exact isHermitian_unblocks sl this
      have hQ_norm : ‖Q_mat‖ ≤ Mbar + 1 := by
        rw [l2_opNorm_unblocks, hQ_eq]
        exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hgb.1.norm
      have hQ_diff : ‖Q_mat - Y_mat‖ ≤ (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i := by
        have hsub : Q_mat - Y_mat = unblocks sl (Q_base - Y_blk) := by ext p q; simp [Q_mat, Y_blk, unblocks, asBlocks]
        rw [hsub, l2_opNorm_unblocks, hQ_eq, ← hK_eq]; exact hgb.2
      have hMreal_eq : M_real = unblocks sl (chartBlocks (FibreOf sl) (D i : ℝ) Q_base Z_Q) := by
        dsimp only [M_real]; unfold permChartMatrix; dsimp only; rw [if_pos ⟨⟨href, hocc, hhaar⟩, hch⟩]
      have hMreal_norm : ‖M_real‖ ≤ M_op := by
        have hcc := permChartMatrix_chartCore hl hN1 hJ₀ hJ hJ₀D hJD Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
          nBar Q₀ hA_nn hG_nn hCZ_pos.le (fun _ => ξ.toSub.val) w ξ.toSub.property hξ_leR
          (fun Q hQ => (hZ_bd hJ₀ hJ w.2.2 ξ.toSub.property).1 hQ)
        have hsq : ‖M_real‖ ^ 2 ≤ M_real_ceil ^ 2 := by
          have h := hcc.2.norm
          change ‖asBlocks (factorySlot hJ₀ hJ w) M_real‖ ^ 2 ≤ M_real_ceil ^ 2 at h
          rw [l2_opNorm_asBlocks] at h
          exact h
        have hceil_nn : 0 ≤ M_real_ceil := by
          dsimp only [M_real_ceil]; unfold factoryNormCeil; positivity
        have h1 : ‖M_real‖ ≤ M_real_ceil := (sq_le_sq₀ (norm_nonneg _) hceil_nn).mp hsq
        exact h1.trans ((le_max_left _ _).trans (by rw [hMop_def]; linarith))
      have hZY_norm : ‖Z_Y‖ ≤ C_Z * (Mbar + 1) ^ 3 := by
        rw [l2_opNorm_asBlocks]
        have h1 := (hZ_bd hJ₀ hJ w.2.2 ξ.toSub.property).1 hY_herm
        rw [← HsHead.norm_def] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3) hCZ_pos.le) (norm_nonneg _)).trans
          (mul_le_of_le_one_right (by positivity) hξ_le1))
      have hZQ_norm : ‖Z_Q‖ ≤ C_Z * (Mbar + 1) ^ 3 := by
        rw [l2_opNorm_asBlocks]
        have h1 := (hZ_bd hJ₀ hJ w.2.2 ξ.toSub.property).1 hQ_herm
        rw [← HsHead.norm_def] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hQ_norm 3) hCZ_pos.le) (norm_nonneg _)).trans
          (mul_le_of_le_one_right (by positivity) hξ_le1))
      have hZQ_sub_ZY : ‖Z_Q - Z_Y‖ ≤ C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i := by
        have hsub : Z_Q - Z_Y = asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Q_mat -
            chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Y_mat) := by ext p q; simp [Z_Q, Z_Y, asBlocks]
        rw [hsub, l2_opNorm_asBlocks]
        have h1 := (hZ_bd hJ₀ hJ w.2.2 ξ.toSub.property).2 hQ_herm hY_herm
        rw [← HsHead.norm_def] at h1
        have hquad : ‖Q_mat‖ ^ 2 + ‖Q_mat‖ * ‖Y_mat‖ + ‖Y_mat‖ ^ 2 ≤ 3 * (Mbar + 1) ^ 2 := by
          nlinarith only [norm_nonneg Q_mat, norm_nonneg Y_mat, hQ_norm, hY_norm]
        have hHtol_nn : 0 ≤ factoryHaarTol L.N i := by unfold factoryHaarTol; positivity
        calc _ ≤ C_Z * (3 * (Mbar + 1) ^ 2) * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) * 1 :=
              h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hquad hCZ_pos.le) hQ_diff (norm_nonneg _) (by positivity))
                hξ_le1 (norm_nonneg _) (by positivity))
          _ = _ := by ring
      have hMdet_norm : ‖M_det w‖ ≤ M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by
        dsimp only [M_det, detEdgeMat]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : ‖unblocks sl (schurMul αPM Y_blk)‖ ≤ (2 * (2 + A_star)) * (Mbar + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by
          rw [l2_opNorm_unblocks]
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl) αPM (by positivity) (fun u v _ _ => hαPM_bd u v)
          rw [hK_eq] at hs
          calc ‖schurMul αPM Y_blk‖ = ‖schurMulCLM (E := FibreOf sl) αPM Y_blk‖ := rfl
            _ ≤ ‖schurMulCLM (E := FibreOf sl) αPM‖ * ‖Y_blk‖ := (schurMulCLM (E := FibreOf sl) αPM).le_opNorm Y_blk
            _ ≤ (((J₀ : ℝ) * (J : ℝ)) ^ 2 * (2 * (2 + A_star))) * (Mbar + 1) :=
                mul_le_mul hs (by rw [l2_opNorm_asBlocks]; linarith) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have h2 : ‖unblocks sl (schurMul βPM Z_Y)‖ ≤ 2 * C_Z * (Mbar + 1) ^ 3 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by
          rw [l2_opNorm_unblocks]
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl) βPM (by norm_num) (fun u v _ _ => hβPM_bd u v)
          rw [hK_eq] at hs
          calc ‖schurMul βPM Z_Y‖ = ‖schurMulCLM (E := FibreOf sl) βPM Z_Y‖ := rfl
            _ ≤ ‖schurMulCLM (E := FibreOf sl) βPM‖ * ‖Z_Y‖ := (schurMulCLM (E := FibreOf sl) βPM).le_opNorm Z_Y
            _ ≤ (((J₀ : ℝ) * (J : ℝ)) ^ 2 * 2) * (C_Z * (Mbar + 1) ^ 3) :=
                mul_le_mul hs hZY_norm (norm_nonneg _) (by positivity)
            _ = _ := by ring
        calc ‖unblocks sl (schurMul αPM Y_blk) + unblocks sl (schurMul βPM Z_Y)‖
            ≤ ‖unblocks sl (schurMul αPM Y_blk)‖ + ‖unblocks sl (schurMul βPM Z_Y)‖ := norm_add_le _ _
          _ ≤ M_det_ceil * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by dsimp only [M_det_ceil]; linarith
          _ ≤ M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2 := by
              have : M_det_ceil ≤ M_op := (le_max_right _ _).trans (by rw [hMop_def]; linarith)
              gcongr
      have hαβ_diff : ∀ u v : Fin J₀ × Fin J,
          ‖chartAlpha (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - αPM u v‖ ≤
            C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) ∧
          ‖chartBeta (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - βPM u v‖ ≤
            C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun u v => by
        by_cases huv : u ≠ v
        · have hpm_pos : 0 < prescribedMass (FibreOf sl) (D i : ℝ) u v := by
            unfold prescribedMass
            rw [if_neg huv.symm, sub_zero]
            have hu : 0 < Joint.size (FibreOf sl u) := lt_of_lt_of_le hnStar_pos (hnMin.2 w.2.2 hocc u)
            have hv : 0 < Joint.size (FibreOf sl v) := lt_of_lt_of_le hnStar_pos (hnMin.2 w.2.2 hocc v)
            positivity
          have hact : sdPM.mask u v := ⟨huv, hpPM_pos u, hpPM_pos v⟩
          have hcond : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) (D i : ℝ) u v := ⟨huv, hpm_pos⟩
          unfold chartAlpha chartBeta; dsimp only [αPM, βPM]; unfold symAlpha symBeta
          rw [if_pos hcond, if_pos hact, if_pos hcond, if_pos hact]
          have hpc_lo : (1 / 2 : ℝ) ≤ 1 + projCurve (FibreOf sl) (D i : ℝ) Q_base Z_Q u v := by
            linarith [projCurve_nonneg (FibreOf sl) (D i : ℝ) Q_base Z_Q u v]
          have hsym_lo := hsymC_lo u v ξ hξ
          have hinv_diff : |(Real.sqrt (1 + projCurve (FibreOf sl) (D i : ℝ) Q_base Z_Q u v))⁻¹ - symInvSqrt sdPM u v ξ| ≤
              2 * (C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
            unfold symInvSqrt
            have h1 := invSqrt_one_add_sub_le
              (x := projCurve (FibreOf sl) (D i : ℝ) Q_base Z_Q u v) (y := symC sdPM u v ξ ξ)
              (by linarith only [hpc_lo]) (by linarith only [hsym_lo])
            have h2 := (hCw u v).trans (mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (norm_nonneg ξ) hξ_le1))
            linarith
          have hA_diff := (hAw ξ u v).trans (mul_le_of_le_one_right (by positivity) hξ_le1)
          have h1subA_le : ‖(1 : ℂ) - measA (FibreOf sl) (D i : ℝ) Q_base Z_Q u v‖ ≤ 1 + A_star := by
            have ha1 : ‖measA (FibreOf sl) (D i : ℝ) Q_base Z_Q u v‖ ≤ A_star :=
              (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans (hch ξ.toSub.val ξ.toSub.property hξ_le1).1
            exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
          constructor
          · set g1 : ℂ := (((Real.sqrt (1 + projCurve (FibreOf sl) (D i : ℝ) Q_base Z_Q u v))⁻¹ : ℝ) : ℂ)
            set g2 : ℂ := ((symInvSqrt sdPM u v ξ : ℝ) : ℂ)
            set a1 : ℂ := measA (FibreOf sl) (D i : ℝ) Q_base Z_Q u v
            set a2 : ℂ := sdPM.A u v ξ
            have hsp : g1 * (1 - a1) - g2 * (1 - a2) = (g1 - g2) * (1 - a1) + g2 * (a2 - a1) := by ring
            rw [hsp]
            have hg2_le : ‖g2‖ ≤ 2 := by
              dsimp only [g2]; unfold symInvSqrt; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
              have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 + symC sdPM u v ξ ξ) := by
                rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
              exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)
            have hg_sub : ‖g1 - g2‖ ≤ 2 * (C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
              dsimp only [g1, g2]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hinv_diff
            calc ‖(g1 - g2) * (1 - a1) + g2 * (a2 - a1)‖
                ≤ ‖g1 - g2‖ * ‖1 - a1‖ + ‖g2‖ * ‖a1 - a2‖ := by
                  rw [norm_sub_rev a1 a2, ← norm_mul, ← norm_mul]; exact norm_add_le _ _
              _ ≤ (2 * (C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) * (1 + A_star) +
                  2 * (C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
                  add_le_add (mul_le_mul hg_sub h1subA_le (norm_nonneg _) (by positivity))
                    (mul_le_mul hg2_le hA_diff (norm_nonneg _) (by norm_num))
              _ ≤ C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
                  rw [hCαβ_def]
                  have hnn : 0 ≤ ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
                  have hcoef : 2 * C_C_err * (1 + A_star) + 2 * C_A_err ≤
                      (1 + A_star) * (2 * C_C_err) + 2 * C_A_err + 2 * C_C_err := by
                    linarith only [hCC_nn]
                  calc (2 * (C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) * (1 + A_star) +
                        2 * (C_A_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
                      = (2 * C_C_err * (1 + A_star) + 2 * C_A_err) *
                        (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
                        (show ∀ a b c hh kk dd : ℝ,
                          (2 * (a * hh * kk * dd)) * b + 2 * (c * hh * kk * dd) = (2 * a * b + 2 * c) * (hh * kk * dd) by intros; ring)
                          C_C_err (1 + A_star) C_A_err (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ P_K) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
                    _ ≤ ((1 + A_star) * (2 * C_C_err) + 2 * C_A_err + 2 * C_C_err) *
                        (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
                        mul_le_mul_of_nonneg_right hcoef hnn
                    _ = _ := by simp only [mul_assoc]
          · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            refine hinv_diff.trans ?_
            rw [hCαβ_def]
            have hnn : 0 ≤ ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
            have hcoef : 2 * C_C_err ≤ (1 + A_star) * (2 * C_C_err) + 2 * C_A_err + 2 * C_C_err := by
              have h1 : 0 ≤ (1 + A_star) * (2 * C_C_err) := mul_nonneg (by linarith only [hA_nn]) (by linarith only [hCC_nn])
              linarith only [h1, hCA_nn]
            calc 2 * (C_C_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
                = (2 * C_C_err) * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
                  simp only [mul_assoc]
              _ ≤ ((1 + A_star) * (2 * C_C_err) + 2 * C_A_err + 2 * C_C_err) *
                  (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcoef hnn
              _ = _ := by simp only [mul_assoc]
        · unfold chartAlpha chartBeta; dsimp only [αPM, βPM]; unfold symAlpha symBeta
          have hc1 : ¬ (u ≠ v ∧ 0 < prescribedMass (FibreOf sl) (D i : ℝ) u v) := fun hc => huv hc.1
          have hc2 : ¬ sdPM.mask u v := fun hc => huv hc.1
          rw [if_neg hc1, if_neg hc2, if_neg hc1, if_neg hc2, _root_.sub_self, _root_.sub_self, norm_zero]
          exact ⟨by positivity, by positivity⟩
      have hM_diff : ‖M_real - M_det w‖ ≤ C_diffM * ((h : ℝ) + 1) ^ P_h *
          ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have hdecomp_r : chartBlocks (FibreOf sl) (D i : ℝ) Q_base Z_Q =
            schurMul (chartAlpha (FibreOf sl) (D i : ℝ) Q_base Z_Q) Q_base +
            schurMul (chartBeta (FibreOf sl) (D i : ℝ) Q_base Z_Q) Z_Q := by
          ext p q; simpa [Matrix.add_apply, schurMul, Matrix.of_apply] using
            chartBlocks_apply_decomp (FibreOf sl) (D i : ℝ) Q_base Z_Q p q
        have hsub_unb : M_real - M_det w = unblocks sl
            ((schurMul (fun u v => chartAlpha (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - αPM u v) Q_base +
              schurMul αPM (Q_base - Y_blk)) +
             (schurMul (fun u v => chartBeta (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - βPM u v) Z_Q +
              schurMul βPM (Z_Q - Z_Y))) := by
          rw [hMreal_eq, hdecomp_r]; dsimp only [M_det, detEdgeMat]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ext p q
          simp only [Matrix.sub_apply, Matrix.add_apply, unblocks, Matrix.submatrix_apply, schurMul, Matrix.of_apply]
          ring
        rw [hsub_unb, l2_opNorm_unblocks]
        have ht1 : ‖schurMul (fun u v => chartAlpha (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - αPM u v) Q_base‖ ≤
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) * (Mbar + 1) := by
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl)
            (fun u v => chartAlpha (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - αPM u v) (by positivity)
            (fun u v _ _ => (hαβ_diff u v).1)
          rw [hK_eq] at hs
          calc _ ≤ ‖schurMulCLM (E := FibreOf sl) _‖ * ‖Q_base‖ := (schurMulCLM (E := FibreOf sl) _).le_opNorm Q_base
            _ ≤ _ := mul_le_mul hs (by rw [← l2_opNorm_unblocks sl]; exact hQ_norm) (norm_nonneg _) (by positivity)
        have ht2 : ‖schurMul αPM (Q_base - Y_blk)‖ ≤
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (2 * (2 + A_star)) * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl) αPM (by positivity) (fun u v _ _ => hαPM_bd u v)
          rw [hK_eq] at hs
          have hqb : ‖Q_base - Y_blk‖ ≤ (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            have h1 : ‖Q_base - Y_blk‖ = ‖Q_mat - Y_mat‖ := by
              rw [← l2_opNorm_unblocks sl]
              exact congrArg norm (by ext p q; simp [Q_mat, Y_blk, unblocks, asBlocks])
            rw [h1]
            have hH : factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
              unfold factoryHaarTol; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
            exact hQ_diff.trans (mul_le_mul_of_nonneg_left hH (by positivity))
          calc _ ≤ ‖schurMulCLM (E := FibreOf sl) αPM‖ * ‖Q_base - Y_blk‖ := (schurMulCLM (E := FibreOf sl) αPM).le_opNorm _
            _ ≤ _ := mul_le_mul hs hqb (norm_nonneg _) (by positivity)
        have ht3 : ‖schurMul (fun u v => chartBeta (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - βPM u v) Z_Q‖ ≤
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) * (C_Z * (Mbar + 1) ^ 3) := by
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl)
            (fun u v => chartBeta (FibreOf sl) (D i : ℝ) Q_base Z_Q u v - βPM u v) (by positivity)
            (fun u v _ _ => (hαβ_diff u v).2)
          rw [hK_eq] at hs
          calc _ ≤ ‖schurMulCLM (E := FibreOf sl) _‖ * ‖Z_Q‖ := (schurMulCLM (E := FibreOf sl) _).le_opNorm Z_Q
            _ ≤ _ := mul_le_mul hs hZQ_norm (norm_nonneg _) (by positivity)
        have ht4 : ‖schurMul βPM (Z_Q - Z_Y)‖ ≤
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * 2 * (C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
          have hs := schurMulCLM_opNorm_le_card_sq (E := FibreOf sl) βPM (by norm_num) (fun u v _ _ => hβPM_bd u v)
          rw [hK_eq] at hs
          have hH : factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            unfold factoryHaarTol; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          calc _ ≤ ‖schurMulCLM (E := FibreOf sl) βPM‖ * ‖Z_Q - Z_Y‖ := (schurMulCLM (E := FibreOf sl) βPM).le_opNorm _
            _ ≤ _ := mul_le_mul hs (hZQ_sub_ZY.trans (mul_le_mul_of_nonneg_left hH (by positivity))) (norm_nonneg _) (by positivity)
        have hK3 : ((J₀ : ℝ) * (J : ℝ)) ^ 3 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) := pow_le_pow_right₀ hK_ge1 (by omega)
        have hK2 : ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 2) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) := pow_le_pow_right₀ hK_ge1 (by omega)
        have hh1 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ P_h := one_le_pow₀ h1h
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
        have hs1 : ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) * (Mbar + 1) +
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (C_αβ_err * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) * (C_Z * (Mbar + 1) ^ 3) ≤
            C_αβ_err * (Mbar + 1 + C_Z * (Mbar + 1) ^ 3) * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hrew : ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K = ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 2) := by
            rw [pow_add]; ring
          calc _ = C_αβ_err * (Mbar + 1 + C_Z * (Mbar + 1) ^ 3) * ((h : ℝ) + 1) ^ P_h *
                  (((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                (show ∀ k2 c hh kp dd m1 m2 : ℝ,
                  k2 * (c * hh * kp * dd) * m1 + k2 * (c * hh * kp * dd) * m2 =
                  c * (m1 + m2) * hh * (k2 * kp) * dd by intros; ring)
                  (((J₀ : ℝ) * (J : ℝ)) ^ 2) C_αβ_err (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ P_K)
                  ((D i : ℝ) ^ (-(1 / 8 : ℝ))) (Mbar + 1) (C_Z * (Mbar + 1) ^ 3)
            _ ≤ C_αβ_err * (Mbar + 1 + C_Z * (Mbar + 1) ^ 3) * ((h : ℝ) + 1) ^ P_h *
                  ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [hrew]; gcongr
        have hs2 : ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (2 * (2 + A_star)) * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) +
            ((J₀ : ℝ) * (J : ℝ)) ^ 2 * 2 * (C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) ≤
            ((2 * (2 + A_star)) * (2 * Mbar + 3) + 2 * C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3)) *
              ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          calc _ = ((2 * (2 + A_star)) * (2 * Mbar + 3) + 2 * C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3)) *
                  1 * ((J₀ : ℝ) * (J : ℝ)) ^ 3 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                (show ∀ k a b c1 c3 d : ℝ,
                  k ^ 2 * a * (b * k * d) + k ^ 2 * 2 * (c1 * 3 * c3 * b * k * d) =
                  (a * b + 2 * c1 * 3 * c3 * b) * 1 * k ^ 3 * d by intros; ring)
                  ((J₀ : ℝ) * (J : ℝ)) (2 * (2 + A_star)) (2 * Mbar + 3) C_Z ((Mbar + 1) ^ 2) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
            _ ≤ ((2 * (2 + A_star)) * (2 * Mbar + 3) + 2 * C_Z * 3 * (Mbar + 1) ^ 2 * (2 * Mbar + 3)) *
                  ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by gcongr
        rw [hCdiffM_def]
        exact (add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)).trans
          (by linarith only [hs1, hs2])
      have hMreal_leB : ‖M_real‖ ≤ M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2 :=
        hMreal_norm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK_ge1))
      have hobs0 := norm_cellFourCycleObs4_sub_le hl hDnat hJ₀ hJ w.2.2 s h
        M_real M_real M_real M_real (M_det w) (M_det w) (M_det w) (M_det w)
      have hobs : ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M_real M_real M_real M_real -
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (M_det w) (M_det w) (M_det w) (M_det w)‖ ≤
          4 * C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2) ^ 3 * ‖M_real - M_det w‖ := by
        let B_op : ℝ := M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2
        have hB_nn : 0 ≤ B_op := by dsimp only [B_op]; positivity
        have hd_nn : 0 ≤ ‖M_real - M_det w‖ := norm_nonneg _
        have h1 : ‖M_real - M_det w‖ * ‖M_real‖ * ‖M_real‖ * ‖M_real‖ ≤ ‖M_real - M_det w‖ * B_op ^ 3 := by
          have h3 : ‖M_real‖ * ‖M_real‖ * ‖M_real‖ ≤ B_op ^ 3 := by
            rw [pow_three, ← mul_assoc]
            exact mul_le_mul (mul_le_mul hMreal_leB hMreal_leB (norm_nonneg _) hB_nn) hMreal_leB (norm_nonneg _) (mul_nonneg hB_nn hB_nn)
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left h3 hd_nn
        have h2 : ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ * ‖M_real‖ ≤ ‖M_real - M_det w‖ * B_op ^ 3 := by
          have h3 : ‖M_det w‖ * ‖M_real‖ * ‖M_real‖ ≤ B_op ^ 3 := by
            rw [pow_three, ← mul_assoc]
            exact mul_le_mul (mul_le_mul hMdet_norm hMreal_leB (norm_nonneg _) hB_nn) hMreal_leB (norm_nonneg _) (mul_nonneg hB_nn hB_nn)
          have h4 := mul_le_mul_of_nonneg_left h3 hd_nn
          linarith only [h4, (show ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ * ‖M_real‖ =
            ‖M_real - M_det w‖ * (‖M_det w‖ * ‖M_real‖ * ‖M_real‖) by ring)]
        have h3 : ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ ≤ ‖M_real - M_det w‖ * B_op ^ 3 := by
          have h3' : ‖M_det w‖ * ‖M_det w‖ * ‖M_real‖ ≤ B_op ^ 3 := by
            rw [pow_three, ← mul_assoc]
            exact mul_le_mul (mul_le_mul hMdet_norm hMdet_norm (norm_nonneg _) hB_nn) hMreal_leB (norm_nonneg _) (mul_nonneg hB_nn hB_nn)
          have h4 := mul_le_mul_of_nonneg_left h3' hd_nn
          linarith only [h4, (show ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ =
            ‖M_real - M_det w‖ * (‖M_det w‖ * ‖M_det w‖ * ‖M_real‖) by ring)]
        have h4 : ‖M_det w‖ * ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ ≤ ‖M_real - M_det w‖ * B_op ^ 3 := by
          have h3' : ‖M_det w‖ * ‖M_det w‖ * ‖M_det w‖ ≤ B_op ^ 3 := by
            rw [pow_three, ← mul_assoc]
            exact mul_le_mul (mul_le_mul hMdet_norm hMdet_norm (norm_nonneg _) hB_nn) hMdet_norm (norm_nonneg _) (mul_nonneg hB_nn hB_nn)
          have h4' := mul_le_mul_of_nonneg_left h3' hd_nn
          linarith only [h4', (show ‖M_det w‖ * ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ =
            ‖M_real - M_det w‖ * (‖M_det w‖ * ‖M_det w‖ * ‖M_det w‖) by ring)]
        have hsum : ‖M_real - M_det w‖ * ‖M_real‖ * ‖M_real‖ * ‖M_real‖ +
            ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ * ‖M_real‖ +
            ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ * ‖M_real‖ +
            ‖M_det w‖ * ‖M_det w‖ * ‖M_det w‖ * ‖M_real - M_det w‖ ≤
            4 * B_op ^ 3 * ‖M_real - M_det w‖ := by linarith only [h1, h2, h3, h4]
        have hC4_eq : (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ (4 * s + 8) =
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) := by rw [hCG_def]
        dsimp only at hobs0
        rw [hC4_eq] at hobs0
        refine hobs0.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
        exact (show ∀ cg hh b3 d : ℝ, (cg * hh) * (4 * b3 * d) = 4 * cg * hh * b3 * d by intros; ring)
          C_G (((h : ℝ) + 1) ^ (4 * s + 8)) (B_op ^ 3) ‖M_real - M_det w‖
      have hsc_eq : sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w ξ =
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M_real M_real M_real M_real := by
        unfold sampleFourCycle; rw [← cellFourCycleObs4_diag]
      rw [hsc_eq]; dsimp only [sampleDet, B_g]
      have hK9 : ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 9) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := pow_le_pow_right₀ hK_ge1 (by omega)
      have hCpc : 4 * C_G * M_op ^ 3 * C_diffM ≤ C_pieceA := by rw [hCpieceA_def]; linarith
      calc _ ≤ 4 * C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (M_op * ((J₀ : ℝ) * (J : ℝ)) ^ 2) ^ 3 *
              (C_diffM * ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
            hobs.trans (mul_le_mul_of_nonneg_left hM_diff (by positivity))
        _ = (4 * C_G * M_op ^ 3 * C_diffM) * (((h : ℝ) + 1) ^ (4 * s + 8) * ((h : ℝ) + 1) ^ P_h) *
              ((((J₀ : ℝ) * (J : ℝ)) ^ 2) ^ 3 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [mul_pow M_op (((J₀ : ℝ) * (J : ℝ)) ^ 2) 3]
            exact ((show ∀ cg hh1 m3 k6 cd hh2 kp dd : ℝ,
              4 * cg * hh1 * (m3 * k6) * (cd * hh2 * kp * dd) = (4 * cg * m3 * cd) * (hh1 * hh2) * (k6 * kp) * dd by intros; ring)
              C_G (((h : ℝ) + 1) ^ (4 * s + 8)) (M_op ^ 3) ((((J₀ : ℝ) * (J : ℝ)) ^ 2) ^ 3)
              C_diffM (((h : ℝ) + 1) ^ P_h) (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 3)) ((D i : ℝ) ^ (-(1 / 8 : ℝ))))
        _ = (4 * C_G * M_op ^ 3 * C_diffM) * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) *
              ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 9) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            have h23 : 2 * 3 + (P_K + 3) = P_K + 9 := by omega
            rw [← pow_add, ← pow_mul, ← pow_add, h23]
        _ ≤ C_pieceA * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            gcongr
    have hbadA : ∀ w, ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w ξ - sampleDet w‖ ≤ B_b := fun w => by
      have h1 := (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ h w hξ_leR).1
      have h2 := hsDet_norm w
      have hp1 : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) := pow_le_pow_right₀ h1h (by omega)
      have hp2 : ((h : ℝ) + 1) ^ (4 * s + 42) ≤ ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
      have hK1 : (1 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := one_le_pow₀ hK_ge1
      have hK12 : ((J₀ : ℝ) * (J : ℝ)) ^ 12 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := pow_le_pow_right₀ hK_ge1 (by omega)
      have hb1 : C_B * ((h : ℝ) + 1) ^ (4 * s + 8) ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := by
        calc C_B * ((h : ℝ) + 1) ^ (4 * s + 8) = C_B * ((h : ℝ) + 1) ^ (4 * s + 8) * 1 := by ring
          _ ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := by gcongr
      have hb2 : 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 ≤
          16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := by
        gcongr
      refine (norm_sub_le _ _).trans ((add_le_add (h1.trans hb1) (h2.trans hb2)).trans ?_)
      dsimp only [B_b]; rw [hCbad_def]
      have hnn : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := by positivity
      have hcoef : C_B + 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 ≤
          C_B + 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 + 16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12 + 1 := by
        have hnn2 : 0 ≤ 16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12 + 1 := by positivity
        linarith only [hnn2]
      calc C_B * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) +
            16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)
          = (C_B + 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12) *
            (((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) :=
            (show ∀ a b x y : ℝ, a * x * y + b * x * y = (a + b) * (x * y) by intros; ring)
              C_B (16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12) (((h : ℝ) + 1) ^ (4 * s + 8 + P_h)) (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12))
        _ ≤ (C_B + 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 + 16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12 + 1) *
            (((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = _ := by simp only [mul_assoc]
    have hsplitA := norm_integral_le_good_bad_u (hsFour_int.sub hsDet_int) G (by positivity) hgoodA hbadA
    have hBg_le : B_g ≤ (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) :=
      hsmall_big_of C_pieceA hCpieceA_nn (by linarith)
    have hBb_le : B_b * (μ Gᶜ).toReal ≤ (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have hc : C_bad_tot / (4 * C_bad_tot + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hbad_den_pos (by norm_num)]; linarith
      have hD_pow : (D i : ℝ) ^ (-(2 : ℝ)) = (D i : ℝ) ^ (-(1 : ℝ)) * (D i : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hDpos]; congr 1; norm_num
      have hD_le10 : (D i : ℝ) ^ (-(1 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      calc B_b * (μ Gᶜ).toReal
          ≤ (C_bad_tot * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) *
              ((1 / (4 * C_bad_tot + 4)) * (D i : ℝ) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hμGc_le (by dsimp only [B_b]; positivity)
        _ = (C_bad_tot / (4 * C_bad_tot + 4)) *
              (((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 : ℝ))) *
              (D i : ℝ) ^ (-(1 : ℝ)) := by rw [hD_pow]; ring
        _ ≤ (1 / 4 : ℝ) * 1 * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by gcongr
        _ = (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by ring
    exact hsplitA.trans (by linarith only [hBg_le, hBb_le])
  -- STEP B: `‖(∫ w, sampleDet w ∂μ) - modelFourCycleFlat ... sdPM ξ‖ ≤ (1 / 2) * D_i^{-1/10}`!
  have hStepB : ‖(∫ w, sampleDet w ∂μ) - modelFourCycleFlat hl (s := s) (h := h) hJ pPM m ξ‖ ≤
      (1 / 2 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
    let ν := physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i)
    haveI : IsProbabilityMeasure ν := physicalInterchangeMeasure_isProbability lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i)
    haveI : IsProbabilityMeasure (law lam (2 ^ L.N i)) :=
      WallInverse.probability hl (by calc 2 = 2 ^ 1 := by norm_num
                                         _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hN1)
    haveI : IsProbabilityMeasure (coarseHaarMeasure (2 ^ L.N i) J₀) := coarseHaarMeasure_isProbability (2 ^ L.N i) J₀
    let Gperm : Set (Equiv.Perm (Fin (2 ^ L.N i))) := {perm | occAdmitted hJ₀ hJ (factoryOccTol L.N i) nBar perm}
    have hν_bad : (ν Gpermᶜ).toReal ≤ (μ Gᶜ).toReal := by
      have hsub_set : (Set.univ : Set (Fin (2 ^ L.N i) → ℝ)) ×ˢ
          ((Set.univ : Set (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ L.N i / J₀)) ℂ)) ×ˢ Gpermᶜ) ⊆ Gᶜ := by
        rintro ⟨x, U₀, perm⟩ ⟨_, _, hno⟩ hG; exact hno hG.1.2.1
      have hmeq : μ ((Set.univ : Set (Fin (2 ^ L.N i) → ℝ)) ×ˢ
          ((Set.univ : Set (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ L.N i / J₀)) ℂ)) ×ˢ Gpermᶜ)) = ν Gpermᶜ := by
        change ((law lam (2 ^ L.N i)).prod ((coarseHaarMeasure (2 ^ L.N i) J₀).prod ν)) _ = _
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
      exact ENNReal.toReal_mono (measure_ne_top μ Gᶜ) (hmeq ▸ measure_mono hsub_set)
    -- Bound `‖(∫ w, wordTrace ... (qWord q) ∂μ) - qFlat q‖` uniformly for every `q : Iterm`!
    have hq_diff : ∀ q : Iterm,
        ‖(∫ w, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1 ∂μ) - qFlat q‖ ≤
        (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) +
        ((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal := fun q => by
      rw [integral_effFactoryMeasure_wordTrace_eq hl L hN1 (qWord q)]
      rcases q with ⟨b₁, b₂, b₃, b₄, u₀, u₁, u₂, u₃, a₄, a₃, a₂, a₁⟩
      let xs := fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
      let k := fourEdgeLen b₁ b₂ b₃ b₄
      have hk12 : k + 1 ≤ 12 := by
        dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
      let gPerm : Equiv.Perm (Fin (2 ^ L.N i)) → ℂ := fun perm =>
        (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀ ∂coarseHaarMeasure (2 ^ L.N i) J₀) -
        geodesicWordMeanFlatProb pPM m xs
      have hsub_int : (∫ perm, (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀
            ∂coarseHaarMeasure (2 ^ L.N i) J₀) ∂ν) - geodesicWordMeanFlatProb pPM m xs = ∫ perm, gPerm perm ∂ν := by
        have hint1 : Integrable (fun perm => ∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀
            (List.ofFn fun r => WordFactor.joint (xs r)) U₀ ∂coarseHaarMeasure (2 ^ L.N i) J₀) ν :=
          Integrable.of_finite
        rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul]
      change ‖(∫ perm, (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀
            ∂coarseHaarMeasure (2 ^ L.N i) J₀) ∂ν) - geodesicWordMeanFlatProb pPM m xs‖ ≤ _
      rw [hsub_int]
      have hflat_bd : ‖geodesicWordMeanFlatProb pPM m xs‖ ≤ K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
        unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
        simp only [↓reduceIte]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ T : RootedCactus (k + 1),
            ‖cumulantProdFlat J₀ m T (fun r => (xs r).1) *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤
            (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) := fun T => by
          rw [norm_mul]
          have hcf : ‖cumulantProdFlat J₀ m T (fun r => (xs r).1)‖ ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) := by
            rw [cumulantProdFlat_eq_listProdFlat]; unfold cumulantListProdFlat
            have hM1' : 1 ≤ M₀ * (J₀ : ℝ) ^ 11 := le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1))
            have hL : ∀ L : List (List (Fin (k + 1))), (∀ B ∈ L, B.length ≤ k + 1) →
                ‖(L.map fun B => if B.length = 2 then (1 : ℂ) else
                  normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)).prod‖ ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ L.length := by
              intro L; induction L with
              | nil => intro _; simp
              | cons B tl ih =>
                intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul]
                rw [pow_succ, mul_comm ((M₀ * (J₀ : ℝ) ^ 11) ^ tl.length)]
                have hB : ‖if B.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)‖ ≤
                    M₀ * (J₀ : ℝ) ^ 11 := by
                  split_ifs
                  · simpa using hM1'
                  · exact hM₀_bd hJ₀ m hdisc1 B.length (le_trans (hlen B List.mem_cons_self) hk12) _
                exact mul_le_mul hB (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) (by positivity)
            exact (hL _ (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hM1' (cactusBlocks_length_le_n T))
          have hkw : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
            have hL : ∀ L : List (Finset (Fin (k + 1))), ‖(L.map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
              intro L; induction L with
              | nil => simp
              | cons B tl ih =>
                simp only [List.map_cons, List.prod_cons, norm_mul]
                have hB : ‖krewerasBlockWeight pPM xs B‖ ≤ 1 := by
                  by_cases hne : B.Nonempty
                  · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq pPM xs i₀ hi₀]
                    split_ifs
                    · rw [Complex.norm_real, Real.norm_of_nonneg (hpPM_nn _)]; exact hpPM_le1 _
                    · simp
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
                exact (mul_le_mul hB ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact hL _
          exact (mul_le_mul hcf hkw (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        refine (Finset.sum_le_sum fun T _ => hterm T).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hM1' : 1 ≤ M₀ * (J₀ : ℝ) ^ 11 := le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1))
        have hck : (Fintype.card (RootedCactus (k + 1)) : ℝ) ≤ K_cac := by
          rw [hKcac_def]
          have hs := Finset.single_le_sum (f := fun j : Fin 13 => (Fintype.card (RootedCactus (j.val + 1)) : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨k, by omega⟩ : Fin 13))
          linarith
        have hJ132 : ((J₀ : ℝ) ^ 11) ^ 12 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
          calc ((J₀ : ℝ) ^ 11) ^ 12 ≤ (((J₀ : ℝ) * (J : ℝ)) ^ 11) ^ 12 := by gcongr
            _ = ((J₀ : ℝ) * (J : ℝ)) ^ 132 := by rw [← pow_mul]
            _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc (Fintype.card (RootedCactus (k + 1)) : ℝ) * (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1)
            ≤ K_cac * (M₀ * (J₀ : ℝ) ^ 11) ^ 12 := mul_le_mul hck (pow_le_pow_right₀ hM1' hk12) (by positivity) (by positivity)
          _ = K_cac * M₀ ^ 12 * ((J₀ : ℝ) ^ 11) ^ 12 := by rw [mul_pow, ← mul_assoc]
          _ ≤ K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by gcongr
      have hg_good : ∀ perm ∈ Gperm, ‖gPerm perm‖ ≤
          (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun perm hocc => by
        let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf (jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ perm) u)
        have hhaar_mean := wordTrace_mean_sub_geodesic_le published hDnat hJ₀ hJ hn0_pos hJ₀D hJD perm
          hMbar_pos hQ0_norm (List.ofFn fun r => WordFactor.joint (xs r))
        have hlen_w : (List.ofFn fun r => WordFactor.joint (xs r)).length = k + 1 := List.length_ofFn
        rw [hlen_w] at hhaar_mean
        have hdim : ∑ u : Fin J₀ × Fin J, nCell u = (D i : ℝ) := by
          dsimp only [D, nCell, Joint.size]
          have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf (jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ perm) u) = 2 ^ L.N i := by
            simpa using (Fintype.card_sigma (α := FibreOf (jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ perm))).symm.trans
              (Fintype.card_congr (rankEquiv (jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ perm)))
          exact_mod_cast hcard
        have hcell_nn : ∀ u, 0 ≤ nCell u / (D i : ℝ) := fun u => div_nonneg (Nat.cast_nonneg _) hDpos.le
        have hcell_le1 : ∀ u, nCell u / (D i : ℝ) ≤ 1 := fun u =>
          (div_le_one hDpos).mpr ((Finset.single_le_sum (f := nCell) (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ u)).trans_eq hdim)
        have hcell_diff : ∀ u, |nCell u / (D i : ℝ) - pPM u| ≤ 2 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun u => by
          have h1 : |nCell u / (D i : ℝ) - nBar u / (D i : ℝ)| ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            have ho := hocc.2 u
            rw [← sub_div, abs_div, abs_of_pos hDpos]
            have hocc_eq : |nCell u - nBar u| ≤ factoryOccTol L.N i * (D i : ℝ) :=
              ho.trans (mul_le_mul_of_nonneg_left ((div_le_one hDpos).mp (hnBar_le1 u)) (by unfold factoryOccTol; positivity))
            calc _ ≤ (factoryOccTol L.N i * (D i : ℝ)) / (D i : ℝ) := div_le_div_of_nonneg_right hocc_eq hDpos.le
              _ = factoryOccTol L.N i := mul_div_cancel_right₀ _ hDpos.ne'
              _ = (D i : ℝ) ^ (-(1 / 8 : ℝ)) := rfl
          have h2 : |nBar u / (D i : ℝ) - pPM u| ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
            (hδPM_pt u).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
          exact (abs_sub_le _ (nBar u / (D i : ℝ)) _).trans (by linarith)
        have hM1' : 1 ≤ M₀ * (J₀ : ℝ) ^ 11 := le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1))
        have hk1 : 1 ≤ k := by dsimp only [k, fourEdgeLen]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
        have hgeo_diff := geodesicWordMean_sub_flatProb_le hk1 hDnat hJ₀ hD_eq
          (ε_p := 2 * (D i : ℝ) ^ (-(1 / 8 : ℝ))) (δ₂ := (D i : ℝ) ^ (-(1 / 8 : ℝ))) (M_cum := M₀ * (J₀ : ℝ) ^ 11)
          (by positivity) (by positivity) hM1' hcell_nn hcell_le1 (fun u => (hpPM_pos u).le) hpPM_le1
          hcell_diff hm_cyc hm2_diff (fun r hr α => hM₀_bd hJ₀ m hdisc1 r (by omega) α) xs
        have h1_bd : wordErrBound J₀ Mbar (k + 1) / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
            CwA * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hcast : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
            have h1 : (D i : ℝ) = (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq
            have hJ₀_ne : (J₀ : ℝ) ≠ 0 := by positivity
            field_simp [hJ₀_ne]; linarith
          rw [hcast, div_pow, div_div_eq_mul_div, mul_comm (wordErrBound J₀ Mbar (k + 1)), div_eq_mul_inv]
          have hw := hCwA (k + 1) hk12 J₀ hJ₀
          have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_natCast (D i : ℝ) 2, ← Real.rpow_neg hDpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          have hKp : (J₀ : ℝ) ^ (PwA + 2) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ₀_leK _).trans (pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega))
          calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar (k + 1)) * ((D i : ℝ) ^ 2)⁻¹
              ≤ ((J₀ : ℝ) ^ 2 * (CwA * (J₀ : ℝ) ^ PwA)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
            _ = CwA * (J₀ : ℝ) ^ (PwA + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [pow_add]; ring
            _ ≤ CwA * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by gcongr
        have h2_bd : (Fintype.card (RootedCactus (k + 1)) : ℝ) * (((k : ℝ) + 1) * (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) *
              (2 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) + (D i : ℝ) ^ (-(1 / 8 : ℝ)))) ≤
            K_cac * 12 * M₀ ^ 12 * 3 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hck : (Fintype.card (RootedCactus (k + 1)) : ℝ) ≤ K_cac := by
            rw [hKcac_def]
            have hs := Finset.single_le_sum (f := fun j : Fin 13 => (Fintype.card (RootedCactus (j.val + 1)) : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨k, by omega⟩ : Fin 13))
            linarith
          have hk_r : (k : ℝ) + 1 ≤ 12 := by exact_mod_cast hk12
          have hJ132 : ((J₀ : ℝ) ^ 11) ^ 12 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
            calc ((J₀ : ℝ) ^ 11) ^ 12 ≤ (((J₀ : ℝ) * (J : ℝ)) ^ 11) ^ 12 := by gcongr
              _ = ((J₀ : ℝ) * (J : ℝ)) ^ 132 := by rw [← pow_mul]
              _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
          have hMp : (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) ≤ M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
            calc (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ 12 := pow_le_pow_right₀ hM1' hk12
              _ = M₀ ^ 12 * ((J₀ : ℝ) ^ 11) ^ 12 := by rw [mul_pow]
              _ ≤ M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by gcongr
          calc _ = (Fintype.card (RootedCactus (k + 1)) : ℝ) * ((k : ℝ) + 1) * (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) * 3 *
                  (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                (show ∀ a b c d : ℝ, a * (b * c * (2 * d + d)) = a * b * c * 3 * d by intros; ring)
                  (Fintype.card (RootedCactus (k + 1)) : ℝ) ((k : ℝ) + 1) ((M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1)) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
            _ ≤ K_cac * 12 * (M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * 3 * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by gcongr
            _ = K_cac * 12 * M₀ ^ 12 * 3 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                (show ∀ a b c d : ℝ, a * 12 * (b * c) * 3 * d = a * 12 * b * 3 * c * d by intros; ring)
                  K_cac (M₀ ^ 12) (((J₀ : ℝ) * (J : ℝ)) ^ P_K) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀ ∂coarseHaarMeasure (2 ^ L.N i) J₀)
          (geodesicWordMean (2 ^ L.N i / J₀) nCell m (List.ofFn fun r => WordFactor.joint (xs r)))
          (geodesicWordMeanFlatProb pPM m xs)
        have hnn : 0 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
        dsimp only [gPerm]; linarith only [htri, hhaar_mean, hgeo_diff, h1_bd, h2_bd, hnn]
      have hg_bad : ∀ perm, ‖gPerm perm‖ ≤ (Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := fun perm => by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hflat_bd)
        have hbd_wt : ∀ U₀, ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀‖ ≤ (Mbar + 1) ^ 12 := fun U₀ =>
          (wordTrace_norm_le hDnat hJ₀ hJ hJ₀D perm (M := Mbar + 1) (by positivity) (by linarith only [hQ0_norm]) _ U₀).trans
            (by rw [List.length_ofFn]; exact pow_le_pow_right₀ (by linarith only [hMbar_pos]) hk12)
        have hintU : Integrable (fun U₀ => wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀)
            (coarseHaarMeasure (2 ^ L.N i) J₀) :=
          Integrable.of_bound (wordTrace_continuous hJ₀ hJ hJ₀D perm Q₀ _).measurable.aestronglyMeasurable
            ((Mbar + 1) ^ 12) (ae_of_all _ hbd_wt)
        calc ‖∫ U₀, wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀ ∂coarseHaarMeasure (2 ^ L.N i) J₀‖
            ≤ ∫ U₀, ‖wordTrace hJ₀ hJ hJ₀D perm Q₀ (List.ofFn fun r => WordFactor.joint (xs r)) U₀‖ ∂coarseHaarMeasure (2 ^ L.N i) J₀ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _U₀, (Mbar + 1) ^ 12 ∂coarseHaarMeasure (2 ^ L.N i) J₀ :=
              integral_mono hintU.norm (integrable_const _) hbd_wt
          _ = (Mbar + 1) ^ 12 := by rw [integral_const, probReal_univ, one_smul]
      have hsp := norm_integral_le_good_bad_u (μ := ν) (f := gPerm) Integrable.of_finite Gperm
        (by positivity) hg_good hg_bad
      exact hsp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hν_bad (by positivity)))
    -- Pull `projCLM` and `∑ q, cDet idx q * ·` outside `∫ w, sampleDet w ∂μ`!
    have hint_sDet_eq : (∫ w, sampleDet w ∂μ) =
        projCLM (fun idx => ∑ q : Iterm, cDet idx q * ∫ w, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1 ∂μ) := by
      have hfn : sampleDet = fun w => projCLM (fun idx => ∑ q : Iterm, cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) :=
        funext hsampleDet_eq
      rw [hfn]
      have hint_pi : Integrable (fun w => fun idx => ∑ q : Iterm, cDet idx q * wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1) μ :=
        integrable_pi_iff.mpr fun idx => integrable_finset_sum Finset.univ fun q _ => (hwt_int q).const_mul (cDet idx q)
      rw [projCLM.integral_comp_comm hint_pi]
      congr 1; funext idx
      rw [eval_integral (integrable_pi_iff.mp hint_pi), integral_finset_sum Finset.univ fun q _ => (hwt_int q).const_mul (cDet idx q)]
      refine Finset.sum_congr rfl fun q _ => integral_const_mul (cDet idx q) _
    rw [hint_sDet_eq, hmodFlat_eq, ← map_sub]
    have hdiff_coord : ∀ idx : HeadIdx4 h,
        ‖((fun idx => ∑ q : Iterm, cDet idx q * ∫ w, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1 ∂μ) -
          (fun idx => ∑ q : Iterm, cDet idx q * qFlat q)) idx‖ ≤
        C_stepB_wt * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) +
        C_bad_tot * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal := fun idx => by
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ q : Iterm, ‖cDet idx q * ((∫ w, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ (qWord q) w.2.1 ∂μ) - qFlat q)‖
          ≤ ∑ _q : Iterm, (C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
              ((CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) +
               ((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal) :=
            Finset.sum_le_sum fun q _ => by
              rw [norm_mul]; exact mul_le_mul (hcDet_bd idx q) (hq_diff q) (norm_nonneg _) (by positivity)
        _ = (Fintype.card Iterm : ℝ) * ((C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
              ((CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) +
               ((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * ((C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
              ((CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)) +
               ((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal)) :=
            mul_le_mul_of_nonneg_right hcard_Iterm (by positivity)
        _ ≤ _ := by
            have hK1 : (1 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := one_le_pow₀ hK_ge1
            have hKp : ((J₀ : ℝ) * (J : ℝ)) ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K = ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) := by
              rw [pow_add]; ring
            have ht1 : 16 * C_dr * B_wt_det ^ 4 * (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) ≤ C_stepB_wt := by
              rw [hCstepB_def]; linarith only
            have ht2 : 16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 + 16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12 ≤ C_bad_tot := by
              rw [hCbad_def]; linarith only [hCB_pos]
            have hba : (Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K ≤
                ((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
              have hle : (Mbar + 1) ^ 12 ≤ (Mbar + 1) ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
                le_mul_of_one_le_right (by positivity) hK1
              linarith only [hle]
            have h1 : (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * ((C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
                ((CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) ≤
                C_stepB_wt * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
              calc _ = (16 * C_dr * B_wt_det ^ 4 * (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1)) * ((h : ℝ) + 1) ^ 40 *
                      (((J₀ : ℝ) * (J : ℝ)) ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                    (show ∀ a b1 b2 c d e f : ℝ,
                      (16 * a) * ((b1 * b2 * c) * (d * e * f)) = (16 * b1 * b2 * d) * c * (a * e) * f by intros; ring)
                      (((J₀ : ℝ) * (J : ℝ)) ^ 12) C_dr (B_wt_det ^ 4) (((h : ℝ) + 1) ^ 40)
                      (CwA + K_cac * 12 * M₀ ^ 12 * 3 + 1) (((J₀ : ℝ) * (J : ℝ)) ^ P_K) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
                _ ≤ C_stepB_wt * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
                    rw [hKp]; gcongr
            have h2 : (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * ((C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
                (((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal)) ≤
                C_bad_tot * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal := by
              calc _ ≤ (16 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * ((C_dr * B_wt_det ^ 4 * ((h : ℝ) + 1) ^ 40) *
                      ((((Mbar + 1) ^ 12 + K_cac * M₀ ^ 12) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal)) := by gcongr
                _ = (16 * C_dr * B_wt_det ^ 4 * (Mbar + 1) ^ 12 + 16 * C_dr * B_wt_det ^ 4 * K_cac * M₀ ^ 12) *
                      ((h : ℝ) + 1) ^ 40 * (((J₀ : ℝ) * (J : ℝ)) ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K) * (μ Gᶜ).toReal :=
                    (show ∀ a b1 b2 c d1 d2 d3 e f : ℝ,
                      (16 * a) * ((b1 * b2 * c) * (((d1 + d2 * d3) * e) * f)) =
                      (16 * b1 * b2 * d1 + 16 * b1 * b2 * d2 * d3) * c * (a * e) * f by intros; ring)
                      (((J₀ : ℝ) * (J : ℝ)) ^ 12) C_dr (B_wt_det ^ 4) (((h : ℝ) + 1) ^ 40)
                      ((Mbar + 1) ^ 12) K_cac (M₀ ^ 12) (((J₀ : ℝ) * (J : ℝ)) ^ P_K) ((μ Gᶜ).toReal)
                _ ≤ C_bad_tot * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal := by
                    rw [hKp]; gcongr
            rw [mul_add, mul_add]
            exact add_le_add h1 h2
    refine (hproj_norm _ (by positivity) hdiff_coord).trans ?_
    have hp_h : ((h : ℝ) + 1) ^ (4 * s + 2) * ((h : ℝ) + 1) ^ 40 ≤ ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
    have ht1 : ((h : ℝ) + 1) ^ (4 * s + 2) *
          (C_stepB_wt * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) ≤
        (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hp_h hCstepB_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
      calc _ = C_stepB_wt * (((h : ℝ) + 1) ^ (4 * s + 2) * ((h : ℝ) + 1) ^ 40) *
              (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
            (show ∀ h1 c h2 k d : ℝ, h1 * (c * h2 * k * d) = c * (h1 * h2) * (k * d) by intros; ring)
              (((h : ℝ) + 1) ^ (4 * s + 2)) C_stepB_wt (((h : ℝ) + 1) ^ 40)
              (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
        _ ≤ C_stepB_wt * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) *
              (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := h2
        _ = C_stepB_wt * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) *
              (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
            (show ∀ c hh k d : ℝ, c * hh * (k * d) = c * hh * k * d by intros; ring)
              C_stepB_wt (((h : ℝ) + 1) ^ (4 * s + 8 + P_h))
              (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) ((D i : ℝ) ^ (-(1 / 8 : ℝ)))
        _ ≤ (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := hsmall_big_of C_stepB_wt hCstepB_nn (by linarith)
    have ht2 : ((h : ℝ) + 1) ^ (4 * s + 2) *
          (C_bad_tot * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal) ≤
        (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have hc : C_bad_tot / (4 * C_bad_tot + 4) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hbad_den_pos (by norm_num)]; linarith
      have hD_pow : (D i : ℝ) ^ (-(2 : ℝ)) = (D i : ℝ) ^ (-(1 : ℝ)) * (D i : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hDpos]; congr 1; norm_num
      have hD_le10 : (D i : ℝ) ^ (-(1 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      calc _ = C_bad_tot * (((h : ℝ) + 1) ^ (4 * s + 2) * ((h : ℝ) + 1) ^ 40) *
              ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal :=
            (show ∀ h1 c h2 k m : ℝ, h1 * (c * h2 * k * m) = c * (h1 * h2) * k * m by intros; ring)
              (((h : ℝ) + 1) ^ (4 * s + 2)) C_bad_tot (((h : ℝ) + 1) ^ 40)
              (((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12)) ((μ Gᶜ).toReal)
        _ ≤ C_bad_tot * ((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) *
              ((1 / (4 * C_bad_tot + 4)) * (D i : ℝ) ^ (-(2 : ℝ))) := by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_h hCbad_nn) (by positivity : (0 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12))
              exact mul_le_mul h1 hμGc_le ENNReal.toReal_nonneg (by positivity)
        _ = (C_bad_tot / (4 * C_bad_tot + 4)) *
              (((h : ℝ) + 1) ^ (4 * s + 8 + P_h) * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 : ℝ))) *
              (D i : ℝ) ^ (-(1 : ℝ)) := by rw [hD_pow]; ring
        _ ≤ (1 / 4 : ℝ) * 1 * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by gcongr
        _ = (1 / 4 : ℝ) * (D i : ℝ) ^ (-(1 / 10 : ℝ)) := by ring
    linarith only [ht1, ht2, mul_add (((h : ℝ) + 1) ^ (4 * s + 2))
      (C_stepB_wt * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
      (C_bad_tot * ((h : ℝ) + 1) ^ 40 * ((J₀ : ℝ) * (J : ℝ)) ^ (P_K + 12) * (μ Gᶜ).toReal)]
  linarith only [hStepA, hStepB]

end FastValueTransfer

/-! ### Section 4: Uniform Cell Hessian Endpoint (`physMeanMap_uniform_hessian`) -/

section UniformCellHessian

/-- **M4B.3b File 3 Master Endpoint — Uniform Cell Hessian on a Fixed Ball (`physMeanMap_uniform_hessian`):**
for `s ≥ 3`, there exist fixed constants `r_cell, C_cell > 0` depending ONLY on `(lam, c, s)`
(independent of `D`, `h`, `J₀`, `J`, `θ`, the laboratory `L`, and the sublogarithmic head schedule `hSeq`)
such that eventually in `i`, for every `ξ : HsHead s (hSeq i)` with `‖ξ‖ ≤ r_cell`:
`‖physMeanMapDeriv2 ... i ξ‖ ≤ C_cell` (and `physMeanMapDeriv2 ... i ξ = fderiv ℝ (fderiv ℝ (physMeanMap ... i)) ξ`)! -/
theorem physMeanMap_uniform_hessian {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {s : ℕ} (hs : 3 ≤ s)
    (published : MeckesMeckesCor17) :
    let A_star := effAStar hl (by omega : 2 ≤ s)
    let G_star := effGStar hl (by omega : 2 ≤ s)
    ∃ r_cell C_cell : ℝ, 0 < r_cell ∧ 0 < C_cell ∧
      r_cell ≤ chartFixedRadius A_star G_star / 2 ∧
      ∀ (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ),
        Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ᶠ i in atTop,
          ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_cell →
            ‖physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ C_cell := by
  intro A_star G_star
  have hs2 : 2 ≤ s := by omega
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs2).le
  have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs2).le
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨r_flat, C_flat, hr_flat, hC_flat, hflat_hess⟩ := modelFourCycleFlatPM_uniform_hessian (c := c) hl hc hs
  obtain ⟨C_lip, hClip_pos, hClip⟩ := physMeanMapDeriv2_lipschitz hl hs2 hA_nn hG_nn
  obtain ⟨M₀, hM₀_ge1, hM₀_bd⟩ := normCumulantArray_le_deg12_of_disc hl
  let r₀ := min (chartFixedRadius A_star G_star) 1
  have hr₀_pos : 0 < r₀ := lt_min (chartFixedRadius_pos A_star G_star) one_pos
  let r_cell := min (min r_flat (r₀ / 2)) (chartFixedRadius A_star G_star / 2)
  have hr_cell_pos : 0 < r_cell := lt_min (lt_min hr_flat (half_pos hr₀_pos)) (half_pos (chartFixedRadius_pos A_star G_star))
  have hr_cell_le_flat : r_cell ≤ r_flat := (min_le_left _ _).trans (min_le_left _ _)
  have hr_cell_le_half_r0 : r_cell ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_cell_le_half_R : r_cell ≤ chartFixedRadius A_star G_star / 2 := min_le_right _ _
  let C_cell : ℝ := 2 * (C_flat + 1)
  refine ⟨r_cell, C_cell, hr_cell_pos, by dsimp only [C_cell]; positivity, hr_cell_le_half_R, fun L hSeq hsub => ?_⟩
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  -- Universal cactus cardinality ceiling for `k ≤ 12`
  let K_cac : ℝ := ∑ k : Fin 13, (Fintype.card (RootedCactus (k.val + 1)) : ℝ) + 1
  have hKcac_ge1 : 1 ≤ K_cac := by
    dsimp only [K_cac]
    linarith [Finset.sum_nonneg fun (k : Fin 13) (_ : k ∈ Finset.univ) => Nat.cast_nonneg (α := ℝ) (Fintype.card (RootedCactus (k.val + 1)))]
  -- Universal `modelFourCycleFlat_deriv2_lipschitz_line` constant for `(M_A = A_star + 1, M_G = 2*(G_star + 1))`
  let M_A : ℝ := A_star + 1
  let M_G : ℝ := 2 * (G_star + 1)
  obtain ⟨C_mod_base, hCmod_base_nn, hmod_line⟩ :=
    modelFourCycleFlat_deriv2_lipschitz_line hl (M_A := M_A) (M_G := M_G) (by positivity) (by positivity)
  let C_mod0 : ℝ := C_mod_base * (K_cac * M₀ ^ 12)
  have hCmod0_nn : 0 ≤ C_mod0 := by dsimp only [C_mod0]; positivity
  -- Limits at step `t_i = D_i ^ (-1/30)`:
  -- `4 * D^{-1/10} / t^2 = 4 * D^{-1/30} → 0`
  -- `2 * (C_lip + C_mod0) * (h+1)^{4s+42} * K^{144} * D^{-1/30} → 0`
  have hlim_step : Tendsto (fun i => (D i : ℝ) ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 30 by norm_num)).comp hDr_top
  have hlim_lip : Tendsto (fun i =>
      ((hSeq i : ℝ) + 1) ^ (4 * s + 42) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 144 *
      (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) :=
    sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 42) 144 0 (show (0 : ℝ) < 1 / 30 by norm_num)
  filter_upwards [eff_eq_selected_eventually hl hc L, prefixReady_eventually hl hc L,
    hflat_hess L hSeq hsub, physMeanMap_sub_modelFourCycleFlat_fast hl hc hs2 published L hSeq hsub,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (16 : ℝ)),
    hlim_step.eventually (Iic_mem_nhds
      (show (0 : ℝ) < min (r₀ / 4) (min (chartFixedRadius A_star G_star / 4) (1 / 8)) from
        lt_min (div_pos hr₀_pos (by norm_num))
          (lt_min (div_pos (chartFixedRadius_pos A_star G_star) (by norm_num)) (by norm_num)))),
    hlim_lip.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (4 * (C_lip + C_mod0 + 1)) by positivity))]
    with i heff hpr hflat_i hfast_i hε1 hD16 ht_small hlip_small
  rcases hfast_i with ⟨hsymC_lo, hflatA_bd, hflatG_bd, hval_diff⟩
  intro ξ hξ_le
  have hDpos : (0 : ℝ) < (D i : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D i : ℝ) := by linarith
  have hN1 : 1 ≤ L.N i := by
    by_contra h0; push_neg at h0
    have hN0 : L.N i = 0 := by omega
    have hD1' : (D i : ℝ) = 1 := by dsimp only [D]; rw [hN0]; norm_num
    linarith
  let h := hSeq i
  let J₀ := effJ0 hl c L i
  let J := effJ hl c L i
  let hJ₀ := effJ0_pos hl c L i
  let hJ := effJ_pos hl c L i
  let hJ₀D := effJ0_dvd hl c L i
  let pPM := wtPM_pos hl hJ₀ hJ (effTau hl c L i) (effB hl c L i)
  let m := coarseMoment hJ₀D (effQ0 hl c L i)
  let sdPM := flatSymData hl (s := s) (h := h) hJ pPM m
  let natVec : HsHead s h := (HsHead.toSubEquiv s h).symm (nativeFourCycleTarget hl h 0)
  let Φ : HsHead s h → HsHead s h := physMeanMap (c := c) hl L s hSeq A_star G_star i
  let Ψ : HsHead s h → HsHead s h := fun x => modelFourCycleFlat hl (s := s) (h := h) hJ pPM m x - natVec
  have hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := by
    have : 1 ≤ J₀ * J := Nat.mul_pos hJ₀ hJ; exact_mod_cast this
  have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hJ₀_leK : (J₀ : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hJ)
  have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  -- Check `Φ` is `ContDiffAt ℝ 2` at `ξ` (so `physMeanMapDeriv2 ... ξ = fderiv ℝ (fderiv ℝ Φ) ξ` and is symmetric!)
  have hξ_ball : ξ ∈ Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hr_cell_le_half_R, chartFixedRadius_pos A_star G_star]
  have hΦ_cd2 : ContDiffAt ℝ 2 Φ ξ := by
    have hball_nhds : Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star) ∈ 𝓝 ξ :=
      Metric.isOpen_ball.mem_nhds hξ_ball
    have hd1 : ∀ᶠ x in 𝓝 ξ, HasFDerivAt Φ (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i x) x :=
      Filter.mem_of_superset hball_nhds fun x hx => hasFDerivAt_physMeanMap hl L hs2 hSeq hA_nn hG_nn hN1 hx
    have hd2 : ∀ᶠ x in 𝓝 ξ, HasFDerivAt (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i)
        (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i x) x :=
      Filter.mem_of_superset hball_nhds fun x hx => hasFDerivAt_physMeanMap_deriv hl L hs2 hSeq hA_nn hG_nn hN1 hx
    have hcont2_on : ContinuousOn (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i)
        (Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star)) := fun y hy => by
      have hy_nhds : Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star) ∈ 𝓝 y :=
        Metric.isOpen_ball.mem_nhds hy
      have hlip_nhds : ∀ᶠ x in 𝓝 y,
          ‖physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i x -
            physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i y‖ ≤
          (C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖x - y‖ := by
        refine Filter.mem_of_superset hy_nhds fun x hx => ?_
        have hx_le : ‖x‖ ≤ chartFixedRadius A_star G_star := by
          have := Metric.mem_ball.mp hx; rw [dist_zero_right] at this; exact this.le
        have hy_leR : ‖y‖ ≤ chartFixedRadius A_star G_star := by
          have := Metric.mem_ball.mp hy; rw [dist_zero_right] at this; exact this.le
        exact hClip L hSeq hN1 hx_le hy_leR
      have hca : ContinuousAt (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i) y := by
        rw [Metric.continuousAt_iff (β := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))]
        intro ε hε
        let K_l := C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 + 1
        have hKl : 0 < K_l := by dsimp only [K_l]; positivity
        obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.eventually_nhds_iff.mp hlip_nhds
        refine ⟨min δ₁ (ε / K_l), lt_min hδ₁ (div_pos hε hKl), fun x hx => ?_⟩
        have h1 := hsub₁ (lt_of_lt_of_le hx (min_le_left _ _))
        have h2 : dist x y < ε / K_l := lt_of_lt_of_le hx (min_le_right _ _)
        rw [dist_eq_norm (E := HsHead s h)] at h2
        rw [dist_eq_norm (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))]
        calc _ ≤ (C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖x - y‖ := h1
          _ ≤ K_l * ‖x - y‖ := by dsimp only [K_l]; nlinarith [norm_nonneg (x - y)]
          _ < K_l * (ε / K_l) := mul_lt_mul_of_pos_left h2 hKl
          _ = ε := mul_div_cancel₀ ε hKl.ne'
      exact hca.continuousWithinAt
    have hcd0_d2 : ContDiffAt ℝ 0 (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i) ξ :=
      contDiffAt_zero.mpr ⟨Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star), hball_nhds, hcont2_on⟩
    have hcd1_d1 : ContDiffAt ℝ 1 (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i) ξ := by
      have h01 : ContDiffAt ℝ (0 + 1) (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i) ξ :=
        contDiffAt_succ_iff_hasFDerivAt.mpr ⟨physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i,
          ⟨Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star), hball_nhds,
            fun x hx => hasFDerivAt_physMeanMap_deriv hl L hs2 hSeq hA_nn hG_nn hN1 hx⟩, hcd0_d2⟩
      simpa using h01
    have hcd2_succ : ContDiffAt ℝ (1 + 1) Φ ξ :=
      contDiffAt_succ_iff_hasFDerivAt.mpr ⟨physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i,
        ⟨Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star), hball_nhds,
          fun x hx => hasFDerivAt_physMeanMap hl L hs2 hSeq hA_nn hG_nn hN1 hx⟩, hcd1_d1⟩
    simpa using hcd2_succ
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ Φ) ξ = physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ := by
    have hball_nhds : Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star) ∈ 𝓝 ξ :=
      Metric.isOpen_ball.mem_nhds hξ_ball
    have heq_f' : fderiv ℝ Φ =ᶠ[𝓝 ξ] physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i :=
      Filter.mem_of_superset hball_nhds fun x hx => (hasFDerivAt_physMeanMap hl L hs2 hSeq hA_nn hG_nn hN1 hx).fderiv
    have hd := (hasFDerivAt_physMeanMap_deriv hl L hs2 hSeq hA_nn hG_nn hN1 hξ_ball).congr_of_eventuallyEq heq_f'
    exact hd.fderiv
  rw [← hfderiv2_eq]
  -- Apply `norm_fderiv2_le_of_diag_jet2` with `M = (C_flat + 1) / 2`!
  -- First get `geodesicWordMeanFlatProbPred` uniform bound `M_geo = K_cac * M₀ ^ 12 * J₀ ^ 132`!
  have hdisc1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1 := by
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂)
        (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        coarseArrayDiscrepancy J₀₂ (coarseMoment hd2 (selectedQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₂) ≤
          selectedEpsilonTotal hl L i →
        coarseArrayDiscrepancy J₀₁ (coarseMoment hd1 (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₁) ≤
          selectedEpsilonTotal hl L i := by
      intro _ _ h1 _ _ _ _ h'; subst h1; exact h'
    refine (hgen heff.2.1 hJ₀ (Nat.two_pow_pos _) hJ₀D
      (by simpa [Quenched.dimension] using hpr.2.1.choose) ?_).trans hε1
    have hdiv_sel : 2 ^ selectedStage hl L i ∣ Quenched.dim (L.N i) := hpr.2.1.choose
    have hdiv2 : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i := by simpa [Quenched.dimension] using hdiv_sel
    have hq_eq : selectedQ0 hl c L i =
        reindexDim (Quenched.dimension (L.N i)) (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      unfold selectedQ0; rw [dif_pos hpr]
    have hm_eq : coarseMoment hdiv2 (selectedQ0 hl c L i) =
        coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      funext αs; rw [hq_eq]
      have hre : ∀ {D₁ D₂ : ℕ} (h1 : D₁ = D₂) (ha : 2 ^ selectedStage hl L i ∣ D₁) (hb : 2 ^ selectedStage hl L i ∣ D₂)
          (Q : CMatrix (Fin D₁) (Fin D₁)), coarseMoment hb (reindexDim h1 Q) αs = coarseMoment ha Q αs := by
        intro _ _ h1 _ _ _; subst h1; rfl
      exact hre (Quenched.dimension (L.N i)) hdiv_sel hdiv2 _
    rw [hm_eq]; unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hτ_pos : 0 < effTau hl c L i := by
    rw [heff.2.2.2.2.2]; exact slowScheduleTau_pos _
  have hb_pos : 0 < effB hl c L i := by
    rw [heff.2.2.2.2.1]; exact slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
  have hpPM_nn : ∀ z, 0 ≤ pPM z := fun z => wtPM_pos_nonneg hl hJ₀ hJ hτ_pos.le hb_pos z
  have hpPM_le1 : ∀ z, pPM z ≤ 1 := fun z => wtPM_pos_le_one hl hJ₀ hJ hτ_pos.le hb_pos z
  let M_geo : ℝ := K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ 132
  have hgeo_bd : ∀ (b₁ b₂ b₃ b₄ : Bool) u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄,
      ‖geodesicWordMeanFlatProbPred pPM m (fun _ => True)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄)‖ ≤ M_geo := by
    intro b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄
    let xs := fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄
    let k := fourEdgeLen b₁ b₂ b₃ b₄
    have hk12 : k + 1 ≤ 12 := by
      dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
    unfold geodesicWordMeanFlatProbPred; simp only [↓reduceIte]
    refine (norm_sum_le _ _).trans ?_
    have hM1' : 1 ≤ M₀ * (J₀ : ℝ) ^ 11 := le_trans hM₀_ge1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hJ₀_ge1))
    calc ∑ T : RootedCactus (k + 1),
            ‖cumulantProdFlat J₀ m T (fun r => (xs r).1) *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod‖
        ≤ ∑ _T : RootedCactus (k + 1), (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) := Finset.sum_le_sum fun T _ => by
          rw [norm_mul]
          have hcf : ‖cumulantProdFlat J₀ m T (fun r => (xs r).1)‖ ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1) := by
            rw [cumulantProdFlat_eq_listProdFlat]; unfold cumulantListProdFlat
            have hL : ∀ L : List (List (Fin (k + 1))), (∀ B ∈ L, B.length ≤ k + 1) →
                ‖(L.map fun B => if B.length = 2 then (1 : ℂ) else
                  normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)).prod‖ ≤ (M₀ * (J₀ : ℝ) ^ 11) ^ L.length := by
              intro L; induction L with
              | nil => intro _; simp
              | cons B tl ih =>
                intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul]
                rw [pow_succ, mul_comm ((M₀ * (J₀ : ℝ) ^ 11) ^ tl.length)]
                have hB : ‖if B.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)‖ ≤
                    M₀ * (J₀ : ℝ) ^ 11 := by
                  split_ifs
                  · simpa using hM1'
                  · exact hM₀_bd hJ₀ m hdisc1 B.length (le_trans (hlen B List.mem_cons_self) hk12) _
                exact mul_le_mul hB (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) (by positivity)
            exact (hL _ (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hM1' (cactusBlocks_length_le_n T))
          have hkw : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
            have hL : ∀ L : List (Finset (Fin (k + 1))), ‖(L.map fun B => krewerasBlockWeight pPM xs B).prod‖ ≤ 1 := by
              intro L; induction L with
              | nil => simp
              | cons B tl ih =>
                simp only [List.map_cons, List.prod_cons, norm_mul]
                have hB : ‖krewerasBlockWeight pPM xs B‖ ≤ 1 := by
                  by_cases hne : B.Nonempty
                  · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq pPM xs i₀ hi₀]
                    split_ifs
                    · rw [Complex.norm_real, Real.norm_of_nonneg (hpPM_nn _)]; exact hpPM_le1 _
                    · simp
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
                exact (mul_le_mul hB ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact hL _
          exact (mul_le_mul hcf hkw (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ ≤ M_geo := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hck : (Fintype.card (RootedCactus (k + 1)) : ℝ) ≤ K_cac := by
            dsimp only [K_cac]
            have hs := Finset.single_le_sum (f := fun j : Fin 13 => (Fintype.card (RootedCactus (j.val + 1)) : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨k, by omega⟩ : Fin 13))
            linarith
          have hJ132 : ((J₀ : ℝ) ^ 11) ^ 12 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 132 := by
            calc ((J₀ : ℝ) ^ 11) ^ 12 ≤ (((J₀ : ℝ) * (J : ℝ)) ^ 11) ^ 12 := by gcongr
              _ = ((J₀ : ℝ) * (J : ℝ)) ^ 132 := by rw [← pow_mul]
          calc (Fintype.card (RootedCactus (k + 1)) : ℝ) * (M₀ * (J₀ : ℝ) ^ 11) ^ (k + 1)
              ≤ K_cac * (M₀ * (J₀ : ℝ) ^ 11) ^ 12 := mul_le_mul hck (pow_le_pow_right₀ hM1' hk12) (by positivity) (by positivity)
            _ = K_cac * M₀ ^ 12 * ((J₀ : ℝ) ^ 11) ^ 12 := by rw [mul_pow, ← mul_assoc]
            _ ≤ M_geo := by dsimp only [M_geo]; gcongr
  -- Now prove diagonal jet bound `‖(1/2) • fderiv ℝ (fderiv ℝ Φ) ξ v v‖ ≤ ((C_flat + 1) / 2) * ‖v‖^2` for all `v`!
  have hdiag : ∀ v : HsHead s h, ∃ j : Jet2 (HsHead s h),
      HasJet2At (fun r : ℝ => Φ (ξ + r • v)) j ∧ ‖j.c2‖ ≤ ((C_flat + 1) / 2) * ‖v‖ ^ 2 := fun v => by
    refine ⟨⟨Φ ξ, fderiv ℝ Φ ξ v, (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) ξ v v⟩,
      HasJet2At.of_contDiffAt_two hΦ_cd2 v, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    by_cases hv : v = 0
    · subst hv; simp
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : HsHead s h := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
    have hv_eq : v = ‖v‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
    have hsc_B : ‖fderiv ℝ (fderiv ℝ Φ) ξ v v‖ = ‖v‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ Φ) ξ u u‖ := by
      conv_lhs => rw [hv_eq]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hvp.le hvp.le), sq]
    rw [hsc_B]
    -- Show `‖fderiv ℝ (fderiv ℝ Φ) ξ u u‖ ≤ C_flat + 1` via `norm_deriv2_le_of_symm_diff2` on `f(r) = Φ(ξ + r • u) - Ψ(ξ + r • u)`!
    let t : ℝ := (D i : ℝ) ^ (-(1 / 30 : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hDpos _
    have ht_le_r04 : t ≤ r₀ / 4 := ht_small.trans (min_le_left _ _)
    have ht_le_R4 : t ≤ chartFixedRadius A_star G_star / 4 := ht_small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_le_18 : t ≤ 1 / 8 := ht_small.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht_le1 : t ≤ 1 := by linarith
    have hline_r0 : ∀ r ∈ Set.Icc (-t) t, ‖ξ + r • u‖ ≤ r₀ := fun r hr => by
      have habs : |r| ≤ t := abs_le.mpr hr
      calc ‖ξ + r • u‖ ≤ ‖ξ‖ + ‖r • u‖ := norm_add_le _ _
        _ = ‖ξ‖ + |r| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ r₀ / 2 + r₀ / 4 * 1 := by rw [hu_norm]; linarith [hξ_le.trans hr_cell_le_half_r0]
        _ ≤ r₀ := by linarith
    have hline_ball : ∀ r ∈ Set.Icc (-t) t, ξ + r • u ∈ Metric.ball (0 : HsHead s h) (chartFixedRadius A_star G_star) := fun r hr => by
      rw [Metric.mem_ball, dist_zero_right]
      have habs : |r| ≤ t := abs_le.mpr hr
      calc ‖ξ + r • u‖ ≤ ‖ξ‖ + |r| * ‖u‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ chartFixedRadius A_star G_star / 2 + chartFixedRadius A_star G_star / 4 * 1 := by
            rw [hu_norm]; linarith [hξ_le.trans hr_cell_le_half_R]
        _ < chartFixedRadius A_star G_star := by linarith [chartFixedRadius_pos A_star G_star]
    -- Derivatives of `r ↦ Φ (ξ + r • u)`
    let Φ' : ℝ → HsHead s h := fun r => physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) u
    let Φ'' : ℝ → HsHead s h := fun r => physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) u u
    have hΦ_d1 : ∀ r ∈ Set.Icc (-t) t, HasDerivAt (fun x : ℝ => Φ (ξ + x • u)) (Φ' r) r := fun r hr => by
      have hline : HasDerivAt (fun x : ℝ => ξ + x • u) u r := by
        simpa only [zero_add, one_smul] using (hasDerivAt_const r ξ).add ((hasDerivAt_id r).smul_const u)
      exact (hasFDerivAt_physMeanMap hl L hs2 hSeq hA_nn hG_nn hN1 (hline_ball r hr)).comp_hasDerivAt r hline
    have hΦ_d2 : ∀ r ∈ Set.Icc (-t) t, HasDerivAt Φ' (Φ'' r) r := fun r hr => by
      have hline : HasDerivAt (fun x : ℝ => ξ + x • u) u r := by
        simpa only [zero_add, one_smul] using (hasDerivAt_const r ξ).add ((hasDerivAt_id r).smul_const u)
      have hd_op : HasDerivAt (fun x : ℝ => physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i (ξ + x • u))
          (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) u) r := by
        simpa only [Function.comp_def] using
          (hasFDerivAt_physMeanMap_deriv (c := c) hl L hs2 hSeq hA_nn hG_nn hN1 (hline_ball r hr)).comp_hasDerivAt r hline
      simpa only [Φ', Φ'', map_zero, add_zero] using hd_op.clm_apply (hasDerivAt_const r u)
    have hΦ_lip : ∀ r ∈ Set.Icc (-t) t,
        ‖Φ'' r - Φ'' 0‖ ≤ C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * |r| := fun r hr => by
      have h1 : ‖ξ + r • u‖ ≤ chartFixedRadius A_star G_star := by
        have := Metric.mem_ball.mp (hline_ball r hr); rw [dist_zero_right] at this; exact this.le
      have h2 : ‖ξ‖ ≤ chartFixedRadius A_star G_star := by
        have := Metric.mem_ball.mp hξ_ball; rw [dist_zero_right] at this; exact this.le
      have hcl := hClip L hSeq hN1 h1 h2
      have hsub_u : Φ'' r - Φ'' 0 = (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) -
          physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ) u u := by
        dsimp only [Φ'']; simp only [zero_smul, add_zero, ContinuousLinearMap.sub_apply]
      rw [hsub_u]
      have hop : ‖(physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) -
          physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ) u u‖ ≤
          ‖physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) -
            physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ * ‖u‖ * ‖u‖ :=
        ((physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) -
          physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ) u).le_opNorm u |>.trans
          (mul_le_mul_of_nonneg_right ((physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i (ξ + r • u) -
            physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ).le_opNorm u) (norm_nonneg u))
      rw [hu_norm, mul_one, mul_one] at hop
      have hdiff_ξ : ‖(ξ + r • u) - ξ‖ = |r| := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
      rw [hdiff_ξ] at hcl
      exact hop.trans hcl
    -- Derivatives of `r ↦ Ψ (ξ + r • u)` from `hmod_line`!
    obtain ⟨Ψ', Ψ'', hΨ_d, hΨ0_eq, hΨ_lip⟩ :=
      hmod_line hJ pPM m (M_geo := M_geo) (t := t) (by positivity) ht_pos ht_le1
        hflatA_bd hflatG_bd hgeo_bd
        (hξ_le.trans (hr_cell_le_half_r0.trans (by linarith [min_le_right (chartFixedRadius A_star G_star) 1])))
        hu_norm.le (fun u' w' r hr => hsymC_lo u' w' (ξ + r • u) (hline_r0 r hr))
    let f : ℝ → HsHead s h := fun r => Φ (ξ + r • u) - Ψ (ξ + r • u)
    let f' : ℝ → HsHead s h := fun r => Φ' r - Ψ' r
    let f'' : ℝ → HsHead s h := fun r => Φ'' r - Ψ'' r
    let B_tot : ℝ := (C_lip + C_mod0) * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 144
    have hf_d1 : ∀ r ∈ Set.Icc (-t) t, HasDerivAt f (f' r) r := fun r hr => by
      have hsub_Ψ : HasDerivAt (fun x : ℝ => Ψ (ξ + x • u)) (Ψ' r) r := by
        simpa only [Ψ, sub_zero] using (hΨ_d r hr).1.sub (hasDerivAt_const r natVec)
      exact (hΦ_d1 r hr).sub hsub_Ψ
    have hf_d2 : ∀ r ∈ Set.Icc (-t) t, HasDerivAt f' (f'' r) r := fun r hr =>
      (hΦ_d2 r hr).sub (hΨ_d r hr).2
    have hf_val : ∀ r ∈ Set.Icc (-t) t, ‖f r‖ ≤ (D i : ℝ) ^ (-(1 / 10 : ℝ)) := fun r hr =>
      hval_diff (ξ + r • u) (hline_r0 r hr)
    have hf_lip : ∀ r ∈ Set.Icc (-t) t, ‖f'' r - f'' 0‖ ≤ B_tot * |r| := fun r hr => by
      have hsp : f'' r - f'' 0 = (Φ'' r - Φ'' 0) - (Ψ'' r - Ψ'' 0) := by dsimp only [f'']; abel
      rw [hsp]
      have h1 := hΦ_lip r hr
      have h2 := hΨ_lip r hr
      have hp_h : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ (4 * s + 42) := pow_le_pow_right₀ h1h (by omega)
      have hp_K : ((J₀ : ℝ) * (J : ℝ)) ^ 2 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 144 := pow_le_pow_right₀ hK_ge1 (by omega)
      have h1' : C_lip * ((h : ℝ) + 1) ^ (4 * s + 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * |r| ≤
          C_lip * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 144 * |r| := by gcongr
      have h2' : C_mod_base * M_geo * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r| =
          C_mod0 * ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 144 * |r| := by
        dsimp only [C_mod0, M_geo]
        have hK144 : ((J₀ : ℝ) * (J : ℝ)) ^ 132 * ((J₀ : ℝ) * (J : ℝ)) ^ 12 = ((J₀ : ℝ) * (J : ℝ)) ^ 144 := by
          rw [← pow_add]
        linarith [show C_mod_base * (K_cac * M₀ ^ 12 * ((J₀ : ℝ) * (J : ℝ)) ^ 132) *
            ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 12 * |r| =
            C_mod_base * (K_cac * M₀ ^ 12) * ((h : ℝ) + 1) ^ (4 * s + 42) *
            (((J₀ : ℝ) * (J : ℝ)) ^ 132 * ((J₀ : ℝ) * (J : ℝ)) ^ 12) * |r| by ring]
      refine (norm_sub_le _ _).trans ?_
      dsimp only [B_tot]; linarith
    have hdiff0 := norm_deriv2_le_of_symm_diff2 ht_pos (by positivity) (by dsimp only [B_tot]; positivity)
      hf_d1 hf_d2 hf_val hf_lip
    have hterm1 : 4 * (D i : ℝ) ^ (-(1 / 10 : ℝ)) / t ^ 2 ≤ 1 / 2 := by
      have hdiv : (D i : ℝ) ^ (-(1 / 10 : ℝ)) / t ^ 2 = t := by
        dsimp only [t]
        rw [← Real.rpow_natCast ((D i : ℝ) ^ (-(1 / 30 : ℝ))) 2, ← Real.rpow_mul hDpos.le,
          ← Real.rpow_sub hDpos]
        congr 1; norm_num
      rw [mul_div_assoc, hdiv]; linarith
    have hterm2 : 2 * B_tot * t ≤ 1 / 2 := by
      have hls : ((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 144 * t ≤ 1 / (4 * (C_lip + C_mod0 + 1)) := by
        simpa [t, pow_zero, mul_one] using hlip_small
      have hc : (C_lip + C_mod0) / (4 * (C_lip + C_mod0 + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc 2 * B_tot * t
          = 2 * (C_lip + C_mod0) * (((h : ℝ) + 1) ^ (4 * s + 42) * ((J₀ : ℝ) * (J : ℝ)) ^ 144 * t) := by
            dsimp only [B_tot]; ring
        _ ≤ 2 * (C_lip + C_mod0) * (1 / (4 * (C_lip + C_mod0 + 1))) := by gcongr
        _ = 2 * ((C_lip + C_mod0) / (4 * (C_lip + C_mod0 + 1))) := by ring
        _ ≤ 2 * (1 / 4) := by gcongr
        _ = 1 / 2 := by norm_num
    have hf0_le1 : ‖f'' 0‖ ≤ 1 := by linarith
    have hΦ0_eq : Φ'' 0 = fderiv ℝ (fderiv ℝ Φ) ξ u u := by
      dsimp only [Φ'']; simp only [zero_smul, add_zero, hfderiv2_eq]
      rfl
    have hΨ0_le : ‖Ψ'' 0‖ ≤ C_flat := by
      rw [hΨ0_eq]
      have hflat_bd := hflat_i ξ (hξ_le.trans hr_cell_le_flat)
      have hop := ((fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ pPM m)) ξ u).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ pPM m)) ξ).le_opNorm u) (norm_nonneg u))
      rw [hu_norm, mul_one, mul_one] at hop
      exact hop.trans hflat_bd
    have hΦu_le : ‖fderiv ℝ (fderiv ℝ Φ) ξ u u‖ ≤ C_flat + 1 := by
      rw [← hΦ0_eq]
      have htri := norm_le_insert' (Φ'' 0) (Ψ'' 0)
      change ‖Φ'' 0‖ ≤ ‖Ψ'' 0‖ + ‖f'' 0‖ at htri
      linarith
    calc (1 / 2 : ℝ) * (‖v‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ Φ) ξ u u‖)
        ≤ (1 / 2 : ℝ) * (‖v‖ ^ 2 * (C_flat + 1)) := by gcongr
      _ = (C_flat + 1) / 2 * ‖v‖ ^ 2 := by ring
  have hpol := norm_fderiv2_le_of_diag_jet2 hΦ_cd2 (by positivity : (0 : ℝ) ≤ (C_flat + 1) / 2) hdiag
  exact hpol.trans_eq (by dsimp only [C_cell]; ring)

end UniformCellHessian

end SixBirdsBH.Replica.Gravitational.WallChart
