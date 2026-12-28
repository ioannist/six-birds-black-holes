import SixBirdsBH.Replica.Gravitational.WallChartFullTransfer

/-!
# Full Physical Source Verification and Anchored Field Comparison

- Section 1: Diagonal cell-mass floor & exact conditional covariance, off-diagonal connectivity
  entry identity (`e^{-D} ζ / D`), Gaussian `SoftClock.draw` Frobenius moments, and `connMat` bound.
- Section 2: Single-anchor `γ` rigidity bounds for `wind`/`shiftField`/`displaced`, unconditional
  `offDiagMat` Haar removal, and `full_field_and_anchor_tuple_elim` (with uniform majorant `maj0`).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 4000000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩
private abbrev instContinuousENormPkgOp2 {s h : ℕ} :
    ContinuousENorm (HsHead s h →L[ℝ] HsOp s h) :=
  @SeminormedAddGroup.toContinuousENorm (HsHead s h →L[ℝ] HsOp s h) _
attribute [local instance] instContinuousENormPkgOp2

section SourceChecksAndMoments

private theorem mp_integrable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] {g : α → β} {f : β → E}
    (hg : MeasurePreserving g μ ν) (hf : Integrable f ν) : Integrable (fun x => f (g x)) μ :=
  (integrable_map_measure (by rw [hg.map_eq]; exact hf.1) hg.aemeasurable).mp (by rwa [hg.map_eq])

private theorem abs_tsum_le_of_bound {f g : ℕ → ℝ} (hg : Summable g) (hfg : ∀ n, |f n| ≤ g n) :
    |∑' n, f n| ≤ ∑' n, g n := by
  have hf : Summable f := hg.of_norm_bounded (fun n => by simpa [Real.norm_eq_abs] using hfg n)
  exact (by have := norm_tsum_le_tsum_norm (f := f) (hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by simpa [Real.norm_eq_abs] using hfg n); simpa [Real.norm_eq_abs] using this : |∑' n, f n| ≤ ∑' n, |f n|).trans (hf.abs.tsum_le_tsum hfg hg)

/-- Uniform positive floor `0 < c_d ≤ diagCellMass hl hD p` for every cell `p` (Correction A). -/
theorem diagCellMass_floor {lam : ℝ} (hl : 0 < lam) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ {D : ℕ} (hD : 0 < D) (p : Fin D), c_d ≤ diagCellMass hl hD p := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (Real.pi / lam)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (Real.pi / lam)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMinOn hne (SoftClock.sigma_cont hl).continuousOn
  have hs₀ : 0 < SoftClock.sigma lam u₀ := by
    rw [SoftClock.sigma_eq hl u₀]
    exact Real.sqrt_pos.mpr (bohr_mehler_kernel_pos hl (SoftClock.x_unit hl u₀) (SoftClock.x_unit hl u₀))
  refine ⟨SoftClock.sigma lam u₀ ^ 2, by positivity, fun {D} hD p => ?_⟩
  let I := SoftClock.cell hl hD p
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hm : MeasurableSet I := measurableSet_Ioc
  have he : (fun u => SoftClock.chartCell hl hD p u ^ 2) = I.indicator (fun u => SoftClock.profile lam D u ^ 2) := by
    funext u; change (I.indicator (SoftClock.profile lam D) u) ^ 2 = _; by_cases hu : u ∈ I <;> simp [hu]
  have hi : IntegrableOn (fun u => SoftClock.profile lam D u ^ 2) I :=
    (((SoftClock.profile_cont hl D).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hx : IntegrableOn (canonicalQEdgeProbabilityDensity lam) I :=
    ((SoftClock.chart_cont hl).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hIsub : I ⊆ Set.Icc (0 : ℝ) (Real.pi / lam) := fun u hu => by
    have h1 := (SoftClock.quantile_at hl hD (p.val + 1) p.isLt).1
    have h2 := (SoftClock.quantile_at hl hD p.val p.isLt.le).1
    exact ⟨h1.1.trans hu.1.le, hu.2.trans h2.2⟩
  have hlb : ∀ u ∈ I, (D : ℝ) * canonicalQEdgeProbabilityDensity lam u * SoftClock.sigma lam u₀ ^ 2 ≤
      SoftClock.profile lam D u ^ 2 := fun u hu => by
    rw [SoftClock.profile, mul_pow, mul_pow, Real.sq_sqrt hDpos.le, Real.sq_sqrt (SoftClock.chart_nn hl u)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le (hu₀ (hIsub hu)) 2) (mul_nonneg hDpos.le (SoftClock.chart_nn hl u))
  unfold diagCellMass
  rw [he, integral_indicator hm]
  refine (setIntegral_mono_on ((hx.const_mul (D : ℝ)).mul_const _) hi hm hlb).trans' ?_ |>.trans' le_rfl
  rw [integral_mul_const, integral_const_mul, (SoftClock.mass hl hD p).2, mul_inv_cancel₀ hDpos.ne', one_mul]

/-- Uniform positive floor `0 < c_G ≤ nativeGKernel lam x y` on `[-chamber lam, chamber lam]²` (Correction B). -/
theorem nativeGKernel_chamber_floor {lam : ℝ} (hl : 0 < lam) :
    ∃ c_G : ℝ, 0 < c_G ∧ ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      c_G ≤ nativeGKernel lam x y := by
  have hch_pos : 0 < chamber lam := (WallInverse.wall_pos hl).trans (WallInverse.chamber_large hl)
  have hcomp : IsCompact (Set.Icc (-chamber lam) (chamber lam) ×ˢ Set.Icc (-chamber lam) (chamber lam)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (-chamber lam) (chamber lam) ×ˢ Set.Icc (-chamber lam) (chamber lam)).Nonempty :=
    ⟨(0, 0), ⟨by linarith, hch_pos.le⟩, ⟨by linarith, hch_pos.le⟩⟩
  obtain ⟨g, hg_eq⟩ : ∃ g : ℝ × ℝ → ℝ, g = Function.uncurry (patchK lam (window lam)) := ⟨_, rfl⟩
  have hgc : Continuous g := hg_eq ▸ (patch_smooth hl).continuous
  obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMinOn hne hgc.continuousOn
  refine ⟨Real.sqrt (g z₀), Real.sqrt_pos.mpr (by rw [hg_eq]; exact patch_pos hl z₀.1 z₀.2), fun x y hx hy => ?_⟩
  have hpm := patch_matches hl (hx.trans (chamber_fits lam)) (hy.trans (chamber_fits lam))
  unfold nativeGKernel; rw [← hpm]
  exact Real.sqrt_le_sqrt (by have h : g z₀ ≤ g (x, y) := hz₀ ⟨abs_le.mp hx, abs_le.mp hy⟩; rwa [show g (x, y) = patchK lam (window lam) x y from congrFun hg_eq (x, y)] at h)

/-- Exact off-diagonal entry identity (Correction B): external `G_{pq}` cancels the reciprocal,
leaving `G_{pq} * pairAmp_{pq} * (V Q Vᴴ)_{pq} + e^{-D} ζ / D` for `p ≠ q`. -/
theorem fullPhysMat_offDiag_entry {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (hD : 0 < D) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (X w : Fin D → ℝ) (V : Joint.Frames (FibreOf sl)) (Z_pair : Fin D × Fin D → ℝ)
    (Z_diag : Fin D → ℝ) (ζ : ℝ) (Q : Matrix (Fin D) (Fin D) ℂ)
    {p q : Fin D} (hpq : p ≠ q) (hwp : |w p| ≤ chamber lam) (hwq : |w q| ≤ chamber lam) :
    ((nativeGKernel lam (w p) (w q) : ℝ) : ℂ) * fullPhysMat hl h₀ P hD sl X w V Z_pair Z_diag ζ Q p q =
      ((nativeGKernel lam (w p) (w q) : ℝ) : ℂ) * ((pairAmp hl h₀ P X w Z_pair p q : ℝ) : ℂ) *
        blockFrameConj sl V Q p q + ((Real.exp (-(D : ℝ)) / (D : ℝ) * ζ : ℝ) : ℂ) := by
  obtain ⟨c_G, hcG, hGfl⟩ := nativeGKernel_chamber_floor hl
  have hGne : nativeGKernel lam (w p) (w q) ≠ 0 := (hcG.trans_le (hGfl _ _ hwp hwq)).ne'
  unfold fullPhysMat fullPhysLin fullPhysConst offDiagMat fullDiagMat
  simp only [Matrix.add_apply, Matrix.diagonal_apply, hpq, ↓reduceIte, zero_add, mul_add, ← Complex.ofReal_mul]
  rw [mul_div_cancel₀ _ hGne]; push_cast; ring

/-- Exact 2nd and 4th moments and integrability of any centered Gaussian coordinate `SoftClock.draw v z i`. -/
theorem draw_moments_le {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → E) (i : I) {K : ℝ} (hv : ‖v i‖ ^ 2 ≤ K) :
    Integrable (fun z => SoftClock.draw v z i ^ 2) (SoftClock.iid I) ∧
    Integrable (fun z => SoftClock.draw v z i ^ 4) (SoftClock.iid I) ∧
    (∫ z, SoftClock.draw v z i ^ 2 ∂SoftClock.iid I) = ‖v i‖ ^ 2 ∧
    (∫ z, SoftClock.draw v z i ^ 4 ∂SoftClock.iid I) ≤ 3 * K ^ 2 := by
  have hm : Measurable (fun z => SoftClock.draw v z i) :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  let σ2 : ℝ≥0 := ⟨‖v i‖ ^ 2, sq_nonneg _⟩
  have hmap := SoftClock.component v i
  have h2l : (∫⁻ z, ENNReal.ofReal (SoftClock.draw v z i ^ 2) ∂SoftClock.iid I) = ENNReal.ofReal (‖v i‖ ^ 2) :=
    (bohr_centered_gaussian_square (SoftClock.iid I) _ hm σ2 hmap).trans (by simp [σ2, ENNReal.ofReal_eq_coe_nnreal])
  have h4l : (∫⁻ z, ENNReal.ofReal (SoftClock.draw v z i ^ 4) ∂SoftClock.iid I) = ENNReal.ofReal (3 * (σ2 : ℝ) ^ 2) :=
    bohr_centered_gaussian_fourth (SoftClock.iid I) _ hm σ2 hmap
  have hi2 : Integrable (fun z => SoftClock.draw v z i ^ 2) (SoftClock.iid I) :=
    ⟨(hm.pow_const 2).aestronglyMeasurable, by
      have : ∀ z, ‖SoftClock.draw v z i ^ 2‖ₑ = ENNReal.ofReal (SoftClock.draw v z i ^ 2) := fun z => by
        rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      simp_rw [HasFiniteIntegral, this, h2l]; exact ENNReal.ofReal_lt_top⟩
  have hi4 : Integrable (fun z => SoftClock.draw v z i ^ 4) (SoftClock.iid I) :=
    ⟨(hm.pow_const 4).aestronglyMeasurable, by
      have : ∀ z, ‖SoftClock.draw v z i ^ 4‖ₑ = ENNReal.ofReal (SoftClock.draw v z i ^ 4) := fun z => by
        rw [Real.enorm_eq_ofReal (by positivity)]
      simp_rw [HasFiniteIntegral, this, h4l]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hi2, hi4, ?_, ?_⟩
  · have h := ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => sq_nonneg _)
    rw [h2l] at h; exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h
  · have h := ofReal_integral_eq_lintegral_ofReal hi4 (ae_of_all _ fun _ => by positivity)
    rw [h4l] at h
    have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity) (by positivity)).mp h
    rw [heq]; change 3 * (‖v i‖ ^ 2) ^ 2 ≤ 3 * K ^ 2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hv 2) (by norm_num)

/-- Exact conditional diagonal covariance identity (Correction A):
`D * 𝔼[(G_{pp} B_diag_{pp}) (G_{qq} B_diag_{qq})] = (G_{pp} G_{qq} / √(d_p d_q)) Σ_{pq}`. -/
theorem fullDiagMat_cov_entry {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) {D : ℕ} (hD : 0 < D)
    (G_p G_q : ℝ) (p q : Fin D) :
    (D : ℝ) * (∫ z, (G_p * (fullDiagMat hl h₀ hD z p p).re) * (G_q * (fullDiagMat hl h₀ hD z q q).re)
      ∂SoftClock.iid (Fin D)) =
    (G_p * G_q / Real.sqrt (diagCellMass hl hD p * diagCellMass hl hD q)) *
      inner ℝ (SoftClock.diagonalVector hl h₀ hD p) (SoftClock.diagonalVector hl h₀ hD q) := by
  obtain ⟨c_d, hcd, hdfl⟩ := diagCellMass_floor hl
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdp : 0 < diagCellMass hl hD p := hcd.trans_le (hdfl hD p)
  have hdq : 0 < diagCellMass hl hD q := hcd.trans_le (hdfl hD q)
  let v := SoftClock.diagonalVector hl h₀ hD
  let f (z : Fin D → ℝ) := SoftClock.draw v z p
  let g (z : Fin D → ℝ) := SoftClock.draw v z q
  have hf := draw_moments_le v p le_rfl
  have hg := draw_moments_le v q le_rfl
  let epq : Fin D → ℝ := fun i => (Pi.single p (1 : ℝ) : Fin D → ℝ) i + (Pi.single q (1 : ℝ) : Fin D → ℝ) i
  have hfg_sum : (fun z => f z + g z) = fun z => ∑ i, epq i * SoftClock.draw v z i := by
    funext z
    simp only [f, g, epq, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmap_sum := SoftClock.isonormal v epq
  have hnorm_sum : ‖∑ i, epq i • v i‖ ^ 2 =
      ‖v p‖ ^ 2 + 2 * inner ℝ (v p) (v q) + ‖v q‖ ^ 2 := by
    have : ∑ i, epq i • v i = v p + v q := by
      simp [epq, add_smul, Finset.sum_add_distrib]
    rw [this, norm_add_sq_real]
  have hm_sum : Measurable (fun z => f z + g z) :=
    (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)).add
      (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k))
  have h2s := bohr_centered_gaussian_square (SoftClock.iid (Fin D)) _ hm_sum _ (by rwa [← hfg_sum] at hmap_sum)
  have hi_sum : Integrable (fun z => (f z + g z) ^ 2) (SoftClock.iid (Fin D)) :=
    ((hf.1.add hg.1).const_mul 2).mono' (hm_sum.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (f z + g z) ^ 2 ≤ 2 * (f z ^ 2 + g z ^ 2)
      nlinarith [sq_nonneg (f z - g z)])
  have hint_sum : (∫ z, (f z + g z) ^ 2 ∂SoftClock.iid (Fin D)) = ‖v p‖ ^ 2 + 2 * inner ℝ (v p) (v q) + ‖v q‖ ^ 2 := by
    have h := ofReal_integral_eq_lintegral_ofReal hi_sum (ae_of_all _ fun _ => sq_nonneg _)
    rw [h2s] at h
    have h' : ENNReal.ofReal (∫ z, (f z + g z) ^ 2 ∂SoftClock.iid (Fin D)) = ENNReal.ofReal (‖∑ i, epq i • v i‖ ^ 2) :=
      h.trans (by simp [ENNReal.ofReal_eq_coe_nnreal])
    exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h').trans hnorm_sum
  have hpol : (fun z => f z * g z) = fun z => (1 / 2 : ℝ) * ((f z + g z) ^ 2 - f z ^ 2 - g z ^ 2) := by
    funext z; ring
  have hint_fg : (∫ z, f z * g z ∂SoftClock.iid (Fin D)) = inner ℝ (v p) (v q) := by
    have h12 : Integrable (fun z => (f z + g z) ^ 2 - f z ^ 2) (SoftClock.iid (Fin D)) := hi_sum.sub hf.1
    have h2' : Integrable (fun z => g z ^ 2) (SoftClock.iid (Fin D)) := hg.1
    have h1' : Integrable (fun z => f z ^ 2) (SoftClock.iid (Fin D)) := hf.1
    rw [hpol, integral_const_mul, integral_sub h12 h2', integral_sub hi_sum h1',
      hint_sum, show (∫ z, f z ^ 2 ∂SoftClock.iid (Fin D)) = ‖v p‖ ^ 2 from hf.2.2.1,
      show (∫ z, g z ^ 2 ∂SoftClock.iid (Fin D)) = ‖v q‖ ^ 2 from hg.2.2.1]; ring
  have hrew : (fun z => (G_p * (fullDiagMat hl h₀ hD z p p).re) * (G_q * (fullDiagMat hl h₀ hD z q q).re)) =
      fun z => (G_p * G_q / (Real.sqrt ((D : ℝ) * diagCellMass hl hD p) * Real.sqrt ((D : ℝ) * diagCellMass hl hD q))) *
        (f z * g z) := by
    funext z; unfold fullDiagMat; simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_re, f, g, v]; ring
  rw [hrew, integral_const_mul, hint_fg, ← Real.sqrt_mul (by positivity),
    show (D : ℝ) * diagCellMass hl hD p * ((D : ℝ) * diagCellMass hl hD q) =
      (D : ℝ) ^ 2 * (diagCellMass hl hD p * diagCellMass hl hD q) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDpos.le]
  field_simp [hDpos.ne', hdp.ne', hdq.ne']
  rfl

/-- Second and fourth Frobenius-norm moments of a weighted Hadamard Gaussian matrix `c_{pq} draw v z (p, q) M_{pq}`. -/
theorem frobSq_hadamard_draw_moments {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin D × Fin D → E) (c : Fin D → Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℂ)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : ∀ p q, |c p q| ≤ C) (hv : ∀ pq, ‖v pq‖ ^ 2 ≤ K) :
    let H (z : Fin D × Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
      fun p q => ((c p q * SoftClock.draw v z (p, q) : ℝ) : ℂ) * M p q
    Integrable (fun z => frobSq (H z)) (SoftClock.iid (Fin D × Fin D)) ∧
    Integrable (fun z => frobSq (H z) ^ 2) (SoftClock.iid (Fin D × Fin D)) ∧
    (∫ z, frobSq (H z) ∂SoftClock.iid (Fin D × Fin D)) ≤ C ^ 2 * K * frobSq M ∧
    (∫ z, frobSq (H z) ^ 2 ∂SoftClock.iid (Fin D × Fin D)) ≤ 3 * C ^ 4 * K ^ 2 * frobSq M ^ 2 := by
  intro H
  have hterm (p q : Fin D) (z : Fin D × Fin D → ℝ) : ‖H z p q‖ ^ 2 = c p q ^ 2 * ‖M p q‖ ^ 2 * SoftClock.draw v z (p, q) ^ 2 := by
    simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hfm : ∀ z, frobSq (H z) = ∑ pq : Fin D × Fin D, c pq.1 pq.2 ^ 2 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 2 := fun z => by
    unfold frobSq; rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hterm p q z
  have hi2 : Integrable (fun z => frobSq (H z)) (SoftClock.iid (Fin D × Fin D)) := by
    simp_rw [hfm]; exact integrable_finset_sum _ fun pq _ => (draw_moments_le v pq (hv pq)).1.const_mul _
  have hsq_le (z : Fin D × Fin D → ℝ) : frobSq (H z) ^ 2 ≤
      frobSq M * ∑ pq : Fin D × Fin D, c pq.1 pq.2 ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 4 := by
    rw [hfm z]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D × Fin D))
      (fun pq => ‖M pq.1 pq.2‖) (fun pq => ‖M pq.1 pq.2‖ * c pq.1 pq.2 ^ 2 * SoftClock.draw v z pq ^ 2)
    refine (congrArg (· ^ 2) (Finset.sum_congr rfl fun pq _ => by ring)).trans_le (hcs.trans_eq ?_)
    rw [frobSq, Fintype.sum_prod_type]; congr 1
    exact Finset.sum_congr rfl fun pq _ => by ring
  have hi_rhs : Integrable (fun z => frobSq M * ∑ pq : Fin D × Fin D, c pq.1 pq.2 ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 4)
      (SoftClock.iid (Fin D × Fin D)) :=
    (integrable_finset_sum _ fun pq _ => (draw_moments_le v pq (hv pq)).2.1.const_mul _).const_mul _
  have hi4 : Integrable (fun z => frobSq (H z) ^ 2) (SoftClock.iid (Fin D × Fin D)) :=
    hi_rhs.mono' (hi2.1.pow 2) (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le z)
  have hMsum : ∑ pq : Fin D × Fin D, ‖M pq.1 pq.2‖ ^ 2 = frobSq M := by
    unfold frobSq; rw [Fintype.sum_prod_type]
  refine ⟨hi2, hi4, ?_, ?_⟩
  · simp_rw [hfm]; rw [integral_finset_sum _ fun pq _ => show Integrable (fun z => c pq.1 pq.2 ^ 2 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 2) (SoftClock.iid (Fin D × Fin D)) from (draw_moments_le v pq (hv pq)).1.const_mul _]
    calc _ ≤ ∑ pq : Fin D × Fin D, (C ^ 2 * K) * ‖M pq.1 pq.2‖ ^ 2 := Finset.sum_le_sum fun pq _ => by
          rw [integral_const_mul]
          have hm2 : (∫ a, SoftClock.draw v a pq ^ 2 ∂SoftClock.iid (Fin D × Fin D)) = ‖v pq‖ ^ 2 :=
            (draw_moments_le v pq (hv pq)).2.2.1
          rw [hm2]
          have hc2 : c pq.1 pq.2 ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc pq.1 pq.2) 2
          have hv2 := hv pq
          calc c pq.1 pq.2 ^ 2 * ‖M pq.1 pq.2‖ ^ 2 * ‖v pq‖ ^ 2 ≤ C ^ 2 * ‖M pq.1 pq.2‖ ^ 2 * K := by gcongr
            _ = _ := by ring
      _ = C ^ 2 * K * frobSq M := by rw [← Finset.mul_sum, hMsum]
  · refine (integral_mono hi4 hi_rhs hsq_le).trans ?_
    rw [integral_const_mul, integral_finset_sum _ fun pq _ => show Integrable (fun z => c pq.1 pq.2 ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 4) (SoftClock.iid (Fin D × Fin D)) from (draw_moments_le v pq (hv pq)).2.1.const_mul _]
    have hs : ∑ pq : Fin D × Fin D, ∫ z, c pq.1 pq.2 ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * SoftClock.draw v z pq ^ 4 ∂SoftClock.iid (Fin D × Fin D) ≤
        3 * C ^ 4 * K ^ 2 * frobSq M :=
      calc _ ≤ ∑ pq : Fin D × Fin D, (3 * C ^ 4 * K ^ 2) * ‖M pq.1 pq.2‖ ^ 2 := Finset.sum_le_sum fun pq _ => by
            rw [integral_const_mul]
            have hc4 : c pq.1 pq.2 ^ 4 ≤ C ^ 4 := by
              rw [show c pq.1 pq.2 ^ 4 = |c pq.1 pq.2| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
              exact pow_le_pow_left₀ (abs_nonneg _) (hc pq.1 pq.2) 4
            have hv4 : (∫ z, SoftClock.draw v z pq ^ 4 ∂SoftClock.iid (Fin D × Fin D)) ≤ 3 * K ^ 2 :=
              (draw_moments_le v pq (hv pq)).2.2.2
            calc c pq.1 pq.2 ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * ∫ z, SoftClock.draw v z pq ^ 4 ∂SoftClock.iid (Fin D × Fin D)
                ≤ C ^ 4 * ‖M pq.1 pq.2‖ ^ 2 * (3 * K ^ 2) := by
                  have hnn : 0 ≤ ∫ z, SoftClock.draw v z pq ^ 4 ∂SoftClock.iid (Fin D × Fin D) := integral_nonneg fun _ => by positivity
                  gcongr
              _ = _ := by ring
        _ = 3 * C ^ 4 * K ^ 2 * frobSq M := by rw [← Finset.mul_sum, hMsum]
    exact (mul_le_mul_of_nonneg_left hs (frobSq_nonneg M)).trans_eq (by ring)

/-- Second and fourth Frobenius-norm moments of `fullDiagMat hl h₀ hD z` (`O(1)` in `D`). -/
theorem frobSq_fullDiagMat_moments {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) :
    ∃ C_d2 C_d4 : ℝ, 0 < C_d2 ∧ 0 < C_d4 ∧ ∀ {D : ℕ} (hD : 0 < D),
      Integrable (fun z => frobSq (fullDiagMat hl h₀ hD z)) (SoftClock.iid (Fin D)) ∧
      Integrable (fun z => frobSq (fullDiagMat hl h₀ hD z) ^ 2) (SoftClock.iid (Fin D)) ∧
      (∫ z, frobSq (fullDiagMat hl h₀ hD z) ∂SoftClock.iid (Fin D)) ≤ C_d2 ∧
      (∫ z, frobSq (fullDiagMat hl h₀ hD z) ^ 2 ∂SoftClock.iid (Fin D)) ≤ C_d4 := by
  obtain ⟨c_d, hcd, hdfl⟩ := diagCellMass_floor hl
  have hK := SoftClock.diagCap_nn lam b₀
  refine ⟨SoftClock.diagCap lam b₀ / c_d + 1, 3 * (SoftClock.diagCap lam b₀ / c_d) ^ 2 + 1, by positivity, by positivity, fun {D} hD => ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let v := SoftClock.diagonalVector hl h₀ hD
  have hfm (z : Fin D → ℝ) : frobSq (fullDiagMat hl h₀ hD z) =
      ∑ p : Fin D, ((D : ℝ) * diagCellMass hl hD p)⁻¹ * SoftClock.draw v z p ^ 2 := by
    unfold frobSq fullDiagMat; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hqp => by simp [Ne.symm hqp]) (by simp)]
    simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Real.sq_sqrt (mul_nonneg hDpos.le (hcd.trans_le (hdfl hD p)).le), v]; ring
  have hi2 : Integrable (fun z => frobSq (fullDiagMat hl h₀ hD z)) (SoftClock.iid (Fin D)) := by
    simp_rw [hfm]; exact integrable_finset_sum _ fun p _ => (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).1.const_mul _
  have hsq_le (z : Fin D → ℝ) : frobSq (fullDiagMat hl h₀ hD z) ^ 2 ≤
      (D : ℝ)⁻¹ * ∑ p : Fin D, (c_d⁻¹) ^ 2 * SoftClock.draw v z p ^ 4 := by
    have hpt : frobSq (fullDiagMat hl h₀ hD z) ≤ ∑ p : Fin D, (1 : ℝ) * (((D : ℝ) * c_d)⁻¹ * SoftClock.draw v z p ^ 2) := by
      rw [hfm z]; refine Finset.sum_le_sum fun p _ => by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hDpos hcd) (mul_le_mul_of_nonneg_left (hdfl hD p) hDpos.le)) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ => (1 : ℝ)) (fun p => ((D : ℝ) * c_d)⁻¹ * SoftClock.draw v z p ^ 2)
    refine (pow_le_pow_left₀ (frobSq_nonneg _) hpt 2).trans (hcs.trans_eq ?_)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      mul_pow, ← pow_mul, mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by field_simp [hDpos.ne', hcd.ne']
  have hi_rhs : Integrable (fun z => (D : ℝ)⁻¹ * ∑ p : Fin D, (c_d⁻¹) ^ 2 * SoftClock.draw v z p ^ 4) (SoftClock.iid (Fin D)) :=
    (integrable_finset_sum _ fun p _ => (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).2.1.const_mul _).const_mul _
  have hi4 : Integrable (fun z => frobSq (fullDiagMat hl h₀ hD z) ^ 2) (SoftClock.iid (Fin D)) :=
    hi_rhs.mono' (hi2.1.pow 2) (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le z)
  refine ⟨hi2, hi4, ?_, ?_⟩
  · simp_rw [hfm]; rw [integral_finset_sum _ fun p _ => show Integrable (fun z => ((D : ℝ) * diagCellMass hl hD p)⁻¹ * SoftClock.draw v z p ^ 2) (SoftClock.iid (Fin D)) from (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).1.const_mul _]
    have hs : ∑ p : Fin D, ∫ z, ((D : ℝ) * diagCellMass hl hD p)⁻¹ * SoftClock.draw v z p ^ 2 ∂SoftClock.iid (Fin D) ≤
        ∑ _p : Fin D, ((D : ℝ) * c_d)⁻¹ * SoftClock.diagCap lam b₀ := Finset.sum_le_sum fun p _ => by
      rw [integral_const_mul]
      have hm2 : (∫ a, SoftClock.draw v a p ^ 2 ∂SoftClock.iid (Fin D)) = ‖v p‖ ^ 2 :=
        (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).2.2.1
      rw [hm2]
      exact mul_le_mul (inv_anti₀ (mul_pos hDpos hcd) (mul_le_mul_of_nonneg_left (hdfl hD p) hDpos.le))
        (SoftClock.diagonal_le hl h₀ hD p) (sq_nonneg _) (by positivity)
    exact hs.trans (by simp [Finset.sum_const]; field_simp [hDpos.ne', hcd.ne']; linarith)
  · refine (integral_mono hi4 hi_rhs hsq_le).trans ?_
    rw [integral_const_mul, integral_finset_sum _ fun p _ => show Integrable (fun z => (c_d⁻¹) ^ 2 * SoftClock.draw v z p ^ 4) (SoftClock.iid (Fin D)) from (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).2.1.const_mul _]
    have hs : ∑ p : Fin D, ∫ z, (c_d⁻¹) ^ 2 * SoftClock.draw v z p ^ 4 ∂SoftClock.iid (Fin D) ≤
        ∑ _p : Fin D, (c_d⁻¹) ^ 2 * (3 * SoftClock.diagCap lam b₀ ^ 2) := Finset.sum_le_sum fun p _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (draw_moments_le v p (SoftClock.diagonal_le hl h₀ hD p)).2.2.2 (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hDpos.le)).trans
      (by simp [Finset.sum_const]; field_simp [hDpos.ne', hcd.ne']; nlinarith [sq_nonneg c_d])

/-- Connectivity matrix `E_conn(w, ζ)_{pq} = 1_{p ≠ q} e^{-D} ζ / (D G_{pq})` (Correction B). -/
def connMat {lam : ℝ} {D : ℕ} (w : Fin D → ℝ) (ζ : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  fun p q => if p = q then 0 else ((Real.exp (-(D : ℝ)) / (D : ℝ) * ζ / nativeGKernel lam (w p) (w q) : ℝ) : ℂ)

theorem norm_connMat_le {lam : ℝ} {D : ℕ} (hD : 0 < D) {w : Fin D → ℝ} {c_G : ℝ} (hcG : 0 < c_G)
    (hG : ∀ p q, c_G ≤ nativeGKernel lam (w p) (w q)) {ζ : ℝ} (hζ : |ζ| ≤ 2) :
    ‖connMat (lam := lam) w ζ‖ ≤ (2 / c_G) * Real.exp (-(D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine Real.le_sqrt_of_sq_le (opNorm_sq_le_frobSq _) |>.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc frobSq (connMat (lam := lam) w ζ)
      ≤ ∑ _p : Fin D, ∑ _q : Fin D, (Real.exp (-(D : ℝ)) / (D : ℝ) * 2 / c_G) ^ 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
          unfold connMat; split_ifs
          · simp; positivity
          · have hGp := hcG.trans_le (hG p q)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_div,
              abs_of_pos (Real.exp_pos _), abs_of_pos hDpos, abs_of_pos hGp]
            exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hζ (by positivity)) hcG (hG p q)) 2
    _ = ((D : ℝ) ^ 2) * (Real.exp (-(D : ℝ)) / (D : ℝ) * 2 / c_G) ^ 2 := by simp [Finset.sum_const]; ring
    _ = ((2 / c_G) * Real.exp (-(D : ℝ))) ^ 2 := by field_simp [hDpos.ne', hcG.ne']

end SourceChecksAndMoments

/-! ### Section 2: Single-Anchor `γ` Rigidity, `pairAmp` Bounds, and Unconditional `offDiagMat` Haar Removal -/

section SingleAnchorAndHaar

private theorem abs_bohrScalarModeClip_le {b x : ℝ} (hb : 0 ≤ b) :
    |bohrScalarModeClip b x| ≤ |x| := by
  unfold bohrScalarModeClip
  rw [abs_le]
  constructor
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x))
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_right b x).trans (le_abs_self x))

/-- Deterministic-anchor (`γ = classicalLocation hl`) bounds for `wind`, `shiftField`, and `displaced`.
On all `order lam X`, `displaced` stays inside `[-chamber lam, chamber lam]` and `|wind| ≤ C_w_all`.
On `order lam X ∧ X ∉ rareParam hl δ D`, `|wind| + |shiftField| ≤ C_δ D^{-1+δ}`, `d2(displaced X, γ) ≤ C_δ D^{-1+δ}`,
and `order lam (displaced X)`. -/
theorem wind_shiftField_anchor_bound (bey : BohrBeyRigidity.BeyTheorem24)
    {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) {vD : ℕ → ℝ → ℝ} (hvD : driftSmall lam vD) :
    ∃ C_all : ℝ, 0 < C_all ∧
      (∀ᶠ D : ℕ in atTop, ∀ X : Fin D → ℝ, order lam X →
        (∀ p, |displaced lam b₀ vD D X p| ≤ chamber lam) ∧
        (∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam → |wind lam (sourceImage lam b₀) X x y| ≤ C_all)) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
        ∃ C_δ : ℝ, 0 < C_δ ∧
          ∀ᶠ D : ℕ in atTop, ∀ X : Fin D → ℝ, order lam X → X ∉ rareParam hl δ D →
            let w := displaced lam b₀ vD D X
            order lam w ∧
            Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |w p - classicalLocation hl p| ^ 2) ≤ C_δ * (D : ℝ) ^ (-1 + δ) ∧
            (∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
              |wind lam (sourceImage lam b₀) X x y| ≤ C_δ * (D : ℝ) ^ (-1 + δ)) ∧
            (∀ x, |x| ≤ wall lam → |shiftField lam b₀ X x| ≤ C_δ * (D : ℝ) ^ (-1 + δ)) := by
  obtain ⟨S, hS⟩ := spatial_exists hl h₀
  obtain ⟨PW, hPW⟩ := native_winding_control hl h₀
  obtain ⟨US, hUS⟩ := control_exists hl h₀
  have hS_pos : 0 < S := zero_lt_one.trans_le hS.1
  have hSW : 0 ≤ ∑' n, PW n * level lam n :=
    tsum_nonneg fun n => mul_nonneg (hPW.bound n).nn (level_pos n hl).le
  have hSU : 0 ≤ ∑' n, US n := tsum_nonneg fun n =>
    le_trans (mul_nonneg (abs_nonneg _) (level_pos n hl).le) (hUS.2 n 0 (by simp [(wall_pos hl).le]))
  have hgr_lim : Tendsto (fun D : ℕ => grain D S) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(7 / 8 : ℝ)) * S) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop |>.mul_const S
    refine h1.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun D hD => ?_)
    have hDp : (0 : ℝ) < D := by exact_mod_cast hD
    dsimp only [grain]; rw [bohr_latent_scale_exact hD, show -(7 / 8 : ℝ) = -7 / 8 by norm_num]
  have hch_all : ∀ᶠ D : ℕ in atTop, ∀ X : Fin D → ℝ, order lam X →
      ∀ p, |displaced lam b₀ vD D X p| ≤ chamber lam := by
    filter_upwards [hvD, eventually_ge_atTop (1 : ℕ),
      hgr_lim.eventually (Iic_mem_nhds (show (0 : ℝ) < min 1 ((chamber lam - wall lam) / 2) by
        exact lt_min zero_lt_one (div_pos (sub_pos.mpr (chamber_large hl)) two_pos)))] with D hD hD1 hgr X hX p
    exact shift_inside hD1 hS hD.2 (hgr.trans (min_le_left _ _)) hX (by linarith [hgr.trans (min_le_right _ _)]) p
  have hwind_unif : ∀ {D : ℕ}, 1 ≤ D → ∀ (X : Fin D → ℝ) x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ ∑' n, PW n * level lam n := fun {D} hD X x y hx hy => by
    have hDp : (0 : ℝ) < D := by exact_mod_cast hD
    rw [← winding_eq_source hl b₀ X hx hy, wind, abs_mul, abs_inv, abs_of_pos hDp]
    have hmaj (n : ℕ) : |windTerm lam (windingFactor lam b₀) x y n X| ≤ (D : ℝ) ^ (1 / 8 : ℝ) * (PW n * level lam n) := by
      unfold windTerm; rw [abs_mul]
      calc |windingFactor lam b₀ n x y| * |clipped lam n X|
          ≤ PW n * threshold lam D n := mul_le_mul ((hPW.bound n).size x hx y hy) (clip_bound hl n) (abs_nonneg _) (hPW.bound n).nn
        _ = (D : ℝ) ^ (1 / 8 : ℝ) * (PW n * level lam n) := by unfold threshold level; ring
    have hs := hPW.prices.mul_left ((D : ℝ) ^ (1 / 8 : ℝ))
    have hts : |∑' n, windTerm lam (windingFactor lam b₀) x y n X| ≤ (D : ℝ) ^ (1 / 8 : ℝ) * ∑' n, PW n * level lam n := by
      rw [← tsum_mul_left]; exact abs_tsum_le_of_bound hs hmaj
    have hpow : (D : ℝ)⁻¹ * (D : ℝ) ^ (1 / 8 : ℝ) ≤ 1 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hDp]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hD) (by norm_num)
    calc (D : ℝ)⁻¹ * |∑' n, _| ≤ (D : ℝ)⁻¹ * ((D : ℝ) ^ (1 / 8 : ℝ) * ∑' n, PW n * level lam n) :=
          mul_le_mul_of_nonneg_left hts (by positivity)
      _ = ((D : ℝ)⁻¹ * (D : ℝ) ^ (1 / 8 : ℝ)) * ∑' n, PW n * level lam n := by ring
      _ ≤ 1 * ∑' n, PW n * level lam n := mul_le_mul_of_nonneg_right hpow hSW
      _ = _ := one_mul _
  refine ⟨(∑' n, PW n * level lam n) + 1, by linarith, ?_, ?_⟩
  · filter_upwards [hch_all, eventually_ge_atTop (1 : ℕ)] with D hch hD1 X hX
    exact ⟨hch X hX, fun x y hx hy => (hwind_unif hD1 X x y hx hy).trans (by linarith)⟩
  · intro δ hδ0 hδlt
    let D' (n : ℕ) : ℕ := max 2 n
    have hD'eq : ∀ᶠ n in atTop, D' n = n := (eventually_ge_atTop 2).mono fun n hn => max_eq_right hn
    have hD'lim : Tendsto D' atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => hn.trans (le_max_right _ _)⟩
    obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt D' (fun _ => le_max_left 2 _) hD'lim
    have htail_small : ∀ᶠ D : ℕ in atTop, (2 * wall lam) * (2 * ((D : ℝ) * Real.exp (-(D : ℝ) ^ cRig))) ≤ (D : ℝ) ^ (-1 + δ) := by
      have ht := ward_rank_exponential_tail_tendsto hcRig (2 : ℝ) tendsto_id
      have ht' : Tendsto (fun D : ℕ => (4 * wall lam) * ((D : ℝ) ^ (2 : ℝ) * Real.exp (-(D : ℝ) ^ cRig))) atTop (𝓝 0) := by
        simpa using ht.const_mul (4 * wall lam)
      filter_upwards [ht'.eventually (Iic_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)] with D h1 hD1
      have hDp : (0 : ℝ) < D := by exact_mod_cast hD1
      have hle1 : (D : ℝ) ^ (-1 : ℝ) ≤ (D : ℝ) ^ (-1 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1) (by linarith)
      have hrew : (D : ℝ) = (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hDp]; norm_num
      calc (2 * wall lam) * (2 * ((D : ℝ) * Real.exp (-(D : ℝ) ^ cRig)))
          = (D : ℝ) ^ (-1 : ℝ) * ((4 * wall lam) * ((D : ℝ) ^ (2 : ℝ) * Real.exp (-(D : ℝ) ^ cRig))) := by
            have h1' : (2 * wall lam) * (2 * ((D : ℝ) * Real.exp (-(D : ℝ) ^ cRig))) =
                (D : ℝ) * (4 * wall lam * Real.exp (-(D : ℝ) ^ cRig)) := by ring
            conv_lhs => rw [h1']; arg 1; rw [hrew]
            ring
        _ ≤ (D : ℝ) ^ (-1 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (D : ℝ) ^ (-1 + δ) := by linarith
    let K_M : ℝ := 2 * (Real.sqrt 6 + 1)
    let C_δ : ℝ := max (K_M * (∑' n, PW n * level lam n)) (K_M * (∑' n, US n) + S ^ 2 + Real.sqrt 6) + 1
    have hKM_pos : 0 < K_M := by positivity
    have hCδ_pos : 0 < C_δ := by dsimp only [C_δ]; positivity
    have hrad_lim : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(2 / 3 : ℝ) + δ) + (K_M * (∑' n, US n) + S ^ 2) * (D : ℝ) ^ (-1 + δ))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(2 / 3 : ℝ) + δ)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 / 3 - δ)).comp tendsto_natCast_atTop_atTop).congr
          fun D => by dsimp; congr 1; ring
      have hb : Tendsto (fun D : ℕ => (D : ℝ) ^ (-1 + δ)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - δ)).comp tendsto_natCast_atTop_atTop).congr
          fun D => by dsimp; congr 1; ring
      simpa using ha.add (hb.const_mul (K_M * (∑' n, US n) + S ^ 2))
    refine ⟨C_δ, hCδ_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ), hvD, hTail, hD'eq, htail_small,
      hrad_lim.eventually (Iic_mem_nhds (sub_pos.mpr (band_inside hl)))] with D hD2 hD htail hDeq hts hrad X hX hXgood
    rw [hDeq] at htail
    have hD1 : 1 ≤ D := by omega
    have hDp : (0 : ℝ) < D := by exact_mod_cast hD1
    haveI : IsProbabilityMeasure (law lam D) := probability hl hD2
    let γ := classicalLocation hl (D := D)
    have hγ_ord : order lam γ := fun i => (raw_locations hl i).1.trans (band_inside hl).le
    let d2 (Y : Fin D → ℝ) : ℝ := Real.sqrt ((D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - γ i| ^ 2)
    have hd2_cont : Continuous d2 := Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_finset_sum _ fun i _ => ((continuous_apply i).sub continuous_const).abs.pow 2))
    have hd2_good : ∀ Y : Fin D → ℝ, Y ∉ rareParam hl δ D → d2 Y ≤ Real.sqrt 6 * (D : ℝ) ^ (-1 + δ) := fun Y hYg => by
      have hg := distance2_good_param hl hD1 hYg
      refine (Real.sqrt_le_sqrt hg).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((D : ℝ) ^ (-2 + 2 * δ)), ← Real.rpow_mul hDp.le]
      congr 2; ring
    have hd2_wall : ∀ Y : Fin D → ℝ, order lam Y → d2 Y ≤ 2 * wall lam := fun Y hY =>
      Real.sqrt_le_iff.mpr ⟨by linarith [wall_pos hl], by
        have hs : ∑ i : Fin D, |Y i - γ i| ^ 2 ≤ (D : ℝ) * (2 * wall lam) ^ 2 :=
          (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _)
            (show |Y i - γ i| ≤ 2 * wall lam from (abs_sub (Y i) (γ i)).trans (by linarith [hY i, hγ_ord i])) 2).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hDp.ne'])⟩
    have hrare_meas : MeasurableSet (rareParam hl δ D) := by
      rw [show rareParam hl δ D = ⋃ i : Fin D, {X : Fin D → ℝ | radiusParam δ i < |X i - classicalLocation hl i|} by
        ext X; simp [rareParam]]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_lt measurable_const (((measurable_pi_apply i).sub measurable_const).abs)
    have hd2_int_le : (∫ Y, d2 Y ∂law lam D) ≤ (Real.sqrt 6 + 1) * (D : ℝ) ^ (-1 + δ) := by
      let bd (Y : Fin D → ℝ) := (rareParam hl δ D).indicator (fun _ => 2 * wall lam) Y + Real.sqrt 6 * (D : ℝ) ^ (-1 + δ)
      have hbi : Integrable bd (law lam D) :=
        ((integrable_const _).indicator hrare_meas).add (integrable_const _)
      refine (integral_mono_ae (wall_int hl hD2 hd2_cont) hbi ((inside lam D).mono fun Y hY => ?_)).trans ?_
      · dsimp only [bd]; by_cases hr : Y ∈ rareParam hl δ D
        · rw [indicator_of_mem hr]; linarith [hd2_wall Y hY, show 0 ≤ Real.sqrt 6 * (D : ℝ) ^ (-1 + δ) by positivity]
        · rw [indicator_of_notMem hr, zero_add]; exact hd2_good Y hr
      · rw [integral_add ((integrable_const _).indicator hrare_meas) (integrable_const _),
          integral_indicator_const _ hrare_meas, smul_eq_mul, integral_const, probReal_univ, one_smul, mul_comm]
        have := mul_le_mul_of_nonneg_left htail (by linarith [wall_pos hl] : 0 ≤ 2 * wall lam)
        linarith
    have hclip_m (m : ℕ) : (D : ℝ)⁻¹ * |clipped lam m X| ≤ bohrWardModeClipPrice lam m * (K_M * (D : ℝ) ^ (-1 + δ)) := by
      have hsum_lip (Y : Fin D → ℝ) (hY : order lam Y) :
          |∑ i : Fin D, (bohrWardTraceMode lam m (Y i) - bohrWardTraceMode lam m (γ i))| ≤
            (D : ℝ) * bohrWardModeClipPrice lam m * d2 Y := by
        have h1 : |∑ i : Fin D, (bohrWardTraceMode lam m (Y i) - bohrWardTraceMode lam m (γ i))| ≤
            bohrWardModeClipPrice lam m * ∑ i : Fin D, |Y i - γ i| := by
          rw [Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => clip_lip m (Y i) (hY i) (γ i) (hγ_ord i))
        have hcs : ∑ i : Fin D, |Y i - γ i| ≤ (D : ℝ) * d2 Y := by
          have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun _ => (1 : ℝ)) (fun i => |Y i - γ i|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
          exact (Real.le_sqrt_of_sq_le hs).trans_eq (by
            dsimp only [d2]
            have hsq : Real.sqrt ((D : ℝ) * ∑ i : Fin D, |Y i - γ i| ^ 2) ^ 2 =
                ((D : ℝ) * Real.sqrt ((D : ℝ)⁻¹ * ∑ i : Fin D, |Y i - γ i| ^ 2)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hDp.ne']
            exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq)
        exact h1.trans ((mul_le_mul_of_nonneg_left hcs (clip_price_pos hl m).le).trans_eq (by ring))
      let g (Y : Fin D → ℝ) := ∑ i : Fin D, (bohrWardTraceMode lam m (Y i) - bohrWardTraceMode lam m (γ i))
      have hg_cont : Continuous g := continuous_finset_sum _ fun i _ =>
        ((trace_smooth m lam).continuous.comp (continuous_apply i)).sub continuous_const
      have hmode_eq : modes lam X m = g X - ∫ Y, g Y ∂law lam D := by
        rw [gap_center hl m hD2 X]
        let c0 := (∑ i : Fin D, bohrWardTraceMode lam m (γ i)) - (D : ℝ) * ∫ x, bohrWardTraceMode lam m x ∂(qLaw hl : Measure ℝ)
        have htg (Y : Fin D → ℝ) : traceGap hl Y m = g Y + c0 := by
          unfold traceGap delta sample g c0
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hDp.ne', one_mul, Finset.sum_sub_distrib]; ring
        simp_rw [htg]; rw [integral_add (wall_int hl hD2 hg_cont) (integrable_const _), integral_const, probReal_univ, one_smul]; ring
      have hint_g : |∫ Y, g Y ∂law lam D| ≤ (D : ℝ) * bohrWardModeClipPrice lam m * ((Real.sqrt 6 + 1) * (D : ℝ) ^ (-1 + δ)) := by
        calc |∫ Y, g Y ∂law lam D| ≤ ∫ Y, ‖g Y‖ ∂law lam D := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          _ ≤ ∫ Y, (D : ℝ) * bohrWardModeClipPrice lam m * d2 Y ∂law lam D :=
              integral_mono_ae (wall_int hl hD2 hg_cont).norm ((wall_int hl hD2 hd2_cont).const_mul _)
                ((inside lam D).mono fun Y hY => hsum_lip Y hY)
          _ = (D : ℝ) * bohrWardModeClipPrice lam m * ∫ Y, d2 Y ∂law lam D := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hd2_int_le (mul_nonneg hDp.le (clip_price_pos hl m).le)
      have hgx : |g X| ≤ (D : ℝ) * bohrWardModeClipPrice lam m * (Real.sqrt 6 * (D : ℝ) ^ (-1 + δ)) :=
        (hsum_lip X hX).trans (mul_le_mul_of_nonneg_left (hd2_good X hXgood) (mul_nonneg hDp.le (clip_price_pos hl m).le))
      have hcl : |clipped lam m X| ≤ |modes lam X m| :=
        abs_bohrScalarModeClip_le (by have := clip_price_pos hl m; unfold threshold; positivity)
      rw [hmode_eq] at hcl
      have hmb : |clipped lam m X| ≤ (D : ℝ) * bohrWardModeClipPrice lam m * (K_M * (D : ℝ) ^ (-1 + δ)) := by
        dsimp only [K_M]; have := abs_sub (g X) (∫ Y, g Y ∂law lam D)
        have hpos : 0 ≤ (D : ℝ) * bohrWardModeClipPrice lam m * (D : ℝ) ^ (-1 + δ) := by
          have := clip_price_pos hl m; positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_left hmb (by positivity)).trans_eq (by field_simp [hDp.ne'])
    have hlev_ge (m : ℕ) : bohrWardModeClipPrice lam m ≤ level lam m :=
      le_mul_of_one_le_left (clip_price_pos hl m).le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hwind_good : ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
        |wind lam (sourceImage lam b₀) X x y| ≤ (K_M * ∑' n, PW n * level lam n) * (D : ℝ) ^ (-1 + δ) := fun x y hx hy => by
      rw [← winding_eq_source hl b₀ X hx hy, wind, abs_mul, abs_inv, abs_of_pos hDp]
      have hmaj (n : ℕ) : |windTerm lam (windingFactor lam b₀) x y n X| ≤
          ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ))) * (PW n * level lam n) := by
        unfold windTerm; rw [abs_mul]
        have hcm := hclip_m n
        have hcm' : |clipped lam n X| ≤ (D : ℝ) * (level lam n * (K_M * (D : ℝ) ^ (-1 + δ))) := by
          have := mul_le_mul_of_nonneg_left hcm hDp.le
          rw [← mul_assoc, mul_inv_cancel₀ hDp.ne', one_mul] at this
          exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlev_ge n) (by positivity)) hDp.le)
        exact (mul_le_mul ((hPW.bound n).size x hx y hy) hcm' (abs_nonneg _) (hPW.bound n).nn).trans_eq (by ring)
      have hs := hPW.prices.mul_left ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ)))
      have hts : |∑' n, windTerm lam (windingFactor lam b₀) x y n X| ≤
          ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ))) * ∑' n, PW n * level lam n := by
        rw [← tsum_mul_left]; exact abs_tsum_le_of_bound hs hmaj
      exact (mul_le_mul_of_nonneg_left hts (by positivity)).trans_eq (by field_simp [hDp.ne'])
    have hshift_good : ∀ x, |x| ≤ wall lam → |shiftField lam b₀ X x| ≤ (K_M * ∑' n, US n) * (D : ℝ) ^ (-1 + δ) := fun x hx => by
      rw [field_eq, abs_mul, abs_inv, abs_of_pos hDp]
      have hmaj (n : ℕ) : |modeValue lam b₀ x n X| ≤ ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ))) * US n := by
        unfold modeValue; rw [abs_mul]
        have hcm := hclip_m n
        have hcm' : |clipped lam n X| ≤ (D : ℝ) * (level lam n * (K_M * (D : ℝ) ^ (-1 + δ))) := by
          have := mul_le_mul_of_nonneg_left hcm hDp.le
          rw [← mul_assoc, mul_inv_cancel₀ hDp.ne', one_mul] at this
          exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlev_ge n) (by positivity)) hDp.le)
        calc |amplitude lam b₀ x n| * |clipped lam n X|
            ≤ |amplitude lam b₀ x n| * ((D : ℝ) * (level lam n * (K_M * (D : ℝ) ^ (-1 + δ)))) :=
              mul_le_mul_of_nonneg_left hcm' (abs_nonneg _)
          _ = ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ))) * (|amplitude lam b₀ x n| * level lam n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hUS.2 n x hx) (by positivity)
      have hs := hUS.1.mul_left ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ)))
      have hts : |∑' n, modeValue lam b₀ x n X| ≤ ((D : ℝ) * (K_M * (D : ℝ) ^ (-1 + δ))) * ∑' n, US n := by
        rw [← tsum_mul_left]; exact abs_tsum_le_of_bound hs hmaj
      exact (mul_le_mul_of_nonneg_left hts (by positivity)).trans_eq (by field_simp [hDp.ne'])
    have hgr2 : grain D S ^ 2 ≤ S ^ 2 * (D : ℝ) ^ (-1 + δ) := by
      unfold grain; rw [bohr_latent_scale_exact hD1, mul_pow, ← Real.rpow_mul_natCast hDp.le]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1) (by push_cast; linarith))
        (sq_nonneg S)).trans_eq (mul_comm _ _)
    have hwx (p : Fin D) : |displaced lam b₀ vD D X p - X p| ≤ (K_M * ∑' n, US n + S ^ 2) * (D : ℝ) ^ (-1 + δ) := by
      have hdr := drift_residual hS hD.2 hX p
      have hsh := hshift_good (X p) (hX p)
      have htri := abs_add_le (displaced lam b₀ vD D X p - X p - shiftField lam b₀ X (X p)) (shiftField lam b₀ X (X p))
      rw [sub_add_cancel] at htri; linarith
    have hw_ord : order lam (displaced lam b₀ vD D X) := fun p => by
      have h1 : |X p - γ p| ≤ (D : ℝ) ^ (-(2 / 3 : ℝ) + δ) :=
        (le_of_not_gt fun hlt => hXgood ⟨p, hlt⟩).trans (radiusParam_le δ p)
      have h2 := (raw_locations hl p).1
      have hXle : |X p| ≤ |X p - γ p| + |γ p| := by simpa [sub_add_cancel] using abs_add_le (X p - γ p) (γ p)
      have hWle : |displaced lam b₀ vD D X p| ≤ |displaced lam b₀ vD D X p - X p| + |X p| := by
        simpa [sub_add_cancel] using abs_add_le (displaced lam b₀ vD D X p - X p) (X p)
      linarith [hwx p]
    have hw_d2 : Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |displaced lam b₀ vD D X p - γ p| ^ 2) ≤
        (K_M * ∑' n, US n + S ^ 2 + Real.sqrt 6) * (D : ℝ) ^ (-1 + δ) := by
      let A := (K_M * ∑' n, US n + S ^ 2) * (D : ℝ) ^ (-1 + δ)
      let B := Real.sqrt 6 * (D : ℝ) ^ (-1 + δ)
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsum : ∑ p : Fin D, |displaced lam b₀ vD D X p - γ p| ^ 2 ≤
          ∑ p : Fin D, (A ^ 2 + 2 * A * |X p - γ p| + |X p - γ p| ^ 2) := Finset.sum_le_sum fun p _ => by
        have ht : |displaced lam b₀ vD D X p - γ p| ≤ A + |X p - γ p| :=
          (abs_sub_le _ (X p) _).trans (add_le_add (hwx p) le_rfl)
        exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by ring)
      have hdx_cs : (D : ℝ)⁻¹ * ∑ p : Fin D, |X p - γ p| ≤ B := by
        have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun _ => (1 : ℝ)) (fun p => |X p - γ p|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
        have hsq : ((D : ℝ)⁻¹ * ∑ p : Fin D, |X p - γ p|) ^ 2 ≤ d2 X ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          calc (D : ℝ)⁻¹ ^ 2 * (∑ p, |X p - γ p|) ^ 2
              ≤ (D : ℝ)⁻¹ ^ 2 * ((D : ℝ) * ∑ p, |X p - γ p| ^ 2) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
            _ = (D : ℝ)⁻¹ * ∑ p, |X p - γ p| ^ 2 := by field_simp [hDp.ne']
        exact ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq).trans (hd2_good X hXgood)
      have hdx2 : (D : ℝ)⁻¹ * ∑ p : Fin D, |X p - γ p| ^ 2 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hd2_good X hXgood) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (D : ℝ)⁻¹)
      have hrhs : (D : ℝ)⁻¹ * ((D : ℝ) * A ^ 2 + 2 * A * ∑ p, |X p - γ p| + ∑ p, |X p - γ p| ^ 2) =
          A ^ 2 + 2 * A * ((D : ℝ)⁻¹ * ∑ p, |X p - γ p|) + (D : ℝ)⁻¹ * ∑ p, |X p - γ p| ^ 2 := by field_simp [hDp.ne']
      rw [hrhs] at hmul
      have hAB : (A + B) ^ 2 = ((K_M * ∑' n, US n + S ^ 2 + Real.sqrt 6) * (D : ℝ) ^ (-1 + δ)) ^ 2 := by
        dsimp only [A, B]; ring
      nlinarith
    refine ⟨hw_ord, hw_d2.trans ?_, fun x y hx hy => (hwind_good x y hx hy).trans ?_,
      fun x hx => (hshift_good x hx).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by dsimp only [C_δ]; linarith [le_max_right (K_M * ∑' n, PW n * level lam n) (K_M * ∑' n, US n + S ^ 2 + Real.sqrt 6)]) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by dsimp only [C_δ]; linarith [le_max_left (K_M * ∑' n, PW n * level lam n) (K_M * ∑' n, US n + S ^ 2 + Real.sqrt 6)]) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by dsimp only [C_δ]; linarith [le_max_right (K_M * ∑' n, PW n * level lam n) (K_M * ∑' n, US n + S ^ 2 + Real.sqrt 6), sq_nonneg S, Real.sqrt_nonneg 6]) (by positivity)

/-- Deterministic pair-amplitude scale factor `exp(P/(2 D²)) / √(1 + var/D²)`. -/
def pairAmpScale {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (w : Fin D → ℝ) (p q : Fin D) : ℝ :=
  Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) *
    (Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2))⁻¹

/-- Deterministic part of `pairAmp`: `pairAmpScale * (1 + wind)`. -/
def pairAmpDet {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (X w : Fin D → ℝ) (p q : Fin D) : ℝ :=
  pairAmpScale hl h₀ P w p q * (1 + wind lam (sourceImage lam b₀) X (w p) (w q))

theorem pairAmp_eq_det_add {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {D : ℕ} (X w : Fin D → ℝ) (Z_pair : Fin D × Fin D → ℝ) (p q : Fin D) :
    pairAmp hl h₀ P X w Z_pair p q =
      pairAmpDet hl h₀ P X w p q +
        (pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹) * sampleField hl h₀ (nativeLocations w) Z_pair (p, q) := by
  unfold pairAmp pairAmpDet pairAmpScale; ring

/-- Uniform scale bound `|pairAmpScale| ≤ 2` and `|pairAmpScale - 1| ≤ C_s D^{-7/4}` on the chamber box. -/
theorem pairAmpScale_bounds {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hP : PairGrowth (chamber lam) P) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ᶠ D : ℕ in atTop, ∀ (w : Fin D → ℝ), (∀ p, |w p| ≤ chamber lam) →
      ∀ p q : Fin D,
        |pairAmpScale hl h₀ P w p q| ≤ 2 ∧
        |pairAmpScale hl h₀ P w p q - 1| ≤ C_s * (D : ℝ) ^ (-(7 / 4 : ℝ)) := by
  let V := varianceBill hl b₀
  have hV_nn : 0 ≤ V := le_trans (NNReal.coe_nonneg _)
    (sample_variance_price hl h₀ (fun _ : Unit => (0, 0)) ())
  refine ⟨2 + V + 1, by positivity, ?_⟩
  filter_upwards [hP.at_head, eventually_ge_atTop (1 : ℕ)] with D hPD hD1 w hw p q
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD1
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have ha : |P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)| ≤ (1 / 2 : ℝ) * (D : ℝ) ^ (-(7 / 4 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (D : ℝ) ^ 2)]
    refine (div_le_div_of_nonneg_right (hPD _ (hw p) _ (hw q)) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_neg hDp.le]
    have : (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (-(2 : ℝ)) = (D : ℝ) ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hDp]; congr 1; norm_num
    push_cast; linear_combination (2 : ℝ)⁻¹ * this
  have ha1 : |P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)| ≤ 1 :=
    ha.trans (by nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hDge1 (by norm_num : -(7 / 4 : ℝ) ≤ 0)])
  have hexp_sub : |Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) - 1| ≤
      2 * (D : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have h1 := Real.abs_exp_sub_one_le (x := P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) ha1
    linarith [mul_le_mul_of_nonneg_left ha zero_le_two, show (0 : ℝ) ≤ (D : ℝ) ^ (-(7 / 4 : ℝ)) by positivity]
  let t := (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_le : t ≤ V * (D : ℝ) ^ (-(7 / 4 : ℝ)) := by
    calc t ≤ V / (D : ℝ) ^ 2 := div_le_div_of_nonneg_right (sample_variance_price hl h₀ _ _) (sq_nonneg _)
      _ = V * (D : ℝ) ^ (-(2 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg hDp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ V * (D : ℝ) ^ (-(7 / 4 : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hDge1 (by norm_num)) hV_nn
  have hsq_ge : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have hinv_le : (Real.sqrt (1 + t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge
  have hinv_sub : |(Real.sqrt (1 + t))⁻¹ - 1| ≤ t := by
    have h0 : (Real.sqrt (1 + t))⁻¹ ≤ 1 := hinv_le
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hsq_le : Real.sqrt (1 + t) ≤ 1 + t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h1 : 1 - (Real.sqrt (1 + t))⁻¹ = (Real.sqrt (1 + t) - 1) / Real.sqrt (1 + t) := by
      field_simp [(zero_lt_one.trans_le hsq_ge).ne']
    rw [h1]; exact (div_le_self (by linarith) hsq_ge).trans (by linarith)
  constructor
  · unfold pairAmpScale
    rw [abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (zero_lt_one.trans_le hsq_ge)))]
    have ha_half : |P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)| ≤ 1 / 2 :=
      ha.trans (by nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hDge1 (by norm_num : -(7 / 4 : ℝ) ≤ 0)])
    have he2 : Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) ≤ 2 := by
      have h1 := Real.abs_exp_sub_one_le (x := P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) ha1
      linarith [(le_abs_self _).trans h1]
    exact (mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le).trans (by linarith)
  · unfold pairAmpScale
    have hsp : Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) * (Real.sqrt (1 + t))⁻¹ - 1 =
        (Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) - 1) * (Real.sqrt (1 + t))⁻¹ +
        ((Real.sqrt (1 + t))⁻¹ - 1) := by ring
    change |Real.exp _ * (Real.sqrt (1 + t))⁻¹ - 1| ≤ _
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hsq_ge))]
    have hm := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg (Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) - 1))
    nlinarith [Real.rpow_pos_of_pos hDp (-(7 / 4 : ℝ))]

/-- Unconditional Haar bound on the discarded diagonal of `blockFrameConj sl V Q` (zero fibre-size floor needed!). -/
theorem expected_frobSq_diag_blockFrameConj_le {D : ℕ} (hD : 0 < D)
    {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
    (Q : Matrix (Fin D) (Fin D) ℂ) {M : ℝ} (hcore : Joint.Core (asBlocks sl Q) (D : ℝ) M) :
    (∫ V, frobSq (Matrix.diagonal (Matrix.diag (blockFrameConj sl V Q))) ∂Joint.joint (FibreOf sl)) ≤ 1 := by
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf sl)) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hterm (V : Joint.Frames (FibreOf sl)) :
      frobSq (Matrix.diagonal (Matrix.diag (blockFrameConj sl V Q))) =
        ∑ i : Fin D, ‖blockFrameConj sl V Q i i‖ ^ 2 := by
    unfold frobSq Matrix.diag; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (by simp)]
    simp
  have hcont_i (i : Fin D) : Continuous (fun V : Joint.Frames (FibreOf sl) => ‖blockFrameConj sl V Q i i‖ ^ 2) := by
    simp_rw [blockFrameConj_diag_eq]
    have hV : Continuous (fun V : Joint.Frames (FibreOf sl) => (V (sl i)).val) :=
      continuous_subtype_val.comp (continuous_apply (sl i))
    exact (Continuous.matrix_elem ((hV.mul continuous_const).mul hV.star) ⟨i, rfl⟩ ⟨i, rfl⟩).norm.pow 2
  haveI : CompactSpace (Joint.Frames (FibreOf sl)) := Pi.compactSpace
  simp_rw [hterm]
  rw [integral_finset_sum _ fun i _ => (hcont_i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hi_le (i : Fin D) : (∫ V, ‖blockFrameConj sl V Q i i‖ ^ 2 ∂Joint.joint (FibreOf sl)) ≤ (D : ℝ)⁻¹ := by
    let u := sl i
    let B := Joint.rows (asBlocks sl Q) u u
    have hci : Continuous (fun W : Joint.U (FibreOf sl u) => Complex.normSq ((W.val * B * W.valᴴ) ⟨i, rfl⟩ ⟨i, rfl⟩)) :=
      Complex.continuous_normSq.comp (Continuous.matrix_elem
        ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star) (⟨i, rfl⟩ : FibreOf sl u) (⟨i, rfl⟩ : FibreOf sl u))
    have hrew : (∫ V, ‖blockFrameConj sl V Q i i‖ ^ 2 ∂Joint.joint (FibreOf sl)) =
        ∫ V, (fun W : Joint.U (FibreOf sl u) => Complex.normSq ((W.val * B * W.valᴴ) ⟨i, rfl⟩ ⟨i, rfl⟩)) (V u)
          ∂Joint.joint (FibreOf sl) :=
      integral_congr_ae (ae_of_all _ fun V => by dsimp only [u, B]; rw [blockFrameConj_diag_eq, Complex.normSq_eq_norm_sq])
    rw [hrew, Joint.projected (E := FibreOf sl) (u := u) hci, Joint.expected_diagonal ⟨i, rfl⟩ B (hcore.center u),
      show B = Joint.rows (asBlocks sl Q) u u from rfl, hcore.masses u ⟨i, rfl⟩ u, if_pos rfl]
    have hn : (1 : ℝ) ≤ Joint.size (FibreOf sl u) := by
      unfold Joint.size; exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨i, rfl⟩ : FibreOf sl u)⟩
    have hnp : 0 < Joint.size (FibreOf sl u) := by linarith
    have hn1 : 0 < Joint.size (FibreOf sl u) + 1 := by linarith
    have hfac : Joint.size (FibreOf sl u) * Joint.size (FibreOf sl u) - 1 =
        (Joint.size (FibreOf sl u) - 1) * (Joint.size (FibreOf sl u) + 1) := by ring
    rw [hfac, div_div, mul_comm (D : ℝ) _, div_le_iff₀ (mul_pos (mul_pos hnp hn1) hDpos)]
    have : Joint.size (FibreOf sl u) * (Joint.size (FibreOf sl u) + 1) * (D : ℝ) * (D : ℝ)⁻¹ =
        Joint.size (FibreOf sl u) * (Joint.size (FibreOf sl u) + 1) := by field_simp [hDpos.ne']
    linarith
  exact (Finset.sum_le_sum fun i _ => hi_le i).trans_eq (by simp [Finset.sum_const, mul_inv_cancel₀ hDpos.ne'])

theorem blockFrameConj_diag_zero_of_diag_block_zero {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) (V : Joint.Frames (FibreOf sl)) (Q : Matrix (Fin D) (Fin D) ℂ)
    (h0 : ∀ u i j, Joint.rows (asBlocks sl Q) u u i j = 0) :
    offDiagMat (blockFrameConj sl V Q) = blockFrameConj sl V Q := by
  ext p q; unfold offDiagMat; split_ifs with hpq
  · subst hpq; rw [blockFrameConj_diag_eq]
    have hB : Joint.rows (asBlocks sl Q) (sl p) (sl p) = 0 := Matrix.ext fun i j => h0 (sl p) i j
    simp [hB]
  · rfl

theorem chartBlocksDeriv_diag_block_zero {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (sl : Fin D → C) {s h : ℕ} (R : ℝ)
    (Q : Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, FibreOf sl u) (Σ u, FibreOf sl u) ℂ)
    (ξ η ζ : HsHead s h) (u : C) (i j : FibreOf sl u) :
    Joint.rows (asBlocks sl (unblocks sl (chartBlocksDeriv1 (FibreOf sl) R Q Z ξ η))) u u i j = 0 ∧
    Joint.rows (asBlocks sl (unblocks sl (chartBlocksDeriv2 (FibreOf sl) R Q Z ξ ζ η))) u u i j = 0 := by
  constructor <;>
    simp [Joint.rows, asBlocks, unblocks, chartBlocksDeriv1, chartBlocksDeriv2, schurMul,
      chartAlphaDeriv1, chartAlphaDeriv2, chartBetaDeriv1, chartBetaDeriv2, chartBeta]

/-- Tuple-level field (Gaussian + connectivity) and single-anchor `γ` elimination, plus the crude `D³`
chamber-box integrability bound and the `polyWallR` good-event bound. -/
theorem full_field_and_anchor_tuple_elim {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (s : ℕ)
    (P : ℕ → ℝ → ℝ → ℝ) (C_s C_all : ℝ) (hCs : 0 < C_s) (hCall : 0 < C_all) :
    ∃ C_g C_ch C_good : ℝ, 0 < C_g ∧ 0 < C_ch ∧ 0 < C_good ∧
      ∀ {D : ℕ} (hD : 0 < D) (h : ℕ) {C : Type*} [Fintype C] [DecidableEq C] (sl : Fin D → C)
        (X w : Fin D → ℝ),
        (∀ p, |w p| ≤ chamber lam) →
        (∀ p q, |pairAmpScale hl h₀ P w p q| ≤ 2) →
        (∀ p q, |pairAmpScale hl h₀ P w p q - 1| ≤ C_s * (D : ℝ) ^ (-(7 / 4 : ℝ))) →
        (∀ p q, |wind lam (sourceImage lam b₀) X (w p) (w q)| ≤ C_all) →
        ∃ maj0 : FieldSpace D → ℝ,
          Integrable maj0 (fieldMeasure D) ∧ (∀ fld, 0 ≤ maj0 fld) ∧
          (∫ fld, maj0 fld ∂fieldMeasure D) ≤
            C_ch * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) ∧
          ∀ (V : Joint.Frames (FibreOf sl))
            (M : Fin 4 → Matrix (Fin D) (Fin D) ℂ) (c : Fin 4 → Bool) (r : Fin 4 → ℝ),
            (∀ k, 0 ≤ r k) → (∀ k, ‖M k‖ ≤ r k) → (∀ k, c k = true → 1 ≤ r k) →
            let T (fld : FieldSpace D) (k : Fin 4) : Matrix (Fin D) (Fin D) ℂ :=
              fullPhysLin hl h₀ P sl X w V fld.1 (M k) +
                if c k then fullPhysConst hl h₀ hD w fld.2.1 fld.2.2 else 0
            let fn (fld : FieldSpace D) : HsHead s h := polyFourCycleObs4 lam w s h (T fld 0) (T fld 1) (T fld 2) (T fld 3)
            Integrable fn (fieldMeasure D) ∧
            (∀ fld : FieldSpace D, |fld.2.2| ≤ 2 → ‖fn fld‖ ≤ maj0 fld * (r 0 * r 1 * r 2 * r 3)) ∧
        ‖∫ fld, fn fld ∂fieldMeasure D‖ ≤
          C_ch * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) * (r 0 * r 1 * r 2 * r 3) ∧
        ∀ {ε_w d_w : ℝ}, 0 ≤ ε_w → 0 ≤ d_w →
          order lam w →
          (∀ p q, |wind lam (sourceImage lam b₀) X (w p) (w q)| ≤ ε_w) →
          Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |w p - classicalLocation hl p| ^ 2) ≤ d_w →
          (C_s * (D : ℝ) ^ (-(7 / 4 : ℝ)) + 2 * ε_w) * Real.sqrt (D : ℝ) ≤ 1 →
          ‖∫ fld, fn fld ∂fieldMeasure D‖ ≤
            C_good * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (r 0 * r 1 * r 2 * r 3) ∧
          ‖(∫ fld, fn fld ∂fieldMeasure D) -
              rawFourCycleObs4 lam (classicalLocation hl) s h
                (offDiagMat (blockFrameConj sl V (M 0))) (offDiagMat (blockFrameConj sl V (M 1)))
                (offDiagMat (blockFrameConj sl V (M 2))) (offDiagMat (blockFrameConj sl V (M 3)))‖ ≤
            C_g * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) *
              ((D : ℝ)⁻¹ + ε_w + d_w) * (r 0 * r 1 * r 2 * r 3) := by
  obtain ⟨c_G, hcG, hGfl⟩ := nativeGKernel_chamber_floor hl
  obtain ⟨M_G, hMG, hGbd⟩ := nativeGKernel_chamber_bound hl
  obtain ⟨C_d2, C_d4, hCd2, hCd4, hdiag_mom⟩ := frobSq_fullDiagMat_moments hl h₀
  obtain ⟨c_d, hcd, hdfl⟩ := diagCellMass_floor hl
  obtain ⟨C_pw, hCpw, hlift⟩ := polyFourCycleObs4_of_rankOne_bound hl s
  obtain ⟨C_cl, hCcl, hcl_sub⟩ := polyFourCycleObs4_sub_raw_le hl s
  obtain ⟨C_raw, C_lip, hCraw, hClip, hraw_bd, hraw_lip⟩ := rawFourCycleObs4_wall_bounds hl s
  let Vb := varianceBill hl b₀
  have hVb_nn : 0 ≤ Vb := le_trans (NNReal.coe_nonneg _)
    (sample_variance_price hl h₀ (fun _ : Unit => (0, 0)) ())
  let Kd := SoftClock.diagCap lam b₀ / c_d
  have hKd_nn : 0 ≤ Kd := div_nonneg (SoftClock.diagCap_nn lam b₀) hcd.le
  let C_q : ℝ := (canonicalHeatPochhammer lam ^ 3)⁻¹
  have hCq_pos : 0 < C_q := by have := (canonical_heat_pochhammer_range lam hl).1; positivity
  let E_base : ℝ := 2 * (1 + C_all) + 2 / c_G + 1
  have hEb_pos : 0 < E_base := by positivity
  let K_m4 : ℝ := 27 * (E_base ^ 4 + 3 * (2 ^ 4 * Vb ^ 2) + 3 * Kd ^ 2) + 1
  have hKm4_pos : 0 < K_m4 := by positivity
  let C_ch : ℝ := M_G ^ 4 * C_q ^ 4 * K_m4 + 1
  let K₂ : ℝ := 2 * (16 * Vb) + 2 * C_d2
  let K₄ : ℝ := 8 * (768 * Vb ^ 2) + 8 * C_d4
  let R_a : ℝ := 4 + 2 / c_G
  obtain ⟨C_ge, hCge, hgauss⟩ := polyFourCycleObs4_gauss_elim hl s
  let C_good : ℝ := C_ge * (K₂ + K₄) * R_a ^ 4 + C_pw * R_a ^ 4 + 1
  let C_g : ℝ := C_ge * (K₂ + K₄) * R_a ^ 4 + 4 * C_pw * R_a ^ 3 * (2 * (C_s + 2) + 2 / c_G) + 16 * (C_cl + C_lip) + 1
  refine ⟨C_g, C_ch, C_good, by positivity, by positivity, by positivity, ?_⟩
  intro D hD h C _ _ sl X w hw hsc_le hsc_sub hwind_all
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := SoftClock.iid_prob
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := SoftClock.iid_prob
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  have hDp : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hG_w : ∀ p q, c_G ≤ nativeGKernel lam (w p) (w q) := fun p q => hGfl _ _ (hw p) (hw q)
  -- Uniform entrywise 4th-moment integrable majorant (independent of `V, M, c, r, ξ, η`)
  let sf (p q : Fin D) (fld : FieldSpace D) := |sampleField hl h₀ (nativeLocations w) fld.1 (p, q)|
  let sd (p : Fin D) (fld : FieldSpace D) := |SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) fld.2.1 p| / Real.sqrt c_d
  let M4 (fld : FieldSpace D) (p q : Fin D) : ℝ := 27 * (E_base ^ 4 + 16 * sf p q fld ^ 4 + sd p fld ^ 4)
  have hM4_int (p q : Fin D) : Integrable (fun fld => M4 fld p q) (fieldMeasure D) ∧
      (∫ fld, M4 fld p q ∂fieldMeasure D) ≤ K_m4 := by
    have hsf_m := draw_moments_le (sampleVector hl h₀ (nativeLocations w)) (p, q)
      (by simpa [sampleVariance] using sample_variance_price hl h₀ (nativeLocations w) (p, q))
    have hsd_m := draw_moments_le (SoftClock.diagonalVector hl h₀ hD) p (SoftClock.diagonal_le hl h₀ hD p)
    have hmp1 : MeasurePreserving Prod.fst (fieldMeasure D) (SoftClock.iid (Fin D × Fin D)) := by
      unfold fieldMeasure; exact MeasureTheory.measurePreserving_fst
    have hmp2 : MeasurePreserving (fun fld : FieldSpace D => fld.2.1) (fieldMeasure D) (SoftClock.iid (Fin D)) := by
      unfold fieldMeasure; exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
    have hsf4_eq : (fun fld : FieldSpace D => sf p q fld ^ 4) =
        (fun z => SoftClock.draw (sampleVector hl h₀ (nativeLocations w)) z (p, q) ^ 4) ∘ Prod.fst := by
      funext fld; dsimp only [sf, sampleField, Function.comp_apply]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hsd4_eq : (fun fld : FieldSpace D => sd p fld ^ 4) =
        (fun z => c_d⁻¹ ^ 2 * SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) z p ^ 4) ∘ (fun fld => fld.2.1) := by
      funext fld; dsimp only [sd, Function.comp_apply]
      rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs, Real.sq_sqrt hcd.le]; ring
    have hi_sf : Integrable (fun fld => sf p q fld ^ 4) (fieldMeasure D) := hsf4_eq ▸ mp_integrable (g := Prod.fst) (f := fun z => SoftClock.draw (sampleVector hl h₀ (nativeLocations w)) z (p, q) ^ 4) hmp1 hsf_m.2.1
    have hi_sd : Integrable (fun fld => sd p fld ^ 4) (fieldMeasure D) := hsd4_eq ▸ mp_integrable (g := fun fld : FieldSpace D => fld.2.1) (f := fun z => c_d⁻¹ ^ 2 * SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) z p ^ 4) hmp2 (hsd_m.2.1.const_mul _)
    have hsf_le : (∫ fld, sf p q fld ^ 4 ∂fieldMeasure D) ≤ 3 * Vb ^ 2 := by
      have h1 : (∫ fld, sf p q fld ^ 4 ∂fieldMeasure D) =
          ∫ z, SoftClock.draw (sampleVector hl h₀ (nativeLocations w)) z (p, q) ^ 4 ∂SoftClock.iid (Fin D × Fin D) := by
        rw [fieldMeasure, MeasureTheory.integral_prod _ hi_sf]
        simp_rw [show ∀ a b, sf p q (a, b) ^ 4 = SoftClock.draw (sampleVector hl h₀ (nativeLocations w)) a (p, q) ^ 4 from
          fun a b => by simpa [Function.comp_apply] using congrFun hsf4_eq (a, b)]
        simp [integral_const, probReal_univ]
      exact h1.trans_le hsf_m.2.2.2
    have hsd_le : (∫ fld, sd p fld ^ 4 ∂fieldMeasure D) ≤ 3 * Kd ^ 2 := by
      have h1 : (∫ fld, sd p fld ^ 4 ∂fieldMeasure D) =
          c_d⁻¹ ^ 2 * ∫ z, SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) z p ^ 4 ∂SoftClock.iid (Fin D) := by
        rw [fieldMeasure, MeasureTheory.integral_prod _ hi_sd]
        simp_rw [show ∀ a (b : (Fin D → ℝ) × ℝ), sd p (a, b) ^ 4 = c_d⁻¹ ^ 2 * SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) b.1 p ^ 4 from
          fun a b => by simpa [Function.comp_apply] using congrFun hsd4_eq (a, b)]
        rw [integral_const, probReal_univ, one_smul, integral_const_mul, MeasureTheory.integral_prod _ (show Integrable (fun b : (Fin D → ℝ) × ℝ => SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) b.1 p ^ 4) _ from mp_integrable (g := Prod.fst) (f := fun z => SoftClock.draw (SoftClock.diagonalVector hl h₀ hD) z p ^ 4) MeasureTheory.measurePreserving_fst hsd_m.2.1)]
        simp [integral_const, probReal_univ]
      rw [h1]; exact (mul_le_mul_of_nonneg_left hsd_m.2.2.2 (sq_nonneg _)).trans_eq (by dsimp only [Kd]; ring)
    have hi_a : Integrable (fun fld => E_base ^ 4 + 16 * sf p q fld ^ 4) (fieldMeasure D) :=
      (integrable_const _).add (hi_sf.const_mul 16)
    refine ⟨(hi_a.add hi_sd).const_mul 27, ?_⟩
    simp only [M4]; rw [integral_const_mul, integral_add hi_a hi_sd, integral_add (integrable_const _) (hi_sf.const_mul 16),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    dsimp only [K_m4]; linarith
  have hae_ζ : ∀ᵐ fld : FieldSpace D ∂fieldMeasure D, |fld.2.2| ≤ 2 := by
    have hmp : MeasurePreserving (fun fld : FieldSpace D => fld.2.2) (fieldMeasure D) softBohrUniform := by
      unfold fieldMeasure; exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
    exact (hmp.quasiMeasurePreserving.ae softBohrUniform_ae_mem_Icc).mono fun fld hf =>
      abs_le.mpr ⟨by linarith [hf.1], hf.2⟩
  let B_poly : ℝ := M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4
  have hchR_nn : 0 ≤ chamberChebR lam := zero_le_one.trans (chamberChebR_ge_one hl)
  let q4 (a b u e : Fin D) (fld : FieldSpace D) : ℝ := (1 / 4 : ℝ) * (M4 fld b a + M4 fld u b + M4 fld e u + M4 fld a e)
  have hq4_int (a b u e : Fin D) : Integrable (q4 a b u e) (fieldMeasure D) :=
    ((((hM4_int b a).1.add (hM4_int u b).1).add (hM4_int e u).1).add (hM4_int a e).1).const_mul _
  let maj0 (fld : FieldSpace D) : ℝ := ((h : ℝ) + 1) ^ (4 * s + 4) * ((D : ℝ)⁻¹ * B_poly *
      ∑ a : Fin D, ∑ b : Fin D, ∑ u : Fin D, ∑ e : Fin D, q4 a b u e fld)
  have hmaj0_int : Integrable maj0 (fieldMeasure D) :=
    ((integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun u _ =>
      integrable_finset_sum _ fun e _ => hq4_int a b u e).const_mul _).const_mul _
  have hmaj0_nn : ∀ fld, 0 ≤ maj0 fld := fun fld => by
    dsimp only [maj0, q4, M4, B_poly, sf, sd]; positivity
  have hmaj0_le : (∫ fld, maj0 fld ∂fieldMeasure D) ≤
      C_ch * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) := by
    have hint_4 (a b u e : Fin D) : (∫ fld, q4 a b u e fld ∂fieldMeasure D) ≤ K_m4 := by
      have i12 : Integrable (fun fld => M4 fld b a + M4 fld u b) (fieldMeasure D) := (hM4_int b a).1.add (hM4_int u b).1
      have i123 : Integrable (fun fld => M4 fld b a + M4 fld u b + M4 fld e u) (fieldMeasure D) := i12.add (hM4_int e u).1
      dsimp only [q4]; rw [integral_const_mul, integral_add i123 (hM4_int a e).1, integral_add i12 (hM4_int e u).1,
        integral_add (hM4_int b a).1 (hM4_int u b).1]
      linarith [(hM4_int b a).2, (hM4_int u b).2, (hM4_int e u).2, (hM4_int a e).2]
    have hsum_eq : (∫ fld, ∑ a : Fin D, ∑ b : Fin D, ∑ u : Fin D, ∑ e : Fin D, q4 a b u e fld ∂fieldMeasure D) =
        ∑ a : Fin D, ∑ b : Fin D, ∑ u : Fin D, ∑ e : Fin D, ∫ fld, q4 a b u e fld ∂fieldMeasure D := by
      rw [integral_finset_sum _ fun a _ => show Integrable (fun fld => ∑ b, ∑ u, ∑ e, q4 a b u e fld) _ from
        integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun e _ => hq4_int a b u e]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finset_sum _ fun b _ => show Integrable (fun fld => ∑ u, ∑ e, q4 a b u e fld) _ from
        integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun e _ => hq4_int a b u e]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finset_sum _ fun u _ => show Integrable (fun fld => ∑ e, q4 a b u e fld) _ from
        integrable_finset_sum _ fun e _ => hq4_int a b u e]
      exact Finset.sum_congr rfl fun u _ => integral_finset_sum _ fun e _ => hq4_int a b u e
    have hsum_le : (∫ fld, ∑ a : Fin D, ∑ b : Fin D, ∑ u : Fin D, ∑ e : Fin D, q4 a b u e fld ∂fieldMeasure D) ≤ (D : ℝ) ^ 4 * K_m4 :=
      hsum_eq.trans_le ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun e _ => hint_4 a b u e).trans_eq (by simp [Finset.sum_const]; ring))
    dsimp only [maj0]; rw [integral_const_mul, integral_const_mul]
    have hBp_nn : 0 ≤ B_poly := by dsimp only [B_poly]; positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (inv_nonneg.mpr hDp.le) hBp_nn)) (show 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 4) by positivity)
    refine hmul.trans ?_
    dsimp only [B_poly, C_ch]
    have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) * ((D : ℝ)⁻¹ * (M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4) * ((D : ℝ) ^ 4 * K_m4)) =
        (M_G ^ 4 * C_q ^ 4 * K_m4) * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) := by
      have h1 : (D : ℝ)⁻¹ * (D : ℝ) ^ 4 = (D : ℝ) ^ 3 := by field_simp [hDp.ne']
      have h2 : ((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 4 = ((h : ℝ) + 1) ^ (4 * s + 8) := by rw [← pow_add]
      have h3 : (chamberChebR lam ^ h) ^ 4 = chamberChebR lam ^ (4 * h) := by rw [← pow_mul, mul_comm]
      calc _ = (M_G ^ 4 * C_q ^ 4 * K_m4) * ((D : ℝ)⁻¹ * (D : ℝ) ^ 4) * (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 4) * (chamberChebR lam ^ h) ^ 4 := by ring
        _ = _ := by rw [h1, h2, h3]
    rw [hrew]; gcongr; linarith
  refine ⟨maj0, hmaj0_int, hmaj0_nn, hmaj0_le, ?_⟩
  intro V M c r hr_nn hM_le hcr_1 T fn
  have hOM_le (k : Fin 4) : ‖offDiagMat (blockFrameConj sl V (M k))‖ ≤ 2 * r k :=
    (norm_offDiagMat_le _).trans (by rw [blockFrameConj_norm]; linarith [hM_le k])
  have hOM_ent (k : Fin 4) (p q : Fin D) : ‖offDiagMat (blockFrameConj sl V (M k)) p q‖ ≤ r k := by
    unfold offDiagMat; split_ifs
    · simp [hr_nn k]
    · exact (opNorm_entry_le _ p q).trans (by rw [blockFrameConj_norm]; exact hM_le k)
  have hcont_fn : Continuous fn := by
    let proj : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h := LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun a u => by ext1; ext1; exact map_smul (hermCyclicProj h) a u }
    refine proj.continuous.comp (continuous_pi fun m => continuous_const.mul
      (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun e _ => ?_))
    have hcT (k : Fin 4) (p q : Fin D) : Continuous (fun fld : FieldSpace D => T fld k p q) := by
      have h1 : Continuous (fun fld : FieldSpace D => fullPhysLin hl h₀ P sl X w V fld.1 (M k) p q) := by
        unfold fullPhysLin pairAmp sampleField SoftClock.draw
        refine (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.add
          ((continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_fst)).div_const _)))).mul continuous_const
      cases hck : c k with
      | false => simpa [T, hck] using h1
      | true =>
        have h2 : Continuous (fun fld : FieldSpace D => fullPhysConst hl h₀ hD w fld.2.1 fld.2.2 p q) := by
          unfold fullPhysConst fullDiagMat Matrix.diagonal SoftClock.draw
          refine Continuous.add ?_ ?_
          · by_cases hpq : p = q
            · simp only [Matrix.of_apply, hpq, ↓reduceIte]
              exact Complex.continuous_ofReal.comp ((continuous_finset_sum _ fun i _ =>
                continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).div_const _)
            · simp only [Matrix.of_apply, hpq, ↓reduceIte]; exact continuous_const
          · by_cases hpq : p = q
            · simp only [hpq, ↓reduceIte]; exact continuous_const
            · simp only [hpq, ↓reduceIte]
              exact Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_snd.comp continuous_snd)).div_const _)
        simpa [T, hck] using h1.add h2
    exact (((continuous_const.mul (hcT 0 b a)).mul (hcT 1 u b)).mul (hcT 2 e u)).mul (hcT 3 a e)
  have hT_ent (fld : FieldSpace D) (hζ : |fld.2.2| ≤ 2) (k : Fin 4) (p q : Fin D) :
      ‖T fld k p q‖ ^ 4 ≤ M4 fld p q * r k ^ 4 := by
    have h1 : ‖fullPhysLin hl h₀ P sl X w V fld.1 (M k) p q‖ ≤ (2 * (1 + C_all) + 2 * sf p q fld) * r k := by
      unfold fullPhysLin; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pairAmp_eq_det_add]
      have hdet : |pairAmpDet hl h₀ P X w p q| ≤ 2 * (1 + C_all) := by
        unfold pairAmpDet; rw [abs_mul]
        exact mul_le_mul (hsc_le p q) ((abs_add_le _ _).trans (by rw [abs_one]; linarith [hwind_all p q])) (abs_nonneg _) zero_le_two
      have hst : |pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹ * sampleField hl h₀ (nativeLocations w) fld.1 (p, q)| ≤ 2 * sf p q fld := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hDp]
        have hi : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDge1
        calc |pairAmpScale hl h₀ P w p q| * (D : ℝ)⁻¹ * sf p q fld ≤ 2 * 1 * sf p q fld := by gcongr; exact hsc_le p q
          _ = _ := by ring
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hdet hst)) (hOM_ent k p q) (norm_nonneg _) (by positivity)
    have h2 : ‖if c k then fullPhysConst hl h₀ hD w fld.2.1 fld.2.2 p q else 0‖ ≤ (sd p fld + 2 / c_G) * r k := by
      cases hck : c k with
      | false => simp; exact mul_nonneg (by positivity) (hr_nn k)
      | true =>
        simp only [↓reduceIte]; unfold fullPhysConst
        have hd : ‖fullDiagMat hl h₀ hD fld.2.1 p q‖ ≤ sd p fld := by
          unfold fullDiagMat; simp only [Matrix.diagonal_apply]; split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hDp (hcd.trans_le (hdfl hD p))))]
            exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hcd) (Real.sqrt_le_sqrt (by nlinarith [hdfl hD p, hcd]))
          · simp; positivity
        have hc' : ‖connMat (lam := lam) w fld.2.2 p q‖ ≤ 2 / c_G :=
          (opNorm_entry_le _ p q).trans ((norm_connMat_le hD hcG hG_w hζ).trans
            (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))))
        exact ((norm_add_le _ _).trans (add_le_add hd hc')).trans (le_mul_of_one_le_right (by positivity) (hcr_1 k hck))
    have hsum : ‖T fld k p q‖ ≤ (E_base + 2 * sf p q fld + sd p fld) * r k := by
      have hna : ‖T fld k p q‖ ≤ ‖fullPhysLin hl h₀ P sl X w V fld.1 (M k) p q‖ +
          ‖if c k then fullPhysConst hl h₀ hD w fld.2.1 fld.2.2 p q else 0‖ := by
        dsimp only [T]; simp only [Matrix.add_apply]; cases c k <;> [simpa using norm_add_le _ _; exact norm_add_le _ _]
      dsimp only [E_base]; nlinarith [hr_nn k]
    have h3p (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) : (a + b + u) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + u ^ 4) := by
      have hq1 : (a + b + u) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + u ^ 2) := by nlinarith only [sq_nonneg (a - b), sq_nonneg (b - u), sq_nonneg (u - a)]
      have hq2 : (a ^ 2 + b ^ 2 + u ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + u ^ 4) := by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - u ^ 2), sq_nonneg (u ^ 2 - a ^ 2)]
      nlinarith only [hq1, hq2, sq_nonneg (a + b + u), sq_nonneg (a ^ 2 + b ^ 2 + u ^ 2)]
    calc ‖T fld k p q‖ ^ 4 ≤ ((E_base + 2 * sf p q fld + sd p fld) * r k) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hsum 4
      _ = (E_base + 2 * sf p q fld + sd p fld) ^ 4 * r k ^ 4 := mul_pow _ _ 4
      _ ≤ 27 * (E_base ^ 4 + (2 * sf p q fld) ^ 4 + sd p fld ^ 4) * r k ^ 4 :=
          mul_le_mul_of_nonneg_right (h3p _ _ _ hEb_pos.le (by positivity) (by positivity)) (by positivity)
      _ = M4 fld p q * r k ^ 4 := by dsimp only [M4]; ring
  let R4 := r 0 * r 1 * r 2 * r 3
  have hR4_nn : 0 ≤ R4 := by have := hr_nn 0; have := hr_nn 1; have := hr_nn 2; have := hr_nn 3; positivity
  have hfn_pt_le (fld : FieldSpace D) (hζ : |fld.2.2| ≤ 2) : ‖fn fld‖ ≤ maj0 fld * R4 := by
    have hrew_m : maj0 fld * R4 = ((h : ℝ) + 1) ^ (4 * s + 4) * ((D : ℝ)⁻¹ * B_poly *
        ∑ a : Fin D, ∑ b : Fin D, ∑ u : Fin D, ∑ e : Fin D, q4 a b u e fld * R4) := by
      dsimp only [maj0]; simp only [← Finset.sum_mul]; ring
    rw [hrew_m]
    refine norm_toSubEquiv_symm_hermCyclicProj_le s h _ (by dsimp only [B_poly, q4, M4, sf, sd]; positivity) fun m => ?_
    unfold polyFourCycleCoord4
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDp.le), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hDp.le)
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_))))
    have hpt_p : ‖polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b u e‖ ≤ B_poly := by
      unfold polyProfileTensor physicalEdgeTensor polyProfileVal
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      let P1 := C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h
      have hP1_nn : 0 ≤ P1 := by dsimp only [P1]; positivity
      have hp (k : Fin 4) (x : Fin D) : |orthoQHermitePoly lam (m.val k) (w x)| ≤ P1 := by
        have hmk : m.val k ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
        have hb := (orthoQHermitePoly_box_bounds hl (bohrRawRadius_lt_chamber hl).le (m.val k)).1 (hw x)
        have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
        have h2 : chamberChebR lam ^ m.val k ≤ chamberChebR lam ^ h := pow_le_pow_right₀ (chamberChebR_ge_one hl) hmk
        exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hCq_pos.le) h2 (pow_nonneg hchR_nn _) (by positivity))
      have hG4 : |nativeGKernel lam (w a) (w b)| * |nativeGKernel lam (w b) (w u)| *
          |nativeGKernel lam (w u) (w e)| * |nativeGKernel lam (w e) (w a)| ≤ M_G ^ 4 := by
        have h1 := hGbd _ _ (hw a) (hw b); have h2 := hGbd _ _ (hw b) (hw u)
        have h3 := hGbd _ _ (hw u) (hw e); have h4 := hGbd _ _ (hw e) (hw a)
        exact (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hMG.le) h3 (abs_nonneg _) (by positivity)) h4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hP4 : |orthoQHermitePoly lam (m.val 0) (w a)| * |orthoQHermitePoly lam (m.val 1) (w b)| *
          |orthoQHermitePoly lam (m.val 2) (w u)| * |orthoQHermitePoly lam (m.val 3) (w e)| ≤ P1 ^ 4 :=
        (mul_le_mul (mul_le_mul (mul_le_mul (hp 0 a) (hp 1 b) (abs_nonneg _) hP1_nn) (hp 2 u) (abs_nonneg _) (by positivity)) (hp 3 e) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact mul_le_mul hG4 hP4 (by positivity) (by positivity)
    have h4am (x₀ x₁ x₂ x₃ : ℝ) : x₀ * x₁ * x₂ * x₃ ≤ (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) / 4 := by
      have h1 : x₀ * x₁ ≤ (x₀ ^ 2 + x₁ ^ 2) / 2 := by nlinarith [sq_nonneg (x₀ - x₁)]
      have h2 : x₂ * x₃ ≤ (x₂ ^ 2 + x₃ ^ 2) / 2 := by nlinarith [sq_nonneg (x₂ - x₃)]
      nlinarith [sq_nonneg (x₀ * x₁ - x₂ * x₃), sq_nonneg (x₀ ^ 2 - x₁ ^ 2), sq_nonneg (x₂ ^ 2 - x₃ ^ 2)]
    have hmat : ‖T fld 0 b a‖ * ‖T fld 1 u b‖ * ‖T fld 2 e u‖ * ‖T fld 3 a e‖ ≤ q4 a b u e fld * R4 := by
      by_cases hz : r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 ∨ r 3 = 0
      · have hzero : ‖T fld 0 b a‖ * ‖T fld 1 u b‖ * ‖T fld 2 e u‖ * ‖T fld 3 a e‖ = 0 := by
          rcases hz with h0' | h1' | h2' | h3'
          · have := hT_ent fld hζ 0 b a; rw [h0', zero_pow four_ne_zero, mul_zero] at this; simp [pow_eq_zero (le_antisymm this (by positivity))]
          · have := hT_ent fld hζ 1 u b; rw [h1', zero_pow four_ne_zero, mul_zero] at this; simp [pow_eq_zero (le_antisymm this (by positivity))]
          · have := hT_ent fld hζ 2 e u; rw [h2', zero_pow four_ne_zero, mul_zero] at this; simp [pow_eq_zero (le_antisymm this (by positivity))]
          · have := hT_ent fld hζ 3 a e; rw [h3', zero_pow four_ne_zero, mul_zero] at this; simp [pow_eq_zero (le_antisymm this (by positivity))]
        rw [hzero]; dsimp only [q4, M4, sf, sd]; positivity
      · push_neg at hz
        have ha := h4am (‖T fld 0 b a‖ / r 0) (‖T fld 1 u b‖ / r 1) (‖T fld 2 e u‖ / r 2) (‖T fld 3 a e‖ / r 3)
        have hq (k : Fin 4) (p q : Fin D) (hk : r k ≠ 0) : (‖T fld k p q‖ / r k) ^ 4 ≤ M4 fld p q := by
          rw [div_pow, div_le_iff₀ (pow_pos (lt_of_le_of_ne (hr_nn k) hk.symm) 4)]; exact hT_ent fld hζ k p q
        have hpr : ‖T fld 0 b a‖ * ‖T fld 1 u b‖ * ‖T fld 2 e u‖ * ‖T fld 3 a e‖ =
            R4 * ((‖T fld 0 b a‖ / r 0) * (‖T fld 1 u b‖ / r 1) * (‖T fld 2 e u‖ / r 2) * (‖T fld 3 a e‖ / r 3)) := by
          dsimp only [R4]; field_simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
        rw [hpr]
        have hqsum : (‖T fld 0 b a‖ / r 0) ^ 4 + (‖T fld 1 u b‖ / r 1) ^ 4 + (‖T fld 2 e u‖ / r 2) ^ 4 + (‖T fld 3 a e‖ / r 3) ^ 4 ≤
            M4 fld b a + M4 fld u b + M4 fld e u + M4 fld a e :=
          add_le_add (add_le_add (add_le_add (hq 0 b a hz.1) (hq 1 u b hz.2.1)) (hq 2 e u hz.2.2.1)) (hq 3 a e hz.2.2.2)
        exact (mul_le_mul_of_nonneg_left (ha.trans (div_le_div_of_nonneg_right hqsum (by norm_num))) hR4_nn).trans_eq
          (by dsimp only [q4]; ring)
    simp only [norm_mul]
    calc ‖polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b u e‖ * ‖T fld 0 b a‖ * ‖T fld 1 u b‖ * ‖T fld 2 e u‖ * ‖T fld 3 a e‖
        = ‖polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b u e‖ * (‖T fld 0 b a‖ * ‖T fld 1 u b‖ * ‖T fld 2 e u‖ * ‖T fld 3 a e‖) := by ring
      _ ≤ B_poly * (q4 a b u e fld * R4) := mul_le_mul hpt_p hmat (by positivity) (by dsimp only [B_poly]; positivity)
      _ = _ := by dsimp only [B_poly]; ring
  have hfn_ae_le : ∀ᵐ fld ∂fieldMeasure D, ‖fn fld‖ ≤ maj0 fld * R4 := hae_ζ.mono hfn_pt_le
  have hfn_int : Integrable fn (fieldMeasure D) := (hmaj0_int.mul_const R4).mono' hcont_fn.aestronglyMeasurable hfn_ae_le
  refine ⟨hfn_int, hfn_pt_le, ?_, ?_⟩
  · refine (norm_integral_le_of_norm_le (hmaj0_int.mul_const R4) hfn_ae_le).trans ?_
    rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hmaj0_le hR4_nn
  · -- Good-event wall regime: eliminate Gaussian `(Z_pair, Z_diag)` via `polyFourCycleObs4_gauss_elim`, then `pairAmpDet` + `connMat` + anchor `γ`
    intro ε_w d_w hεw hdw hw_ord hwind_w hd_w hdet_small
    let μ_g := (SoftClock.iid (Fin D × Fin D)).prod (SoftClock.iid (Fin D))
    let O (k : Fin 4) := offDiagMat (blockFrameConj sl V (M k))
    let Adet (k : Fin 4) : Matrix (Fin D) (Fin D) ℂ := fun p q => ((pairAmpDet hl h₀ P X w p q : ℝ) : ℂ) * O k p q
    let A (ζ : ℝ) (k : Fin 4) : Matrix (Fin D) (Fin D) ℂ := Adet k + if c k then connMat (lam := lam) w ζ else 0
    let H (k : Fin 4) (z : (Fin D × Fin D → ℝ) × (Fin D → ℝ)) : Matrix (Fin D) (Fin D) ℂ :=
      Matrix.of (fun p q => ((pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹ * sampleField hl h₀ (nativeLocations w) z.1 (p, q) : ℝ) : ℂ) * O k p q) +
        if c k then fullDiagMat hl h₀ hD z.2 else 0
    let δ_p := C_s * (D : ℝ) ^ (-(7 / 4 : ℝ)) + 2 * ε_w
    have hδp_nn : 0 ≤ δ_p := by dsimp only [δ_p]; positivity
    have hpa_sub (p q : Fin D) : |pairAmpDet hl h₀ P X w p q - 1| ≤ δ_p := by
      unfold pairAmpDet
      have hs : pairAmpScale hl h₀ P w p q * (1 + wind lam (sourceImage lam b₀) X (w p) (w q)) - 1 =
          (pairAmpScale hl h₀ P w p q - 1) + pairAmpScale hl h₀ P w p q * wind lam (sourceImage lam b₀) X (w p) (w q) := by ring
      rw [hs]; refine (abs_add_le _ _).trans (add_le_add (hsc_sub p q) ?_)
      rw [abs_mul]; exact mul_le_mul (hsc_le p q) (hwind_w p q) (abs_nonneg _) zero_le_two
    have hA_sub_O_frob (k : Fin 4) : frobSq (Adet k - O k) ≤ δ_p ^ 2 * ((D : ℝ) * (2 * r k) ^ 2) := by
      have heq : Adet k - O k = fun p q => ((pairAmpDet hl h₀ P X w p q - 1 : ℝ) : ℂ) * O k p q := by
        ext p q; simp [Adet, sub_mul]
      rw [heq]; exact (frobSq_hadamard_le _ hpa_sub (O k)).trans (by gcongr; exact hOM_le k)
    have hAdet_le (k : Fin 4) : ‖Adet k‖ ≤ 4 * r k := by
      have h1 : ‖Adet k - O k‖ ≤ 2 * r k :=
        Real.le_sqrt_of_sq_le (opNorm_sq_le_frobSq _) |>.trans (Real.sqrt_le_iff.mpr ⟨by linarith [hr_nn k], by
          refine (hA_sub_O_frob k).trans ?_
          have hsq : (δ_p * Real.sqrt (D : ℝ)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hdet_small 2
          rw [mul_pow, Real.sq_sqrt hDp.le, one_pow] at hsq
          calc δ_p ^ 2 * ((D : ℝ) * (2 * r k) ^ 2) = (δ_p ^ 2 * (D : ℝ)) * (2 * r k) ^ 2 := by ring
            _ ≤ 1 * (2 * r k) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = _ := one_mul _⟩)
      have := norm_sub_le (Adet k - O k) (-O k); simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      linarith [hOM_le k]
    have hA_le (ζ : ℝ) (hζ : |ζ| ≤ 2) (k : Fin 4) : ‖A ζ k‖ ≤ R_a * r k := by
      have hck_le : ‖if c k then connMat (lam := lam) w ζ else 0‖ ≤ (2 / c_G) * r k := by
        cases hck : c k with
        | false => simp; exact mul_nonneg (by positivity) (hr_nn k)
        | true =>
          simp only [↓reduceIte]
          exact (norm_connMat_le hD hcG hG_w hζ).trans
            ((mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans
              (le_mul_of_one_le_right (show 0 ≤ 2 / c_G by positivity) (hcr_1 k hck)))
      exact ((norm_add_le _ _).trans (add_le_add (hAdet_le k) hck_le)).trans_eq (by dsimp only [R_a]; ring)
    -- Split `fieldMeasure D` into `(Z_pair, Z_diag)` × `ζ` using `Measure.measurePreserving_prodAssoc`
    let assoc : ((Fin D × Fin D → ℝ) × (Fin D → ℝ)) × ℝ ≃ᵐ FieldSpace D := MeasurableEquiv.prodAssoc
    have hfn_eq : ∀ z : (Fin D × Fin D → ℝ) × (Fin D → ℝ), ∀ ζ : ℝ,
        fn (z.1, z.2, ζ) = polyFourCycleObs4 lam w s h (A ζ 0 + H 0 z) (A ζ 1 + H 1 z) (A ζ 2 + H 2 z) (A ζ 3 + H 3 z) := by
      intro z ζ; dsimp only [fn]
      have hk (k : Fin 4) : T (z.1, z.2, ζ) k = A ζ k + H k z := by
        ext p q; dsimp only [T, A, Adet, H, O]; simp only [fullPhysLin, Matrix.add_apply, Matrix.of_apply, pairAmp_eq_det_add, Complex.ofReal_add, Complex.ofReal_mul]
        cases c k
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply, add_zero]; ring
        · simp only [↓reduceIte]; rw [show fullPhysConst hl h₀ hD w z.2 ζ p q = fullDiagMat hl h₀ hD z.2 p q + connMat (lam := lam) w ζ p q from rfl]; ring
      rw [hk 0, hk 1, hk 2, hk 3]
    have hH_odd (k : Fin 4) (z : (Fin D × Fin D → ℝ) × (Fin D → ℝ)) : H k (-z.1, -z.2) = -H k z := by
      ext p q; unfold H sampleField fullDiagMat SoftClock.draw
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
        neg_div, Complex.ofReal_neg, neg_mul]
      cases c k <;> simp [Matrix.diagonal_apply] <;> (try split_ifs) <;> ring
    have hH_cont (k : Fin 4) : Continuous (H k) := by
      have h1 : Continuous (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) =>
          (fun p q => ((pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹ * sampleField hl h₀ (nativeLocations w) z.1 (p, q) : ℝ) : ℂ) * O k p q : Matrix (Fin D) (Fin D) ℂ)) := by
        refine continuous_matrix fun p q => ?_
        exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp continuous_fst)))).mul continuous_const
      cases hck : c k with
      | false => simpa [H, hck] using h1
      | true =>
        have h2 : Continuous (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) => fullDiagMat hl h₀ hD z.2) := by
          refine continuous_matrix fun p q => ?_
          unfold fullDiagMat; simp only [Matrix.diagonal_apply]; split_ifs
          · exact Complex.continuous_ofReal.comp ((continuous_finset_sum _ fun i _ =>
              continuous_const.mul ((continuous_apply i).comp continuous_snd)).div_const _)
          · exact continuous_const
        simpa [H, hck] using h1.add h2
    have hH_mom (k : Fin 4) :
        Integrable (fun z => frobSq (H k z) ^ 2) μ_g ∧
        (∫ z, frobSq (H k z) ∂μ_g) ≤ K₂ * (R_a * r k) ^ 2 ∧
        (∫ z, frobSq (H k z) ^ 2 ∂μ_g) ≤ K₄ * (R_a * r k) ^ 4 := by
      let Hp (z1 : Fin D × Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
        fun p q => ((pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹ * sampleField hl h₀ (nativeLocations w) z1 (p, q) : ℝ) : ℂ) * O k p q
      have hpm := frobSq_hadamard_draw_moments (sampleVector hl h₀ (nativeLocations w))
        (fun p q => pairAmpScale hl h₀ P w p q * (D : ℝ)⁻¹) (O k) (C := 2 * (D : ℝ)⁻¹) (K := Vb)
        (by positivity) hVb_nn
        (fun p q => by rw [abs_mul, abs_inv, abs_of_pos hDp]; exact mul_le_mul_of_nonneg_right (hsc_le p q) (by positivity))
        (fun pq => by simpa [sampleVariance] using sample_variance_price hl h₀ (nativeLocations w) pq)
      have hdm := hdiag_mom hD
      have hRa1 : 1 ≤ R_a := by dsimp only [R_a]; linarith [div_nonneg zero_le_two hcG.le]
      have hfs_O : frobSq (O k) ≤ (D : ℝ) * (2 * r k) ^ 2 :=
        (frobSq_le_dim_mul_opNorm_sq _).trans (by gcongr; exact hOM_le k)
      have hfp_le : (2 * (D : ℝ)⁻¹) ^ 2 * Vb * frobSq (O k) ≤ 16 * Vb * r k ^ 2 := by
        calc _ ≤ (2 * (D : ℝ)⁻¹) ^ 2 * Vb * ((D : ℝ) * (2 * r k) ^ 2) := mul_le_mul_of_nonneg_left hfs_O (by positivity)
          _ = 16 * Vb * r k ^ 2 * (D : ℝ)⁻¹ := by field_simp [hDp.ne']; ring
          _ ≤ 16 * Vb * r k ^ 2 := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hDge1)
      have hfp4_le : 3 * (2 * (D : ℝ)⁻¹) ^ 4 * Vb ^ 2 * frobSq (O k) ^ 2 ≤ 768 * Vb ^ 2 * r k ^ 4 := by
        calc _ ≤ 3 * (2 * (D : ℝ)⁻¹) ^ 4 * Vb ^ 2 * ((D : ℝ) * (2 * r k) ^ 2) ^ 2 := by gcongr; exact frobSq_nonneg _
          _ = 768 * Vb ^ 2 * r k ^ 4 * (D : ℝ)⁻¹ ^ 2 := by field_simp [hDp.ne']; ring
          _ ≤ 768 * Vb ^ 2 * r k ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hDge1))
      have hip2 : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) => frobSq (Hp z.1)) μ_g :=
        mp_integrable (g := Prod.fst) (f := fun z => frobSq (Hp z)) MeasureTheory.measurePreserving_fst hpm.1
      have hip4 : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) => frobSq (Hp z.1) ^ 2) μ_g :=
        mp_integrable (g := Prod.fst) (f := fun z => frobSq (Hp z) ^ 2) MeasureTheory.measurePreserving_fst hpm.2.1
      have hid2 : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) => frobSq (fullDiagMat hl h₀ hD z.2)) μ_g :=
        mp_integrable (g := Prod.snd) (f := fun z => frobSq (fullDiagMat hl h₀ hD z)) MeasureTheory.measurePreserving_snd hdm.1
      have hid4 : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) => frobSq (fullDiagMat hl h₀ hD z.2) ^ 2) μ_g :=
        mp_integrable (g := Prod.snd) (f := fun z => frobSq (fullDiagMat hl h₀ hD z) ^ 2) MeasureTheory.measurePreserving_snd hdm.2.1
      have hadd_f (U W : Matrix (Fin D) (Fin D) ℂ) : frobSq (U + W) ≤ 2 * frobSq U + 2 * frobSq W := by
        unfold frobSq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
          simp only [Matrix.add_apply]; have := norm_add_le (U p q) (W p q)
          nlinarith [sq_nonneg (‖U p q‖ - ‖W p q‖), norm_nonneg (U p q + W p q)]
      have hpt2 (z : (Fin D × Fin D → ℝ) × (Fin D → ℝ)) : frobSq (H k z) ≤
          2 * frobSq (Hp z.1) + if c k then 2 * frobSq (fullDiagMat hl h₀ hD z.2) else 0 := by
        cases hck : c k with
        | false =>
          have hHeq : H k z = Hp z.1 := by ext p q; dsimp only [H, Hp]; simp [hck]
          rw [hHeq]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith only [frobSq_nonneg (Hp z.1)]
        | true =>
          have hHeq : H k z = Hp z.1 + fullDiagMat hl h₀ hD z.2 := by ext p q; dsimp only [H, Hp]; simp [hck]
          rw [hHeq]; simp only [↓reduceIte]; exact hadd_f _ _
      have hpt4 (z : (Fin D × Fin D → ℝ) × (Fin D → ℝ)) : frobSq (H k z) ^ 2 ≤
          8 * frobSq (Hp z.1) ^ 2 + if c k then 8 * frobSq (fullDiagMat hl h₀ hD z.2) ^ 2 else 0 := by
        have h := pow_le_pow_left₀ (frobSq_nonneg _) (hpt2 z) 2
        cases hck : c k with
        | false => simp only [hck, Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢; nlinarith only [h, sq_nonneg (frobSq (Hp z.1))]
        | true => simp only [hck, ↓reduceIte] at h ⊢; nlinarith only [h, sq_nonneg (frobSq (Hp z.1) - frobSq (fullDiagMat hl h₀ hD z.2))]
      have hif4_maj : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) =>
          8 * frobSq (Hp z.1) ^ 2 + if c k then 8 * frobSq (fullDiagMat hl h₀ hD z.2) ^ 2 else 0) μ_g :=
        (hip4.const_mul 8).add (by cases c k <;> [exact integrable_const 0; exact hid4.const_mul 8])
      have hcH_f : Continuous (fun z => frobSq (H k z)) :=
        continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ => (Continuous.matrix_elem (hH_cont k) p q).norm.pow 2
      have hiH4 : Integrable (fun z => frobSq (H k z) ^ 2) μ_g :=
        hif4_maj.mono' (hcH_f.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt4 z)
      have hiH2 : Integrable (fun z => frobSq (H k z)) μ_g :=
        ((integrable_const (1 : ℝ)).add hiH4).mono' hcH_f.aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (frobSq_nonneg _)]; dsimp; nlinarith [sq_nonneg (frobSq (H k z) - 1)])
      have hif2_maj : Integrable (fun z : (Fin D × Fin D → ℝ) × (Fin D → ℝ) =>
          2 * frobSq (Hp z.1) + if c k then 2 * frobSq (fullDiagMat hl h₀ hD z.2) else 0) μ_g :=
        (hip2.const_mul 2).add (by cases c k <;> [exact integrable_const 0; exact hid2.const_mul 2])
      have hint_p2 : (∫ z, frobSq (Hp z.1) ∂μ_g) ≤ 16 * Vb * r k ^ 2 := by
        rw [show μ_g = _ from rfl, MeasureTheory.integral_prod _ hip2]; simp [integral_const, probReal_univ]; exact hpm.2.2.1.trans hfp_le
      have hint_p4 : (∫ z, frobSq (Hp z.1) ^ 2 ∂μ_g) ≤ 768 * Vb ^ 2 * r k ^ 4 := by
        rw [show μ_g = _ from rfl, MeasureTheory.integral_prod _ hip4]; simp [integral_const, probReal_univ]; exact hpm.2.2.2.trans hfp4_le
      have hint_d2 : (∫ z, frobSq (fullDiagMat hl h₀ hD z.2) ∂μ_g) ≤ C_d2 := by
        rw [show μ_g = _ from rfl, MeasureTheory.integral_prod _ hid2]; simp [integral_const, probReal_univ]; exact hdm.2.2.1
      have hint_d4 : (∫ z, frobSq (fullDiagMat hl h₀ hD z.2) ^ 2 ∂μ_g) ≤ C_d4 := by
        rw [show μ_g = _ from rfl, MeasureTheory.integral_prod _ hid4]; simp [integral_const, probReal_univ]; exact hdm.2.2.2
      have hRa2 : r k ^ 2 ≤ (R_a * r k) ^ 2 := by rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hRa1)
      have hRa4 : r k ^ 4 ≤ (R_a * r k) ^ 4 := by rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hRa1)
      refine ⟨hiH4, ?_, ?_⟩
      · refine (integral_mono hiH2 hif2_maj hpt2).trans ?_
        rw [integral_add (hip2.const_mul 2) (by cases c k <;> [exact integrable_const 0; exact hid2.const_mul 2]), integral_const_mul]
        cases hck : c k with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, integral_zero, add_zero]; dsimp only [K₂]; nlinarith only [hint_p2, hRa2, hCd2, hVb_nn, sq_nonneg (r k)]
        | true => simp only [↓reduceIte, integral_const_mul]; have hr1 : 1 ≤ r k ^ 2 := one_le_pow₀ (hcr_1 k hck); dsimp only [K₂]; nlinarith only [hint_p2, hint_d2, hRa2, hr1, hCd2, hVb_nn, sq_nonneg (r k)]
      · refine (integral_mono hiH4 hif4_maj hpt4).trans ?_
        rw [integral_add (hip4.const_mul 8) (by cases c k <;> [exact integrable_const 0; exact hid4.const_mul 8]), integral_const_mul]
        cases hck : c k with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, integral_zero, add_zero]; dsimp only [K₄]; nlinarith only [hint_p4, hRa4, hCd4, sq_nonneg Vb, pow_nonneg (hr_nn k) 4]
        | true => simp only [↓reduceIte, integral_const_mul]; have hr1 : 1 ≤ r k ^ 4 := one_le_pow₀ (hcr_1 k hck); dsimp only [K₄]; nlinarith only [hint_p4, hint_d4, hRa4, hr1, hCd4, sq_nonneg Vb, pow_nonneg (hr_nn k) 4]
    let g_ζ (ζ : ℝ) := ∫ z, polyFourCycleObs4 lam w s h (A ζ 0 + H 0 z) (A ζ 1 + H 1 z) (A ζ 2 + H 2 z) (A ζ 3 + H 3 z) ∂μ_g
    have hmp_a := MeasureTheory.measurePreserving_prodAssoc (SoftClock.iid (Fin D × Fin D)) (SoftClock.iid (Fin D)) softBohrUniform
    have hi_sw : Integrable (fun p : ((Fin D × Fin D → ℝ) × (Fin D → ℝ)) × ℝ => fn (assoc p)) (μ_g.prod softBohrUniform) :=
      mp_integrable (g := assoc) (f := fn) hmp_a hfn_int
    have hfub : (∫ fld, fn fld ∂fieldMeasure D) = ∫ ζ, g_ζ ζ ∂softBohrUniform := by
      have h1 : (∫ fld, fn fld ∂fieldMeasure D) = ∫ p, fn (assoc p) ∂(μ_g.prod softBohrUniform) :=
        (hmp_a.integral_comp assoc.measurableEmbedding fn).symm
      rw [h1, MeasureTheory.integral_prod_symm _ hi_sw]
      exact integral_congr_ae (ae_of_all _ fun ζ => integral_congr_ae (ae_of_all _ fun z => hfn_eq z ζ))
    have hgζ_int : Integrable g_ζ softBohrUniform :=
      hi_sw.integral_prod_right.congr (ae_of_all _ fun ζ => integral_congr_ae (ae_of_all _ fun z => hfn_eq z ζ))
    let P_w := ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h)
    have hPw_nn : 0 ≤ P_w := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _)
    have hgζ_step (ζ : ℝ) (hζ : |ζ| ≤ 2) :
        ‖g_ζ ζ - polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3)‖ ≤
          C_ge * P_w * (D : ℝ)⁻¹ * (K₂ + K₄) * (R_a ^ 4 * R4) ∧
        ‖polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3)‖ ≤ C_pw * P_w * (R_a ^ 4 * R4) := by
      have hg := (hgauss hD h hw_ord (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3) (H 0) (H 1) (H 2) (H 3)
        (by have := hr_nn 0; positivity) (by have := hr_nn 1; positivity) (by have := hr_nn 2; positivity) (by have := hr_nn 3; positivity)
        (by positivity) (by positivity) (hA_le ζ hζ 0) (hA_le ζ hζ 1) (hA_le ζ hζ 2) (hA_le ζ hζ 3)
        (hH_odd 0) (hH_odd 1) (hH_odd 2) (hH_odd 3) (hH_cont 0) (hH_cont 1) (hH_cont 2) (hH_cont 3)
        (hH_mom 0) (hH_mom 1) (hH_mom 2) (hH_mom 3)).2
      have hop := hlift h hw_ord (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3) (K := ‖A ζ 0‖ * ‖A ζ 1‖ * ‖A ζ 2‖ * ‖A ζ 3‖) (by positivity)
        fun f₀ f₁ f₂ f₃ {_ _ _ _} hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 =>
          (norm_rankOne_fourCycle_opNorm hD f₀ f₁ f₂ f₃ hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 _ _ _ _).trans_eq (by ring)
      exact ⟨hg.trans_eq (by dsimp only [P_w, R4]; ring), hop.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul (mul_le_mul (hA_le ζ hζ 0) (hA_le ζ hζ 1) (norm_nonneg _) (by have := hr_nn 0; positivity)) (hA_le ζ hζ 2) (norm_nonneg _) (by have := hr_nn 0; have := hr_nn 1; positivity)) (hA_le ζ hζ 3) (norm_nonneg _) (by have := hr_nn 0; have := hr_nn 1; have := hr_nn 2; positivity))
        (by have := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) (4 * h); positivity)).trans_eq (by dsimp only [P_w, R4]; ring))⟩
    have hA_sub_O_frob' (ζ : ℝ) (hζ : |ζ| ≤ 2) (k : Fin 4) :
        Real.sqrt ((D : ℝ)⁻¹ * frobSq (A ζ k - O k)) ≤ (2 * δ_p + 2 / c_G * (D : ℝ)⁻¹) * r k := by
      have heq : A ζ k - O k = (Adet k - O k) + if c k then connMat (lam := lam) w ζ else 0 := by dsimp only [A]; abel
      have htri : Real.sqrt (frobSq (A ζ k - O k)) ≤ Real.sqrt (frobSq (Adet k - O k)) +
          Real.sqrt (frobSq (if c k then connMat (lam := lam) w ζ else 0)) := by
        rw [heq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (frobSq_nonneg _)]
        let U := Adet k - O k; let W := if c k then connMat (lam := lam) w ζ else 0
        have hcs : ∑ p : Fin D, ∑ q : Fin D, ‖U p q‖ * ‖W p q‖ ≤ Real.sqrt (frobSq U) * Real.sqrt (frobSq W) := by
          rw [← Fintype.sum_prod_type', ← Real.sqrt_mul (frobSq_nonneg U)]
          refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun pq : Fin D × Fin D => ‖U pq.1 pq.2‖)
            (fun pq : Fin D × Fin D => ‖W pq.1 pq.2‖)).trans_eq ?_)
          simp [frobSq, Fintype.sum_prod_type]
        have hs : frobSq (U + W) ≤ frobSq U + 2 * (∑ p, ∑ q, ‖U p q‖ * ‖W p q‖) + frobSq W := by
          unfold frobSq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
            simp only [Matrix.add_apply]; have := norm_add_le (U p q) (W p q); nlinarith [norm_nonneg (U p q + W p q)]
        linarith
      rw [Real.sqrt_mul (by positivity)]
      refine (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans ?_
      rw [mul_add, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have ht1 : Real.sqrt ((D : ℝ)⁻¹ * frobSq (Adet k - O k)) ≤ 2 * δ_p * r k :=
        Real.sqrt_le_iff.mpr ⟨by have := hr_nn k; positivity,
          (mul_le_mul_of_nonneg_left (hA_sub_O_frob k) (by positivity)).trans_eq (by field_simp [hDp.ne'])⟩
      have ht2 : Real.sqrt ((D : ℝ)⁻¹ * frobSq (if c k then connMat (lam := lam) w ζ else 0)) ≤ (2 / c_G * (D : ℝ)⁻¹) * r k := by
        cases hck : c k with
        | false => simp [frobSq]; have := hr_nn k; positivity
        | true =>
          simp only [↓reduceIte]
          have hexp : Real.exp (-(D : ℝ)) ≤ (D : ℝ)⁻¹ := by
            rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hDp]; linarith [Real.add_one_le_exp (D : ℝ)]
          refine Real.sqrt_le_iff.mpr ⟨by have := hr_nn k; positivity, ?_⟩
          have hf := (frobSq_le_dim_mul_opNorm_sq (connMat (lam := lam) w ζ)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_connMat_le hD hcG hG_w hζ).trans
              (mul_le_mul_of_nonneg_left hexp (by positivity))) 2) hDp.le)
          calc (D : ℝ)⁻¹ * frobSq _ ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ((2 / c_G) * (D : ℝ)⁻¹) ^ 2) := mul_le_mul_of_nonneg_left hf (by positivity)
            _ = (2 / c_G * (D : ℝ)⁻¹) ^ 2 * 1 := by field_simp [hDp.ne']
            _ ≤ (2 / c_G * (D : ℝ)⁻¹) ^ 2 * r k ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (hcr_1 k hck)) (sq_nonneg _)
            _ = _ := (mul_pow _ _ 2).symm
      linarith
    have hO_le_Ra (k : Fin 4) : ‖O k‖ ≤ R_a * r k := (hOM_le k).trans (by dsimp only [R_a]; nlinarith only [hr_nn k, div_nonneg zero_le_two hcG.le])
    have hF_f0 (X₀ X₁ X₂ X₃ : Matrix (Fin D) (Fin D) ℂ) :
        ‖polyFourCycleObs4 lam w s h X₀ X₁ X₂ X₃‖ ≤ C_pw * P_w * (Real.sqrt ((D : ℝ)⁻¹ * frobSq X₀) * ‖X₁‖ * ‖X₂‖ * ‖X₃‖) :=
      (hlift h hw_ord X₀ X₁ X₂ X₃ (K := Real.sqrt ((D : ℝ)⁻¹ * frobSq X₀) * ‖X₁‖ * ‖X₂‖ * ‖X₃‖) (by positivity) fun f₀ f₁ f₂ f₃ {_ _ _ _} hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 =>
        (norm_rankOne_fourCycle_frob0 hD f₀ f₁ f₂ f₃ hb0 hb1 hb2 hb3 hf0 hf1 hf2 hf3 X₀ X₁ X₂ X₃).trans_eq (by ring)).trans_eq (by dsimp only [P_w]; ring)
    have hmul4 {a₀ a₁ a₂ a₃ b₀' b₁ b₂ b₃ : ℝ} (z0 : 0 ≤ a₀) (z1 : 0 ≤ a₁) (z2 : 0 ≤ a₂) (z3 : 0 ≤ a₃)
        (l0 : a₀ ≤ b₀') (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂) (l3 : a₃ ≤ b₃) : a₀ * a₁ * a₂ * a₃ ≤ b₀' * b₁ * b₂ * b₃ :=
      mul_le_mul (mul_le_mul (mul_le_mul l0 l1 z1 (z0.trans l0)) l2 z2 (mul_nonneg (z0.trans l0) (z1.trans l1))) l3 z3 (mul_nonneg (mul_nonneg (z0.trans l0) (z1.trans l1)) (z2.trans l2))
    have htel (ζ : ℝ) (hζ : |ζ| ≤ 2) :
        ‖polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3) -
          polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3)‖ ≤
          4 * C_pw * P_w * R_a ^ 3 * (2 * δ_p + 2 / c_G * (D : ℝ)⁻¹) * R4 := by
      rw [polyFourCycleObs4_telescope4]
      let α := 2 * δ_p + 2 / c_G * (D : ℝ)⁻¹
      have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
      have ht0 : ‖polyFourCycleObs4 lam w s h (A ζ 0 - O 0) (A ζ 1) (A ζ 2) (A ζ 3)‖ ≤ C_pw * P_w * R_a ^ 3 * α * R4 :=
        (hF_f0 _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hmul4 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA_sub_O_frob' ζ hζ 0) (hA_le ζ hζ 1) (hA_le ζ hζ 2) (hA_le ζ hζ 3)) (by positivity)).trans_eq (by dsimp only [α, R4]; ring))
      have ht1 : ‖polyFourCycleObs4 lam w s h (O 0) (A ζ 1 - O 1) (A ζ 2) (A ζ 3)‖ ≤ C_pw * P_w * R_a ^ 3 * α * R4 := by
        rw [← polyFourCycleObs4_cycle]; exact (hF_f0 _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hmul4 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA_sub_O_frob' ζ hζ 1) (hA_le ζ hζ 2) (hA_le ζ hζ 3) (hO_le_Ra 0)) (by positivity)).trans_eq (by dsimp only [α, R4]; ring))
      have ht2 : ‖polyFourCycleObs4 lam w s h (O 0) (O 1) (A ζ 2 - O 2) (A ζ 3)‖ ≤ C_pw * P_w * R_a ^ 3 * α * R4 := by
        rw [← polyFourCycleObs4_cycle, ← polyFourCycleObs4_cycle]; exact (hF_f0 _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hmul4 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA_sub_O_frob' ζ hζ 2) (hA_le ζ hζ 3) (hO_le_Ra 0) (hO_le_Ra 1)) (by positivity)).trans_eq (by dsimp only [α, R4]; ring))
      have ht3 : ‖polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (A ζ 3 - O 3)‖ ≤ C_pw * P_w * R_a ^ 3 * α * R4 := by
        rw [polyFourCycleObs4_cycle]; exact (hF_f0 _ _ _ _).trans ((mul_le_mul_of_nonneg_left (hmul4 (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hA_sub_O_frob' ζ hζ 3) (hO_le_Ra 0) (hO_le_Ra 1) (hO_le_Ra 2)) (by positivity)).trans_eq (by dsimp only [α, R4]; ring))
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (by linarith only [ht0, ht1, ht2, ht3])
    have hγ_ord : order lam (classicalLocation hl (D := D)) := fun p => (raw_locations hl p).1.trans (band_inside hl).le
    have hO4 := hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hOM_le 0) (hOM_le 1) (hOM_le 2) (hOM_le 3)
    have hclamp : ‖polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3)‖ ≤
        16 * C_cl * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * d_w * R4 := by
      have h1 := hcl_sub hD h hw_ord (classicalLocation hl) (fun p => (raw_locations hl p).1) (O 0) (O 1) (O 2) (O 3)
      have h2 := mul_le_mul hd_w hO4 (by positivity) hdw
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_cl * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) by have := pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) (4 * h); positivity)
      exact (h1.trans_eq (mul_assoc _ _ _)).trans (h3.trans_eq (by dsimp only [R4]; ring))
    have hanch : ‖rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3)‖ ≤
        16 * C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * d_w * R4 := by
      have h1 := hraw_lip hD h hw_ord hγ_ord (O 0) (O 1) (O 2) (O 3)
      have h2 := mul_le_mul (mul_le_mul hd_w hO4 (by positivity) hdw) (one_le_pow₀ (n := 4 * h) (polyWallR_ge_one hl)) zero_le_one (mul_nonneg hdw ((by positivity : 0 ≤ ‖O 0‖ * ‖O 1‖ * ‖O 2‖ * ‖O 3‖).trans hO4))
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) by positivity)
      exact (h1.trans_eq (by ring)).trans (h3.trans_eq (by dsimp only [R4]; ring))
    have hae_u : ∀ᵐ ζ ∂softBohrUniform, |ζ| ≤ 2 := softBohrUniform_ae_mem_Icc.mono fun ζ hz => abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    have hhh : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ (4 * s + 11) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by omega)
    have hδ_le : 2 * δ_p + 2 / c_G * (D : ℝ)⁻¹ ≤ (2 * (C_s + 2) + 2 / c_G) * ((D : ℝ)⁻¹ + ε_w + d_w) := by
      have hd74 : (D : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (D : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hDge1 (by norm_num)
      dsimp only [δ_p]; nlinarith only [hd74, hCs, hεw, hdw, div_nonneg zero_le_two hcG.le, inv_nonneg.mpr hDp.le]
    rw [hfub]
    constructor
    · refine ((norm_integral_le_of_norm_le_const (hae_u.mono fun ζ hζ => ?_)).trans (by rw [probReal_univ, mul_one])).trans_eq (by dsimp only [P_w, R4])
      have hs := hgζ_step ζ hζ
      have htri := (norm_le_insert' (g_ζ ζ) (polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3)))
      have hi1 : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDge1
      have h1 : C_ge * P_w * (D : ℝ)⁻¹ * (K₂ + K₄) * (R_a ^ 4 * R4) ≤ C_ge * (K₂ + K₄) * R_a ^ 4 * (P_w * R4) := by
        calc _ = (C_ge * (K₂ + K₄) * R_a ^ 4 * (P_w * R4)) * (D : ℝ)⁻¹ := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hi1
      dsimp only [C_good]; linarith only [hs.1, hs.2, htri, h1, mul_nonneg hPw_nn hR4_nn,
        show (C_ge * (K₂ + K₄) * R_a ^ 4 + C_pw * R_a ^ 4 + 1) * (P_w * R4) = C_ge * (K₂ + K₄) * R_a ^ 4 * (P_w * R4) + C_pw * P_w * (R_a ^ 4 * R4) + P_w * R4 by ring]
    · rw [show (∫ ζ, g_ζ ζ ∂softBohrUniform) - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3) =
          ∫ ζ, (g_ζ ζ - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3)) ∂softBohrUniform by
        rw [integral_sub hgζ_int (integrable_const _), integral_const, probReal_univ, one_smul]]
      refine ((norm_integral_le_of_norm_le_const (hae_u.mono fun ζ hζ => ?_)).trans (by rw [probReal_univ, mul_one])).trans_eq (by dsimp only [R4])
      have hsp : g_ζ ζ - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3) =
          (g_ζ ζ - polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3)) +
          (polyFourCycleObs4 lam w s h (A ζ 0) (A ζ 1) (A ζ 2) (A ζ 3) - polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3)) +
          (polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3)) +
          (rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3)) := by abel
      rw [hsp]
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
      let Q11 := ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h)
      let E3 := (D : ℝ)⁻¹ + ε_w + d_w
      have hPw_le : P_w ≤ Q11 := mul_le_mul_of_nonneg_right hhh (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _)
      have hQ11_nn : 0 ≤ Q11 := hPw_nn.trans hPw_le
      have hE3_nn : 0 ≤ E3 := by dsimp only [E3]; linarith only [hεw, hdw, inv_nonneg.mpr hDp.le]
      have h1 : C_ge * P_w * (D : ℝ)⁻¹ * (K₂ + K₄) * (R_a ^ 4 * R4) ≤ (C_ge * (K₂ + K₄) * R_a ^ 4) * (Q11 * E3 * R4) :=
        (show C_ge * P_w * (D : ℝ)⁻¹ * (K₂ + K₄) * (R_a ^ 4 * R4) = (C_ge * (K₂ + K₄) * R_a ^ 4) * (P_w * (D : ℝ)⁻¹ * R4) by ring).trans_le
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hPw_le (by dsimp only [E3]; linarith only [hεw, hdw]) (inv_nonneg.mpr hDp.le) hQ11_nn) hR4_nn) (by positivity))
      have h2 : 4 * C_pw * P_w * R_a ^ 3 * (2 * δ_p + 2 / c_G * (D : ℝ)⁻¹) * R4 ≤ (4 * C_pw * R_a ^ 3 * (2 * (C_s + 2) + 2 / c_G)) * (Q11 * E3 * R4) :=
        (show 4 * C_pw * P_w * R_a ^ 3 * (2 * δ_p + 2 / c_G * (D : ℝ)⁻¹) * R4 = (4 * C_pw * R_a ^ 3) * (P_w * (2 * δ_p + 2 / c_G * (D : ℝ)⁻¹) * R4) by ring).trans_le
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hPw_le hδ_le (by positivity) hQ11_nn) hR4_nn) (by positivity)).trans_eq (by dsimp only [E3]; ring))
      have h3 : ‖polyFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3)‖ ≤ (16 * C_cl) * (Q11 * E3 * R4) :=
        hclamp.trans ((show 16 * C_cl * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * d_w * R4 = (16 * C_cl) * (Q11 * d_w * R4) by dsimp only [Q11]; ring).trans_le
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [E3]; linarith only [hεw, inv_nonneg.mpr hDp.le]) hQ11_nn) hR4_nn) (by positivity)))
      have h4 : ‖rawFourCycleObs4 lam w s h (O 0) (O 1) (O 2) (O 3) - rawFourCycleObs4 lam (classicalLocation hl) s h (O 0) (O 1) (O 2) (O 3)‖ ≤ (16 * C_lip) * (Q11 * E3 * R4) :=
        hanch.trans ((show 16 * C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * d_w * R4 = (16 * C_lip) * (Q11 * d_w * R4) by dsimp only [Q11]; ring).trans_le
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [E3]; linarith only [hεw, inv_nonneg.mpr hDp.le]) hQ11_nn) hR4_nn) (by positivity)))
      have h5 : 0 ≤ Q11 * E3 * R4 := mul_nonneg (mul_nonneg hQ11_nn hE3_nn) hR4_nn
      have hsum := add_le_add (add_le_add (add_le_add ((hgζ_step ζ hζ).1.trans h1) ((htel ζ hζ).trans h2)) h3) h4
      exact hsum.trans (by
        rw [show C_g * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) * ((D : ℝ)⁻¹ + ε_w + d_w) * R4 = C_g * (Q11 * E3 * R4) by dsimp only [Q11, E3]; ring]
        dsimp only [C_g]; linarith only [h5])

end SingleAnchorAndHaar

end SixBirdsBH.Replica.Gravitational.WallChart
